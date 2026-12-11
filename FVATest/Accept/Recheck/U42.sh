# shellcheck shell=bash
# shellcheck disable=SC2154 # globals supplied by scripts/test-accept-recheck
released_check() {
	if [[ ! -x $root/scripts/check-recheck ]]; then
		echo 'missing scripts/check-recheck (C1 release gate)'
		return 2
	fi
	"$root/scripts/check-recheck" --released
}
check U42.A1-released 0 released_check

# The proof-host producer and consumer runs are independent. This comparator grades their
# normalized captures plus the actual export bytes and consumer lock; it does not produce
# or publish exports, choose a replacement digest, or launch another producer.
a3_header() {
	local dir=$1 tree version tag commit toolchain
	[[ -s $root/fvaRecheck/lakefile.toml && -s $dir/release.json && -s $dir/consumer/lake-manifest.json ]] || {
		echo 'A3 package, release record or consumer lock absent'
		return 2
	}
	command -v jq >/dev/null || return 2
	version=$(jq -er '.version | strings' "$dir/release.json") || return 2
	tag=$(jq -er '.tag | strings' "$dir/release.json") || return 2
	commit=$(jq -er '.peeledCommit | strings' "$dir/release.json") || return 2
	toolchain=$(jq -er '.toolchain | strings' "$dir/release.json") || return 2
	tree=$(git -C "$root" rev-parse HEAD:fvaRecheck) || return 2
	[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+$ && $tag == "fvaRecheck-v$version" &&
		$commit =~ ^[0-9a-f]{40}$ && $toolchain == "$(cat "$root/lean-toolchain")" ]] || return 1
	jq -e --arg tree "$tree" '.packageTree==$tree' "$dir/release.json" >/dev/null || return 1
	# A3's harness requires the package by git at the release tag. Lake's lock records the peeled SHA.
	jq -e --arg tag "$tag" --arg commit "$commit" '
		[.packages[] | select(.name=="fvaRecheck")] |
		length==1 and .[0].type=="git" and .[0].url=="https://github.com/veriformatics/fva" and
		.[0].subDir=="fvaRecheck" and .[0].inputRev==$tag and .[0].rev==$commit' \
		"$dir/consumer/lake-manifest.json"
}
a3_tool() {
	local tool=$1 dir=${FVA_ACCEPT_A3_DIR:-} digest producer name fixture
	[[ -n $dir && -d $dir ]] || {
		echo 'FVA_ACCEPT_A3_DIR (independent A3 receipts) absent'
		return 2
	}
	dir=$(cd "$dir" && pwd -P) || return 2
	a3_header "$dir" || return $?
	case $tool in
	fvdep)
		producer=a69c26c77fd7
		name='semver.compare@1.0.0 e2'
		;;
	fvapi)
		producer=2b5a9525a8c6
		name='policy-exact solution export'
		;;
	*) return 2 ;;
	esac
	for fixture in "$dir/$tool.export" "$dir/$tool.oracle.json" "$dir/$tool.actual.json"; do
		[[ -s $fixture ]] || {
			echo "A3 missing $(basename "$fixture")"
			return 2
		}
	done
	digest=$(sha256sum "$dir/$tool.export") || return 2
	digest=${digest%% *}
	jq -e --arg tool "$tool" --arg digest "$digest" '.artifacts[$tool].sha256 == $digest' \
		"$dir/release.json" >/dev/null || return 1
	# Oracle is normalized from the pinned producer's real receipt, not from package output.
	jq -e --arg producer "$producer" --arg tool "$tool" --arg name "$name" --arg digest "$digest" '
		.tool==$tool and .artifact==$name and (.producerRevision | test("^[0-9a-f]{12,40}$") and startswith($producer)) and
		.exportSha256==$digest and (.pass|type=="boolean") and
		(.runs|length>0 and (map(.kernel)|length==(unique|length)) and
			all(.[]; (.kernel|type=="string") and (.status|IN("accept","reject","decline","crash","timeout")) and
				(.detail|type=="string") and ((.rc==null) or (.rc|type=="number" and floor==. and .>=0))))' \
		"$dir/$tool.oracle.json" >/dev/null || return 1
	if [[ $tool == fvdep ]]; then
		jq -e '[.runs[].kernel]|sort==["con-leche","leanchecker","nanoda"]' "$dir/$tool.oracle.json" >/dev/null || return 1
	else
		jq -e 'all(.runs[]; .kernel|IN("leanchecker","leanchecker-paranoid","lean4lean","con-leche","con-ron","nanoda"))' "$dir/$tool.oracle.json" >/dev/null || return 1
	fi
	# fvapi's digest is additionally checked against the cited replay JSON (C14 A3).
	if [[ $tool == fvapi ]]; then
		[[ -s $dir/fvapi-producer-replay.json ]] || return 2
		jq -e --arg digest "$digest" '.exports.solution_sha256==$digest' \
			"$dir/fvapi-producer-replay.json" >/dev/null || return 1
	fi
	# Status + detail always exact; rc compared only where the producer records it. Order follows
	# the producer's chosen selection; duplicates/missing/extra runs cannot match the oracle vector.
	jq -e --slurpfile oracle "$dir/$tool.oracle.json" --arg digest "$digest" '
		($oracle | length==1) and (.tool==$oracle[0].tool) and .exportSha256==$digest and
		(.pass==$oracle[0].pass) and (.runs|length)==($oracle[0].runs|length) and
		([.runs[] | {kernel,status,detail}] == [$oracle[0].runs[] | {kernel,status,detail}]) and
		([range(0; .runs|length) as $i | ($oracle[0].runs[$i].rc==null or
			.runs[$i].rc==$oracle[0].runs[$i].rc)] | all)' "$dir/$tool.actual.json" >/dev/null || return 1
	jq -cs --arg tool "$tool" '[.[]|select(.input.policy==$tool)|{id,pass:.expected}]|sort_by(.id)' \
		"$fixtures/consumer-policy.jsonl" >"$work/$tool.control-want.json" || return 2
	jq -e --slurpfile want "$work/$tool.control-want.json" '
		(.controls | map({id,pass}) | sort_by(.id))==$want[0]' "$dir/$tool.actual.json" >/dev/null || return 1
	echo "A3 $tool: original export digest, release lock, producer vector/verdict and all policy controls match"
}
check U42.A3-fvdep 0 a3_tool fvdep
check U42.A3-fvapi 0 a3_tool fvapi
