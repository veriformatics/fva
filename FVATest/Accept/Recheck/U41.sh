# shellcheck shell=bash
# shellcheck disable=SC2154 # globals supplied by scripts/test-accept-recheck
# U41: real CLI + existing A2 suites, on the pinned proof host only. No production pin override.
fva=${FVA_ACCEPT_FVA:-$root/.lake/build/bin/fva}
cache_var=${FVA_ACCEPT_CANARY_CACHE_VAR:-}
package_ready() {
	[[ -s $root/fvaRecheck/lakefile.toml ]] || { echo 'missing fvaRecheck package'; return 2; }
}
binary_ready() {
	package_ready || return $?
	[[ -x $fva ]] || { echo "missing built fva ($fva)"; return 2; }
	command -v jq >/dev/null || return 2
}
private_cache() {
	# The caller names the production cache knob, which U38 does not spell. Ignoring it cannot pass.
	local dest=$1
	[[ $cache_var =~ ^FVA_[A-Z0-9_]*CACHE[A-Z0-9_]*$ ]] || {
		echo 'FVA_ACCEPT_CANARY_CACHE_VAR must name the private canary cache setting' >&2
		return 2
	}
	mkdir -m 700 "$dest" || return 2
	printf '%s=%s\n' "$cache_var" "$dest"
}
cache_used() {
	local n
	n=$(find "$1" -type f | wc -l) || return 2
	printf 'private canary cache: initially empty, %s files after run\n' "$n"
	((n > 0))
}
cold_suite() {
	local stem=$1 setting rc
	shift
	package_ready || return $?
	setting=$(private_cache "$work/cache-$stem") || return $?
	env "$setting" FVA_SUBJECT_CACHE= FVA_INIT_CACHE= "$@"
	rc=$?
	((rc == 0)) || return "$rc"
	cache_used "$work/cache-$stem"
}
check U41.A2-trust 0 cold_suite trust "$root/scripts/test-trust"
check U41.A2-subjects 0 cold_suite subjects "$root/scripts/test-subjects"
check U41.A2-init 0 cold_suite init "$root/scripts/test-init"

matrix_rows() {
	awk -F '\t' '
		/^#/ || NF == 0 {next}
		$1 == "kernel" && $2 == "canary" && $3 == "kind" && $4 == "status" {next}
		NF >= 4 && $3 ~ /^(bad|good)$/ && $4 ~ /^(accept|reject|decline|crash|timeout)$/ {
			print $1 "\t" $2 "\t" $3 "\t" $4; n++; next
		}
		{bad++} END {exit (bad || n != 1164)}' "$1" | LC_ALL=C sort
}
a2_matrix() {
	local setting rc
	binary_ready || return $?
	"$root/scripts/fetch-canaries" || return 2
	setting=$(private_cache "$work/cache-matrix") || return $?
	env "$setting" "$fva" trust-matrix --canary-limit 120 >"$record/U41.matrix.raw" 2>"$record/U41.matrix.stderr"
	rc=$?
	((rc == 0)) || { cat "$record/U41.matrix.stderr"; return "$rc"; }
	matrix_rows "$root/trust/canaries/matrix.tsv" >"$record/U41.matrix.want" || return 2
	matrix_rows "$record/U41.matrix.raw" >"$record/U41.matrix.got" || return 1
	cmp -s "$record/U41.matrix.want" "$record/U41.matrix.got" || {
		diff -u "$record/U41.matrix.want" "$record/U41.matrix.got" | head -40
		return 1
	}
	cache_used "$work/cache-matrix" || return $?
	echo 'matrix: 1164 exact (kernel, canary, kind, status) rows'
}
check U41.A2-matrix 0 a2_matrix

# The old public test-trust fixture pins this known-false export and its actual accept/reject pair.
false_specimen() {
	if [[ ! -s $work/false.tsv ]]; then
		awk -F '\t' '$1 == "prelude-15704/replaced-prelude" && $3 == "bad" {print; n++} END {exit n!=1}' \
			"$root/trust/canaries/set.tsv" >"$work/false.tsv" || return 2
		awk -F '\t' '$2 == "prelude-15704/replaced-prelude" {print}' \
			"$root/trust/canaries/known.tsv" >"$work/false-known.tsv" || return 2
		[[ -s $work/false-known.tsv ]] || return 2
		: >"$work/no-known.tsv"
	fi
}
clean_trust() {
	local setting=$1
	shift
	env "$setting" "$fva" trust "$root" --spec-module FVATest.Cheats.Clean.Spec \
		--root-module FVATest.Cheats.Clean "$@"
}
# U38 names the Report fields, not whether replay data sits at JSON top level or inside .report.
json_report='def r: if (.report? | type == "object" and has("replay") and has("selected")) then .report else . end;
	def status: IN("accept","reject","decline","crash","timeout");
	def completeReplay: (.selected | length > 0 and length == (unique|length)) and
		([.replay[].kernel] == .selected) and all(.replay[]; .status | status);
	def modeOk: .kernelMode | IN("full","nested","noNet","off");'
cli_json() {
	local stem=$1 want=$2 mode=$3 setting rc
	shift 3
	binary_ready || return $?
	false_specimen || return $?
	setting=$(private_cache "$work/cache-$stem") || return $?
	clean_trust "$setting" --json --canary-set "$work/false.tsv" "$@" \
		>"$record/$stem.json" 2>"$record/$stem.stderr"
	rc=$?
	if ((rc != want)); then
		cat "$record/$stem.stderr"
		echo "fva trust rc=$rc expected $want"
		return 1
	fi
	jq -e --arg mode "$mode" "$json_report"' (r | completeReplay and modeOk and
		(if $mode == "paranoid" then (.selected|sort)==(["leanchecker","leanchecker-paranoid","lean4lean","nanoda","con-leche","con-ron"]|sort)
		else .selected==["leanchecker","con-leche"] end) and
		(if $mode == "off" then .kernelMode == "off" else .kernelMode != "off" end) and
		all(.canaries[]; (.knownAccept|type=="boolean") and (.status|status)))' "$record/$stem.json" >/dev/null || return 1
	cache_used "$work/cache-$stem"
}
false_canary_cli() {
	local known=$1 stem=U41.false-$1 arg expected
	if [[ $known == yes ]]; then arg=$work/false-known.tsv; expected=0; else arg=$work/no-known.tsv; expected=1; fi
	cli_json "$stem" "$expected" default --known "$arg" || return $?
	jq -e --arg known "$known" "$json_report"' (.verdict == (if $known=="yes" then "pass" else "fail" end)) and
		(if $known=="yes" then .issues==[] else ([.issues[].tag]|unique)==["checker"] end) and
		(r | ([.replay[].status] | all(. == "accept" or . == "decline")) and
			(any(.replay[]; .kernel=="con-leche" and .status=="accept")) and
			(.canaries | length==2 and
			 any(.[]; .kernel=="leanchecker" and .canary=="prelude-15704/replaced-prelude" and
				.status=="accept" and .knownAccept==($known=="yes")) and
			 any(.[]; .kernel=="con-leche" and .canary=="prelude-15704/replaced-prelude" and
				.status=="reject" and .knownAccept==false)))' "$record/$stem.json"
}
check U41.A5-unlisted-false-canary 0 false_canary_cli no
check U41.A5-known-control 0 false_canary_cli yes
paranoid_json() {
	cli_json U41.paranoid 0 paranoid --paranoid --known "$work/false-known.tsv" || return $?
	jq -e '.verdict=="pass"' "$record/U41.paranoid.json"
}
check U41.C11-paranoid-selection 0 paranoid_json
mode_off() {
	# Trusted, committed Clean fixture only; --no-sandbox is the contract's explicit off mode.
	local setting rc
	cli_json U41.off 0 off --no-sandbox --known "$work/false-known.tsv" || return $?
	setting="$cache_var=$work/cache-U41.off"
	clean_trust "$setting" --no-sandbox --canary-set "$work/false.tsv" --known "$work/false-known.tsv" \
		>"$record/U41.off.plain" 2>"$record/U41.off.stderr"
	rc=$?
	((rc == 0)) || return 1
	grep -A 10 '^Kernel replay' "$record/U41.off.plain" | grep -Eq '(^|[^[:alnum:]])off([^[:alnum:]]|$)|unsandboxed|no.sandbox'
}
check U41.C11-off-mode 0 mode_off
no_json_verdict() {
	# A report object with a verdict (even one inside a JSON array/stream) is forbidden on infra.
	! jq -e 'any(..|objects; has("verdict"))' "$1" >/dev/null 2>&1 &&
		! grep -Eq '^fva trust: (PASS|FAIL)' "$1"
}
invalid_limit() {
	local opt=$1 setting rc path=$record/U41.invalid-$1
	binary_ready || return $?
	setting=$(private_cache "$work/cache-invalid-$opt") || return $?
	clean_trust "$setting" --json "--$opt" 0 >"$path.json" 2>"$path.stderr"
	rc=$?
	((rc == 2)) && no_json_verdict "$path.json"
}
check U41.C11-zero-kernel-limit 0 invalid_limit kernel-limit
check U41.C11-zero-canary-limit 0 invalid_limit canary-limit

# A4: a private copy of the caller's installation, not the running toolchain. All pin values stay
# unchanged. Use append-one-byte so an executable/library remains otherwise byte-identical.
copy_sysroot() {
	binary_ready || return $?
	local source actual
	source=$(lean --print-prefix) || return 2
	source=$(readlink -f "$source") || return 2
	[[ -d $source/bin && -d $source/lib ]] || return 2
	if [[ ! -d $work/sysroot ]]; then
		mkdir -m 700 "$work/sysroot" || return 2
		cp -a --reflink=auto "$source/." "$work/sysroot/" || return 2
	fi
	actual=$(PATH="$work/sysroot/bin:$PATH" lean --print-prefix) || return 2
	[[ $(readlink -f "$actual") == "$(readlink -f "$work/sysroot")" ]] || {
		echo 'copied toolchain does not resolve as the caller sysroot'; return 2;
	}
	original_sysroot=$source
}
pin_cli() (
	local kind=$1 rel name target orig before backup setting rc bundle result copied_root prefix
	copy_sysroot || return $?
	case $kind in
	exe | explain) rel=bin/con-leche ;;
	library) rel=lib/lean/libleanshared.so ;;
	*) return 2 ;;
	esac
	name=${rel##*/}
	copied_root=$(readlink -f "$work/sysroot") || return 2
	target=$(readlink -f "$work/sysroot/$rel") || return 2
	orig=$(readlink -f "$original_sysroot/$rel") || return 2
	[[ -f $target && -f $orig && $target == "$copied_root/"* && $target != "$orig" ]] || {
		echo "fixture pin target $rel absent or outside private sysroot"; return 2;
	}
	cmp -s "$target" "$orig" || return 2
	before=$(stat -c %s "$target") || return 2
	backup=$work/pin-$kind.clean
	cp -a --reflink=auto "$target" "$backup" || return 2
	trap 'mv -f -- "$backup" "$target"' EXIT
	printf '\0' >>"$target" || return 2
	[[ $(stat -c %s "$target") == "$((before + 1))" ]] && cmp -s "$backup" "$orig" || return 2
	setting=$(private_cache "$work/cache-pin-$kind") || return $?
	bundle=$work/bundle-pin-$kind
	result=$record/U41.pin-$kind
	if [[ $kind == explain ]]; then
		# The checked-in explanation exists: an unrelated fresh LLM call is never intended here.
		[[ -s $root/FVATest/Examples/Toy/fva-explain.json ]] || return 2
		PATH="$work/sysroot/bin:$PATH" env "$setting" "$fva" explain "$root" \
			--spec-module FVATest.Examples.Toy.Spec --root-module FVATest.Examples.Toy \
			>"$result.out" 2>"$result.err"
	else
		PATH="$work/sysroot/bin:$PATH" FVA_TRUST_BUNDLE="$bundle" clean_trust "$setting" --json \
			>"$result.out" 2>"$result.err"
	fi
	rc=$?
	printf 'pin %s: fva rc=%s\n' "$kind" "$rc"
	prefix='fva trust: cannot re-check:'
	[[ $kind != explain ]] || prefix='cannot re-check:'
	if ! ((rc == 2)) || ! grep -Fq "$prefix" "$result.err" ||
		! grep -Fq "$name" "$result.err" || ! no_json_verdict "$result.out"; then
		cat "$result.err"
		return 1
	fi
	if [[ $kind != explain ]]; then
		[[ -s $bundle/infra.txt && -f $bundle/manifest.tsv ]] || return 1
		awk -F '\t' 'NR > 1 && NF {n++} END {exit n!=0}' "$bundle/manifest.tsv" || return 1
	fi
	# Zero entries after refused preflight (API spy grades zero actual launch/cache-lookups).
	[[ -z $(find "$work/cache-pin-$kind" -type f -print -quit) ]] && cmp -s "$backup" "$orig"
)
check U41.A4-executable 0 pin_cli exe
check U41.A4-library 0 pin_cli library
check U41.C12-explain-infra 0 pin_cli explain

exporter_failure() (
	local target backup setting rc stem=$record/U41.exporter copied_root
	copy_sysroot || return $?
	false_specimen || return $?
	copied_root=$(readlink -f "$work/sysroot") || return 2
	target=$(readlink -f "$work/sysroot/bin/leanexport") || return 2
	[[ -x $target && $target == "$copied_root/"* ]] || return 2
	backup=$work/exporter.clean
	mv -- "$target" "$backup" || return 2
	trap 'mv -f -- "$backup" "$target"' EXIT
	printf '%s\n' '#!/bin/sh' 'echo "fixture exporter failure" >&2' 'exit 1' >"$target" && chmod +x "$target" || return 2
	setting=$(private_cache "$work/cache-exporter") || return $?
	PATH="$work/sysroot/bin:$PATH" clean_trust "$setting" --json --canary-set "$work/false.tsv" \
		--known "$work/false-known.tsv" >"$stem.json" 2>"$stem.err"
	rc=$?
	((rc == 1)) || { cat "$stem.err"; return 1; }
	jq -e "$json_report"' .verdict=="fail" and ([.issues[].tag]|unique)==["replay"] and
		(r | .selected==["leanchecker","con-leche"] and .replay==[] and
		(.canaries|length==2 and all(.[]; .status|status)))' "$stem.json"
)
check U41.C11-exporter-failure 0 exporter_failure
build_failure() {
	local p=$work/broken rc
	binary_ready || return $?
	mkdir "$p" || return 2
	cp "$root/lean-toolchain" "$p/lean-toolchain" || return 2
	printf '%s\n' 'name = "broken"' 'defaultTargets = ["Broken"]' '[[lean_lib]]' 'name = "Broken"' >"$p/lakefile.toml"
	printf '%s\n' '{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"broken","lakeDir":".lake"}' >"$p/lake-manifest.json"
	printf '%s\n' 'def incomplete : Nat :=' >"$p/Broken.lean"
	"$fva" trust "$p" --spec-module Broken --json >"$record/U41.build-failure.json" 2>"$record/U41.build-failure.err"
	rc=$?
	((rc == 1)) && jq -e '.verdict=="fail" and .issues[0].tag=="build"' "$record/U41.build-failure.json"
}
check U41.C11-build-failure-json 0 build_failure

init_vendor() {
	local p=$work/init-vendor f
	binary_ready || return $?
	"$fva" init "$p" --lib Demo --wasm "$root/FVATest/Examples/Toy/toy.wasm" || return $?
	for f in lakefile.toml lake-manifest.json lean-toolchain LICENSE FvaRecheck/Spec.lean FvaRecheck/Spec/Rules.lean; do
		[[ -s $p/fva/fvaRecheck/$f ]] || { echo "vendored $f absent"; return 1; }
	done
	for f in lean-toolchain LICENSE FvaRecheck/Spec.lean FvaRecheck/Spec/Rules.lean; do
		cmp -s "$root/fvaRecheck/$f" "$p/fva/fvaRecheck/$f" || return 1
	done
	[[ ! -e $p/fva/fvaRecheck/.lake ]] && jq -e '.packages==[]' "$p/fva/fvaRecheck/lake-manifest.json"
}
check U41.C12-vendor-package 0 init_vendor
init_clash() {
	local n rc
	binary_ready || return $?
	for n in fvaRecheck FVARECHECK FvaReCheck; do
		"$fva" init "$work/$n" --lib Demo
		rc=$?
		((rc == 2)) && [[ ! -e $work/$n ]] || return 1
	done
}
check U41.C12-vendor-name-clash 0 init_clash

# Can run on the pre-unit revision without a Lean/toolchain. No real fva is invoked.
subject_rc() {
	local kind=$1 want=$2 stub=$work/subject-stub-$1 rc
	cat >"$stub" <<'STUB'
#!/usr/bin/env bash
case $FIXTURE_SUBJECT_RESULT in
ok) printf '%s\n' 'fva trust: PASS' 'Read these: 5 code lines'; exit 0 ;;
infra) echo 'fva trust: cannot re-check: fixture pin' >&2; exit 2 ;;
mixed) if [[ " $* " == *' --paranoid '* ]]; then echo 'fva trust: FAIL'; exit 1; fi
	echo 'fva trust: cannot re-check: fixture pin' >&2; exit 2 ;;
esac
STUB
	chmod +x "$stub" || return 2
	printf '%s\n' 'Fixture.Root Fixture.Spec - 5' |
		TMPDIR="$work" FVA="$stub" FIXTURE_SUBJECT_RESULT="$kind" FVA_SUBJECT_CACHE='' FVA_SUBJECT_BUNDLES='' FVA_SUBJECT_REPORTS='' FVA_SUBJECT_MODES='default paranoid' \
		FVA_SUBJECT_JOBS=1 FVA_SUBJECT_MEM=16 FVA_SUBJECT_CPUS=8 "$root/scripts/subject-matrix"
	rc=$?
	((rc == want)) || { echo "subject-matrix rc=$rc expected $want"; return 1; }
}
check U41.C12-subject-infra 0 subject_rc infra 2
check U41.C12-subject-infra-mixed 0 subject_rc mixed 2
check U41.C12-subject-control 0 subject_rc ok 0
bench_preparation() {
	package_ready || return $?
	FVA_BENCH_HOME="$work/bench" "$root/bench/tests/check-prep"
}
check U41.C12-bench-prep 0 bench_preparation
