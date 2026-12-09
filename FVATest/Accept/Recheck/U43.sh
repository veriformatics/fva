# shellcheck shell=bash
# shellcheck disable=SC2154 # globals supplied by scripts/test-accept-recheck
# Scheduled phase-close obligations; run on the proof host / CI, not a desktop toolchain.
close_release() {
	[[ -x $root/scripts/check-recheck ]] || { echo 'missing release gate'; return 2; }
	"$root/scripts/check-recheck" --released
}
check U43.A1-released-close 0 close_release
close_bustools() {
	local var=${FVA_ACCEPT_CANARY_CACHE_VAR:-} cache=$work/close-cache
	[[ -s $root/fvaRecheck/lakefile.toml ]] || { echo 'missing fvaRecheck package'; return 2; }
	[[ $var =~ ^FVA_[A-Z0-9_]*CACHE[A-Z0-9_]*$ ]] || { echo 'private canary cache knob absent'; return 2; }
	mkdir -m 700 "$cache" || return 2
	env "$var=$cache" FVA_SUBJECT_SCHEDULED=1 FVA_SUBJECT_CACHE= FVA_SUBJECT_MODES='default paranoid' \
		"$root/scripts/test-subjects" --dir Bustools
}
check U43.A2-bustools-both 0 close_bustools
