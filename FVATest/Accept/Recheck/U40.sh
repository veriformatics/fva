# shellcheck shell=bash
# shellcheck disable=SC2154 # globals supplied by the suite runner
# These positive checks run the generators' guard modes. Their mutation plants are C15/test-checks.
recheck_kernel_pins() {
	if [[ ! -x $root/scripts/make-kernel-pins ]]; then
		echo 'missing scripts/make-kernel-pins (C6)'
		return 2
	fi
	"$root/scripts/make-kernel-pins" --check
}
recheck_source_key() {
	if [[ ! -x $root/scripts/make-recheck-key ]]; then
		echo 'missing scripts/make-recheck-key (C9)'
		return 2
	fi
	"$root/scripts/make-recheck-key" --check
}
check U40.C6-kernel-pins 0 recheck_kernel_pins
check U40.C9-source-key 0 recheck_source_key
