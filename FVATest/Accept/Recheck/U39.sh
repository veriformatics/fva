# shellcheck shell=bash
# shellcheck disable=SC2154 # globals supplied by the suite runner
# Sourced by scripts/test-accept-recheck; C1/A1 and the package test driver it runs.
package_files() {
	local pkg=$root/fvaRecheck f
	for f in lakefile.toml lean-toolchain lake-manifest.json LICENSE; do
		if [[ ! -s $pkg/$f ]]; then
			echo "missing fvaRecheck/$f"
			return 2
		fi
	done
	command -v jq >/dev/null || return 2
	jq -e '.packages == []' "$pkg/lake-manifest.json" || return 1
	cmp -s "$root/lean-toolchain" "$pkg/lean-toolchain"
}
package_guard() {
	if [[ ! -x $root/scripts/check-recheck ]]; then
		echo 'missing scripts/check-recheck (C1 package gate)'
		return 2
	fi
	"$root/scripts/check-recheck"
}
package_pins() {
	if [[ ! -s $root/fvaRecheck/lean-toolchain ]]; then
		echo 'missing fvaRecheck/lean-toolchain'
		return 2
	fi
	"$root/scripts/check-pins"
}
package_update_manager() {
	local cfg=$root/renovate.json path pat matched
	command -v jq >/dev/null || return 2
	for path in lean-toolchain fvaRecheck/lean-toolchain; do
		matched=0
		while IFS= read -r pat; do
			if [[ $pat == /*/ ]]; then
				pat=${pat:1:-1}
				[[ $path =~ $pat ]] && matched=1
			else
				# Renovate also accepts globs.
				# shellcheck disable=SC2053
				[[ $path == $pat ]] && matched=1
			fi
		done < <(jq -r '.customManagers[] | select(.depNameTemplate == "leanprover/lean4") | .managerFilePatterns[]' "$cfg")
		if ((! matched)); then
			echo "Renovate Lean manager does not match $path"
			return 1
		fi
	done
	jq -e '.packageRules | any(.matchDepNames? | type == "array" and index("leanprover/lean4") != null and index("leanprover-community/mathlib4") != null)' "$cfg"
}
check U39.C1-package-files 0 package_files
check U39.A1-standalone 0 package_guard
check U39.C1-toolchain-pins 0 package_pins
check U39.C1-renovate 0 package_update_manager
