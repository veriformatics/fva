# D102 paired ledger (protocol.md Run 2 addendum): two arms' joined rows (score's columns: id,
# stratum, family, requirement, gold, determinate, admissible, prediction, port, review) on the rows
# both share, the moved packages (-v moved="id …") and rows whose gold changed left out.
function sorted(arr, out,   k, n, i, j, x) {
	n = 0
	for (k in arr) out[++n] = k
	for (i = 2; i <= n; i++) for (j = i; j > 1 && out[j] < out[j - 1]; j--) { x = out[j]; out[j] = out[j - 1]; out[j - 1] = x }
	return n
}
BEGIN {
	split(cls, C, " ")
	split("both_right wrong_right right_wrong wrong_same wrong_changed", T, " ")
	H["both_right"] = "both right"; H["wrong_right"] = "wrong → right"; H["right_wrong"] = "right → wrong"
	H["wrong_same"] = "both wrong, same"; H["wrong_changed"] = "both wrong, changed"
	nm = split(moved, M, " "); for (i = 1; i <= nm; i++) mv[M[i]] = 1
}
FNR == NR { k = $1 SUBSEP $4; g1[k] = $5; d1[k] = $6; a1[k] = $7; p1[k] = $8; next }
{
	k = $1 SUBSEP $4
	if (!(k in g1)) { miss++; next }
	seen[k] = 1
	if ($1 in mv) { ex[$1] = 1; nex++; next }
	if (g1[k] != $5 || d1[k] != $6 || a1[k] != $7) { gchg++; next }
	g = $5; r1 = p1[k]; r2 = $8
	if ($6 == "yes") {
		nd++
		if (r1 == g && r2 == g) t = "both_right"
		else if (r2 == g) t = "wrong_right"
		else if (r1 == g) t = "right_wrong"
		else if (r1 == r2) t = "wrong_same"
		else t = "wrong_changed"
		cnt[g SUBSEP t]++; tot[t]++
		if (t == "wrong_right") { fg[$3]++; pg[$1]++; fam[$3] = 1 }
		if (t == "right_wrong") { fl[$3]++; pl[$1]++; fam[$3] = 1 }
		if (r1 != r2) tr[g ": " r1 " → " r2]++
		if (g != "matches" && r1 != "matches" && r2 == "matches") fmi++
		if (g != "matches" && r1 == "matches" && r2 != "matches") fmr++
	} else {
		ni++
		i1 = index("|" $7 "|", "|" r1 "|") > 0; i2 = index("|" $7 "|", "|" r2 "|") > 0
		it[(i1 ? "in" : "out") " → " (i2 ? "in" : "out")]++
	}
}
END {
	for (k in g1) if (!(k in seen)) miss++
	print "## Paired ledger (run 1 → run 2: unmoved packages, gold unchanged)"
	print ""
	ne = sorted(ex, E); el = ""; for (i = 1; i <= ne; i++) el = el (el ? ", " : "") E[i]
	printf "Rows compared: %d determinate, %d indeterminate; left out: %d rows of %d moved packages (%s), %d rows whose gold changed, %d rows in one arm alone\n", nd, ni, nex, ne, (el ? el : "none"), gchg, miss
	print ""
	printf "| gold class |"; for (j = 1; j <= 5; j++) printf " %s |", H[T[j]]; print ""
	printf "|---|"; for (j = 1; j <= 5; j++) printf "---|"; print ""
	for (c = 1; c <= 6; c++) { printf "| %s |", C[c]; for (j = 1; j <= 5; j++) printf " %d |", cnt[C[c] SUBSEP T[j]]; print "" }
	printf "| all |"; for (j = 1; j <= 5; j++) printf " %d |", tot[T[j]]; print ""
	print ""
	printf "Net (wrong → right minus right → wrong): %+d of %d determinate rows\n", tot["wrong_right"] - tot["right_wrong"], nd
	printf "False matches (gold other than matches): introduced %d, removed %d\n", fmi, fmr
	print ""
	print "Changed verdicts (gold: run 1 → run 2):"
	print ""
	n = sorted(tr, R); if (!n) print "none"; for (i = 1; i <= n; i++) printf "- %s: %d\n", R[i], tr[R[i]]
	print ""
	print "| family | wrong → right | right → wrong |"
	print "|---|---|---|"
	n = sorted(fam, F); if (!n) print "| none | 0 | 0 |"; for (i = 1; i <= n; i++) printf "| %s | %d | %d |\n", F[i], fg[F[i]], fl[F[i]]
	print ""
	n1 = sorted(pg, PG); n2 = sorted(pl, PL)
	s1 = ""; for (i = 1; i <= n1; i++) s1 = s1 (s1 ? ", " : "") PG[i]
	s2 = ""; for (i = 1; i <= n2; i++) s2 = s2 (s2 ? ", " : "") PL[i]
	printf "Packages with a gain: %d (%s); with a loss: %d (%s)\n", n1, (s1 ? s1 : "none"), n2, (s2 ? s2 : "none")
	print ""
	printf "Indeterminate rows (delivered label admissible): in → in %d, in → out %d, out → in %d, out → out %d\n", it["in → in"], it["in → out"], it["out → in"], it["out → out"]
}
