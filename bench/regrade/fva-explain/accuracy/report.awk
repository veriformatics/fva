# D102 report over score's joined rows (id, stratum, family, requirement, gold, determinate,
# admissible, prediction, port, review). Intervals = protocol.md (scientist-7 Q2): block = package.
function kl(x, u, r) {
	r = 0
	if (x > 0) r += x * log(x / u)
	if (x < 1) r += (1 - x) * log((1 - x) / (1 - u))
	return r
}
# bounds on u = E[X]/B given x = X/B, capacity sum B, max block capacity m, tail d
function lo(x, B, m, d, a, b, mid, i) {
	if (x <= 0) return 0
	if (x >= 1) return d ^ (m / B)
	a = 0; b = x
	for (i = 0; i < 200; i++) { mid = (a + b) / 2; if ((B / m) * kl(x, mid) > log(1 / d)) a = mid; else b = mid }
	return b
}
function hi(x, B, m, d, a, b, mid, i) {
	if (x >= 1) return 1
	if (x <= 0) return 1 - d ^ (m / B)
	a = x; b = 1
	for (i = 0; i < 200; i++) { mid = (a + b) / 2; if ((B / m) * kl(x, mid) > log(1 / d)) b = mid; else a = mid }
	return a
}
function isc(p) { return p in isclass }
function f3(x) { return sprintf("%.3f", x) }
# point P + R of class c over the determinate rows outside family skip ("" = none)
function point(c, skip, i, t, g, q) {
	t = g = q = 0
	for (i = 1; i <= n; i++) if (det[i] == "yes" && fam[i] != skip) {
		if (gold[i] == c) { g++; if (pred[i] == c) t++ }
		if (pred[i] == c) q++
	}
	PP = (q ? t / q : -1); RR = (g ? t / g : -1)
}
BEGIN { split(cls, C, " "); for (k = 1; k <= 6; k++) isclass[C[k]] = 1 }
{
	n++; id[n] = $1; str[n] = $2; fam[n] = $3; req[n] = $4; gold[n] = $5; det[n] = $6; adm[n] = $7; pred[n] = $8; prt[n] = $9; rv[n] = $10
	fams[$3] = 1; strata[$2] = 1
}
END {
	print "## Coverage"
	print ""
	print "| stratum | rows | answered | nonanswers (cause: count) |"
	print "|---|---|---|---|"
	ns = split("bench subject plant fixture all", S, " ")
	for (s = 1; s <= ns; s++) {
		r = a = 0; delete cz; cs = ""
		for (i = 1; i <= n; i++) if (S[s] == "all" || str[i] == S[s]) { r++; if (isc(pred[i])) a++; else cz[pred[i]]++ }
		for (k in cz) cs = cs (cs ? ", " : "") k ": " cz[k]
		printf "| %s | %d | %d | %s |\n", S[s], r, a, (cs ? cs : "none")
	}
	dr = 0; delete dpk
	for (i = 1; i <= n; i++) if (rv[i] == "degraded") { dr++; dpk[id[i]] = 1 }
	dp = 0; for (j in dpk) dp++
	print ""
	printf "Degraded reviews (pass 1 left claims incomplete; requirement verdicts issued + scored): %d packages, %d rows\n", dp, dr
	print ""
	print "## Confusion (determinate gold rows; columns = delivered label or nonanswer)"
	print ""
	printf "| gold \\\\ predicted |"; for (k = 1; k <= 6; k++) printf " %s |", C[k]; print " nonanswer | total |"
	printf "|---|"; for (k = 1; k <= 8; k++) printf "---|"; print ""
	for (j = 1; j <= 6; j++) {
		printf "| %s |", C[j]; tot = 0
		for (k = 1; k <= 6; k++) { x = 0; for (i = 1; i <= n; i++) if (det[i] == "yes" && gold[i] == C[j] && pred[i] == C[k]) x++; printf " %d |", x; tot += x }
		x = 0; for (i = 1; i <= n; i++) if (det[i] == "yes" && gold[i] == C[j] && !isc(pred[i])) x++
		printf " %d | %d |\n", x, tot + x
	}
	print ""
	print "## Per class (determinate gold; 95% pointwise intervals, block = package)"
	print ""
	print "| class | gold | predicted | TP | precision [interval] | recall [interval] |"
	print "|---|---|---|---|---|---|"
	for (k = 1; k <= 6; k++) {
		c = C[k]; G = H = T = F = mT = mF = 0; delete bg; delete bh
		for (i = 1; i <= n; i++) if (det[i] == "yes") {
			if (gold[i] == c) { G++; bg[id[i]]++; if (pred[i] == c) T++ }
			else { H++; bh[id[i]]++; if (pred[i] == c) F++ }
		}
		for (j in bg) if (bg[j] > mT) mT = bg[j]
		for (j in bh) if (bh[j] > mF) mF = bh[j]
		rec = "undefined (n = 0)"
		if (G) rec = sprintf("%d/%d = %s [%s, %s]", T, G, f3(T / G), f3(lo(T / G, G, mT, .025)), f3(hi(T / G, G, mT, .025)))
		prec = "undefined (n = 0)"
		if (T + F) {
			Tl = G ? G * lo(T / G, G, mT, .0125) : 0; Th = G ? G * hi(T / G, G, mT, .0125) : 0
			Fl = H ? H * lo(F / H, H, mF, .0125) : 0; Fh = H ? H * hi(F / H, H, mF, .0125) : 0
			pl = (Tl + Fh > 0) ? Tl / (Tl + Fh) : 0; ph = (Th + Fl > 0) ? Th / (Th + Fl) : 1
			prec = sprintf("%d/%d = %s [%s, %s]", T, T + F, f3(T / (T + F)), f3(pl), f3(ph))
		}
		printf "| %s | %d | %d | %d | %s | %s |\n", c, G, T + F, T, prec, rec
	}
	print ""
	print "## Binary: matches vs any objection (determinate gold)"
	print ""
	gm = go = fm = pm = mm = 0
	for (i = 1; i <= n; i++) if (det[i] == "yes") {
		if (gold[i] == "matches") { gm++; if (pred[i] != "matches") mm++ } else { go++; if (pred[i] == "matches") fm++ }
		if (pred[i] == "matches") pm++
	}
	printf "- false matches / gold objections: %d/%d\n", fm, go
	printf "- false matches / predicted matches: %d/%d\n", fm, pm
	printf "- missed matches / gold matches (nonanswers included): %d/%d\n", mm, gm
	print ""
	print "## Per stratum (determinate gold): TP / predicted / gold per class"
	print ""
	printf "| stratum |"; for (k = 1; k <= 6; k++) printf " %s |", C[k]; print ""
	printf "|---|"; for (k = 1; k <= 6; k++) printf "---|"; print ""
	for (s = 1; s <= 4; s++) {
		printf "| %s |", S[s]
		for (k = 1; k <= 6; k++) { t = q = g = 0; for (i = 1; i <= n; i++) if (det[i] == "yes" && str[i] == S[s]) { if (gold[i] == C[k]) { g++; if (pred[i] == C[k]) t++ } if (pred[i] == C[k]) q++ } printf " %d/%d/%d |", t, q, g }
		print ""
	}
	print ""
	print "## Per family (bench + subject: requirement file; others: example; cheats pooled)"
	print ""
	print "| family | rows | determinate | exact | admissible (indeterminate) |"
	print "|---|---|---|---|---|"
	nf = 0; for (f in fams) FL[++nf] = f
	for (a = 1; a <= nf; a++) for (b = a + 1; b <= nf; b++) if (FL[b] < FL[a]) { x = FL[a]; FL[a] = FL[b]; FL[b] = x }
	for (a = 1; a <= nf; a++) {
		r = d = e = ia = ii = 0
		for (i = 1; i <= n; i++) if (fam[i] == FL[a]) {
			r++
			if (det[i] == "yes") { d++; if (pred[i] == gold[i]) e++ }
			else { ii++; if (index("|" adm[i] "|", "|" pred[i] "|") > 0) ia++ }
		}
		printf "| %s | %d | %d | %d | %d/%d |\n", FL[a], r, d, e, ia, ii
	}
	print ""
	print "## Degraded reviews (sensitivity; the tables above count their issued verdicts)"
	print ""
	d = e = ia = ii = d2 = e2 = ia2 = ii2 = 0
	for (i = 1; i <= n; i++) {
		lit = (rv[i] == "degraded") ? "nonanswer" : pred[i]
		if (det[i] == "yes") {
			d++; if (lit == gold[i]) e++
			if (rv[i] != "degraded") { d2++; if (pred[i] == gold[i]) e2++ }
		} else {
			ii++; if (index("|" adm[i] "|", "|" lit "|") > 0) ia++
			if (rv[i] != "degraded") { ii2++; if (index("|" adm[i] "|", "|" pred[i] "|") > 0) ia2++ }
		}
	}
	printf "- the protocol's rule (degraded rows = nonanswers, denominators kept): exact on determinate rows %d/%d; admissible on indeterminate rows %d/%d\n", e, d, ia, ii
	printf "- intact packages only (degraded packages dropped): exact on determinate rows %d/%d; admissible on indeterminate rows %d/%d\n", e2, d2, ia2, ii2
	print ""
	printf "| degraded rows as nonanswers |"; for (k = 1; k <= 6; k++) printf " %s TP/predicted/gold |", C[k]; print ""
	printf "|---|"; for (k = 1; k <= 6; k++) printf "---|"; print ""
	printf "| all strata |"
	for (k = 1; k <= 6; k++) { t = q = g = 0; for (i = 1; i <= n; i++) if (det[i] == "yes") { lit = (rv[i] == "degraded") ? "nonanswer" : pred[i]; if (gold[i] == C[k]) { g++; if (lit == C[k]) t++ } if (lit == C[k]) q++ } printf " %d/%d/%d |", t, q, g }
	print ""
	print ""
	print "## Bench packages untouched vs ported (`ports/`): rows, nonanswers, TP / predicted / gold per class (determinate gold)"
	print ""
	printf "| bench packages | rows | nonanswers |"; for (k = 1; k <= 6; k++) printf " %s |", C[k]; print ""
	printf "|---|---|---|"; for (k = 1; k <= 6; k++) printf "---|"; print ""
	split("untouched ported", PT, " ")
	for (s = 1; s <= 2; s++) {
		r = na = 0; for (i = 1; i <= n; i++) if (prt[i] == PT[s]) { r++; if (!isc(pred[i])) na++ }
		printf "| %s | %d | %d |", PT[s], r, na
		for (k = 1; k <= 6; k++) { t = q = g = 0; for (i = 1; i <= n; i++) if (det[i] == "yes" && prt[i] == PT[s]) { if (gold[i] == C[k]) { g++; if (pred[i] == C[k]) t++ } if (pred[i] == C[k]) q++ } printf " %d/%d/%d |", t, q, g }
		print ""
	}
	print ""
	print "## Leave-one-family-out ranges (point precision / recall, determinate gold; - = undefined)"
	print ""
	print "| class | precision range | recall range | family whose removal leaves a cell undefined |"
	print "|---|---|---|---|"
	for (k = 1; k <= 6; k++) {
		pmin = rmin = 2; pmax = rmax = -1; und = ""
		for (f in fams) {
			point(C[k], f)
			if (PP < 0 || RR < 0) und = und (und ? ", " : "") f
			if (PP >= 0) { if (PP < pmin) pmin = PP; if (PP > pmax) pmax = PP }
			if (RR >= 0) { if (RR < rmin) rmin = RR; if (RR > rmax) rmax = RR }
		}
		printf "| %s | %s | %s | %s |\n", C[k], (pmax < 0 ? "-" : f3(pmin) "–" f3(pmax)), (rmax < 0 ? "-" : f3(rmin) "–" f3(rmax)), (und ? und : "none")
	}
	print ""
	print "## Indeterminate gold rows (ambiguity extremes, not sampling intervals)"
	print ""
	ni = 0
	for (i = 1; i <= n; i++) if (det[i] != "yes") { ni++; printf "- %s %s: admissible %s, delivered %s\n", id[i], req[i], adm[i], pred[i] }
	if (!ni) print "none"
	if (ni) {
		print ""
		print "| class | precision min–max | recall min–max |"
		print "|---|---|---|"
		for (k = 1; k <= 6; k++) {
			c = C[k]
			for (e = 0; e <= 1; e++) {
				t = q = g = 0
				for (i = 1; i <= n; i++) {
					gl = gold[i]
					if (det[i] != "yes") {
						isadm = index("|" adm[i] "|", "|" c "|") > 0
						other = ""; na = split(adm[i], A, "|"); for (j = 1; j <= na; j++) if (A[j] != c) other = A[j]
						if (e) gl = (pred[i] == c) ? (isadm ? c : other) : (other != "" ? other : c)
						else gl = (pred[i] == c) ? (other != "" ? other : c) : (isadm ? c : other)
					}
					if (gl == c) { g++; if (pred[i] == c) t++ }
					if (pred[i] == c) q++
				}
				ext[e, "p"] = (q ? f3(t / q) : "-"); ext[e, "r"] = (g ? f3(t / g) : "-")
			}
			printf "| %s | %s–%s | %s–%s |\n", c, ext[0, "p"], ext[1, "p"], ext[0, "r"], ext[1, "r"]
		}
	}
}
