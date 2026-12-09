# Keep headings, run-set order, status words and every count; elapsed seconds and paths vary.
/^fva trust: / { print; verdict++ }
/^Kernel replay$/ { print; section="replay"; replay++; next }
/^Canaries \([0-9]+ known-false exports, .*; known acceptances .*\)$/ {
  sub(/, .*; known acceptances .*\)$/, ", <set>; known acceptances <known>)")
  print; section="canaries"; canaries++; next
}
section == "replay" && match($0, /^  [a-z0-9-]+ \([a-z0-9-]+\): (accepted|rejected|declined|crashed|timed out)/) {
  status=substr($0,1,RLENGTH)
  if ($0 !~ /\([0-9]+([.][0-9]+)? s\)/) bad=1
  print status " (<s>)"
}
section == "canaries" && /^  [a-z0-9-]+: [0-9]+ rejected, [0-9]+ declined, [0-9]+ crashed or timed out, [0-9]+ accepted$/ { print }
/^$/ { section="" }
END { exit (bad || verdict != 1 || replay != 1 || canaries != 1) }
