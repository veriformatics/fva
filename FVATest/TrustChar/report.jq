# Project the legacy checker-facing fields only. Recheck's new fields are additive.
if $set != "" and (.canarySet != $set or .known != $known) then
  error("canary/known input labels differ from the requested paths")
else . end
| {verdict,
   inputLabels: {canarySet: (.canarySet | type), known: (.known | type)},
   issues: (if .report.built == false then [.issues[0] | {tag, detail}]
            else [.issues[] | if (.tag == "replay" or .tag == "checker")
                              then {tag, detail} else {tag} end] | sort_by(.tag, .detail) end),
   report: (.report | {built, exportOk,
     replay: [.replay[] | {kernel, lineage, status}],
     canarySet: (.canarySet | sort),
     canaries: ([.canaries[] | {kernel, canary, knownAccept, status}] | sort_by(.kernel, .canary))})}
