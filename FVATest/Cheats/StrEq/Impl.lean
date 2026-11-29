/-! A Lean-native subject returning a string: no lifted module, so no `decode_eq` brings the
string machinery into the export. -/

namespace Cheats.StrEq

/-- The subject's greeting. -/
def greeting : String := "id"

end Cheats.StrEq
