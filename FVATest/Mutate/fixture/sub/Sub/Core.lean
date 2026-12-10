/-! Mutation-check fixture (D122 C12): a module of a local path package. -/

namespace Sub

/-- Pinned by `Sub.triple_two`, a theorem of this package. -/
def triple (n : Nat) : Nat := n * 3

/-- Pinned by `Fix.half_ten`, a theorem of the root package. -/
def half (n : Nat) : Nat := n / 2

end Sub
