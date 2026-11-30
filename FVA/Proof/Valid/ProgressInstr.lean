import FVA.Proof.Valid.ProgressBase
import FVA.Proof.Valid.Aggregate

namespace FVA.Wasm.Valid

open FVA.Wasm FVA.Wasm.Exec

private theorem one {s : Store} {vs : List Val} {t : OpType}
    (h : List.Forall₂ (HasOpType s) vs [t]) : ∃ v, vs = [v] ∧ HasOpType s v t := by
  cases h with | cons hv hs => cases hs; exact ⟨_, rfl, hv⟩

private theorem two {s : Store} {vs : List Val} {t u : OpType}
    (h : List.Forall₂ (HasOpType s) vs [t, u]) :
    ∃ v w, vs = [v, w] ∧ HasOpType s v t ∧ HasOpType s w u := by
  cases h with | cons hv hs =>
    cases hs with | cons hw hs => cases hs; exact ⟨_, _, rfl, hv, hw⟩

private theorem three {s : Store} {vs : List Val} {t u w : OpType}
    (h : List.Forall₂ (HasOpType s) vs [t, u, w]) :
    ∃ v₁ v₂ v₃, vs = [v₁, v₂, v₃] ∧ HasOpType s v₁ t ∧ HasOpType s v₂ u ∧
      HasOpType s v₃ w := by
  cases h with | cons h₁ hs =>
    cases hs with | cons h₂ hs =>
      cases hs with | cons h₃ hs => cases hs; exact ⟨_, _, _, rfl, h₁, h₂, h₃⟩

private theorem one_i32 {s : Store} {vs : List Val}
    (h : List.Forall₂ (HasOpType s) vs [i32]) : ∃ v, vs = [.i32 v] := by
  obtain ⟨v, rfl, hv⟩ := one h
  obtain ⟨b, rfl⟩ := hasOp_i32.mp hv
  exact ⟨b, rfl⟩

private theorem four {s : Store} {vs : List Val} {t₁ t₂ t₃ t₄ : OpType}
    (h : List.Forall₂ (HasOpType s) vs [t₁, t₂, t₃, t₄]) :
    ∃ v₁ v₂ v₃ v₄, vs = [v₁, v₂, v₃, v₄] ∧ HasOpType s v₁ t₁ ∧ HasOpType s v₂ t₂ ∧
      HasOpType s v₃ t₃ ∧ HasOpType s v₄ t₄ := by
  cases h with | cons h₁ hs =>
    cases hs with | cons h₂ hs =>
      cases hs with | cons h₃ hs =>
        cases hs with | cons h₄ hs =>
          cases hs
          exact ⟨_, _, _, _, rfl, h₁, h₂, h₃, h₄⟩

private theorem five {s : Store} {vs : List Val} {t₁ t₂ t₃ t₄ t₅ : OpType}
    (h : List.Forall₂ (HasOpType s) vs [t₁, t₂, t₃, t₄, t₅]) :
    ∃ v₁ v₂ v₃ v₄ v₅, vs = [v₁, v₂, v₃, v₄, v₅] ∧ HasOpType s v₁ t₁ ∧ HasOpType s v₂ t₂ ∧
      HasOpType s v₃ t₃ ∧ HasOpType s v₄ t₄ ∧ HasOpType s v₅ t₅ := by
  cases h with | cons h₁ hs =>
    cases hs with | cons h₂ hs =>
      cases hs with | cons h₃ hs =>
        cases hs with | cons h₄ hs =>
          cases hs with | cons h₅ hs =>
            cases hs
            exact ⟨_, _, _, _, _, rfl, h₁, h₂, h₃, h₄, h₅⟩

/-- An impossible `any`/function kind below an abstract heap type. -/
macro (name := kindAbsurd) "kind_absurd" : tactic =>
  `(tactic| (simp [Valid.Check.absSub] at *))

private theorem three_i32 {s : Store} {vs : List Val}
    (h : List.Forall₂ (HasOpType s) vs [i32, i32, i32]) :
    ∃ d src n, vs = [.i32 d, .i32 src, .i32 n] := by
  obtain ⟨d, src, n, rfl, hd, hs, hn⟩ := three h
  obtain ⟨d, rfl⟩ := hasOp_i32.mp hd
  obtain ⟨src, rfl⟩ := hasOp_i32.mp hs
  obtain ⟨n, rfl⟩ := hasOp_i32.mp hn
  exact ⟨d, src, n, rfl⟩

private theorem ref_of_type {s : Store} {v : Val} {rt : RefType}
    (h : HasOpType s v (.val (.ref rt))) : ∃ r, v = .ref r := by
  cases v <;> simp_all [HasOpType, Val.HasType]

private theorem bits_of_type {s : Store} {v : Val} {t : NumType}
    (h : HasOpType s v (.val (.num t))) : ∃ n, v.numBits t = some n := by
  cases t <;> cases v <;> simp_all [HasOpType, Val.HasType, Val.numBits]

private theorem intBits_of_type {s : Store} {v : Val} {w : Width}
    (h : HasOpType s v (int w)) : ∃ n, v.intBits w = some n := by
  cases w with
  | w32 => obtain ⟨v, rfl⟩ := hasOp_i32.mp h; exact ⟨_, rfl⟩
  | w64 => obtain ⟨v, rfl⟩ := hasOp_i64.mp h; exact ⟨_, rfl⟩

private theorem zero_or_pos (n : BitVec 32) : n = 0 ∨ 0 < n.toNat := by
  rcases Nat.eq_zero_or_pos n.toNat with hz | hp
  · exact .inl (BitVec.eq_of_toNat_eq hz)
  · exact .inr hp

set_option maxHeartbeats 2000000 in
theorem instr_progress {H : HostSem} {s : Store} {f : Frame} {C : Context}
    {i : Instr} {st : StackType} {args : List Val} (hok : StoreOK s) (hi : InstrT C i st)
    (hf : FrameCtx s f C) (hargs : List.Forall₂ (HasOpType s) args st.ins) :
    FragmentProgress H s f C (vals args ++ [.plain i]) := by
  classical
  by_cases hn : Numeric i
  · obtain ⟨r, hr⟩ := numResults_nonempty hi hn hargs
    exact .step (.num hr)
  cases hi <;> simp only [Numeric, not_true_eq_false] at hn
  case iconst w n h =>
    cases hargs
    cases w with
    | w32 => exact .values [.i32 (BitVec.ofNatLT n h)]
    | w64 => exact .values [.i64 (BitVec.ofNatLT n h)]
  case fconst w n h =>
    cases hargs
    cases w with
    | w32 => exact .values [.f32 (BitVec.ofNatLT n h)]
    | w64 => exact .values [.f64 (BitVec.ofNatLT n h)]
  case refNull rt => cases hargs; exact .step .refNull
  case refIsNull rt =>
    obtain ⟨v, rfl, hv⟩ := one hargs
    obtain ⟨r, rfl⟩ := ref_of_type hv
    exact .step .refIsNull
  case refFunc x ft hx hr =>
    cases hargs
    obtain ⟨addr, fi, ha, _, _⟩ := hf.funcs hx
    exact .step (.refFunc ha)
  case drop t => obtain ⟨v, rfl, _⟩ := one hargs; exact .step .drop
  case select t ht | selectT t =>
    obtain ⟨v₁, v₂, v₃, rfl, _, _, h₃⟩ := three hargs
    obtain ⟨c, rfl⟩ := hasOp_i32.mp h₃
    exact .step .select
  case localGet x t hx hs =>
    cases hargs
    obtain ⟨v, hv, _⟩ := hf.locals hx hs
    exact .step (.localGet hv)
  case localSet x t hx =>
    obtain ⟨v, rfl, _⟩ := one hargs
    obtain ⟨ov, hov, _⟩ := hf.local hx
    exact .step (.localSet (List.getElem?_eq_some_iff.mp hov).1)
  case localTee x t hx => obtain ⟨v, rfl, _⟩ := one hargs; exact .step .localTee
  case globalGet x gt hx =>
    cases hargs
    obtain ⟨addr, g, ha, hg, _⟩ := hf.globals hx
    exact .step (.globalGet ha hg)
  case globalSet x t hx =>
    obtain ⟨v, rfl, _⟩ := one hargs
    obtain ⟨addr, g, ha, hg, _⟩ := hf.globals hx
    exact .step (.globalSet ha hg)
  case tableGet x tt hx =>
    obtain ⟨i, rfl⟩ := one_i32 hargs
    obtain ⟨addr, ti, ha, hti, _⟩ := hf.tables hx
    cases hr : ti.elem[i.toNat]? with
    | some r => exact .step (.tableGet ha hti hr)
    | none => exact .step (.tableGetTrap ha hti (List.getElem?_eq_none_iff.mp hr))
  case tableSet x tt hx =>
    obtain ⟨v, w, rfl, hv, hw⟩ := two hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp hv
    obtain ⟨r, rfl⟩ := ref_of_type hw
    obtain ⟨addr, ti, ha, hti, _⟩ := hf.tables hx
    by_cases hb : i.toNat < ti.elem.length
    · exact .step (.tableSet ha hti hb)
    · exact .step (.tableSetTrap ha hti (Nat.le_of_not_gt hb))
  case tableSize x tt hx =>
    cases hargs
    obtain ⟨addr, ti, ha, hti, _⟩ := hf.tables hx
    exact .step (.tableSize ha hti)
  case tableGrow x tt hx =>
    obtain ⟨v, w, rfl, hv, hw⟩ := two hargs
    obtain ⟨r, rfl⟩ := ref_of_type hv
    obtain ⟨n, rfl⟩ := hasOp_i32.mp hw
    exact .step (.tableGrowFail nofun)
  case tableFill x tt hx =>
    obtain ⟨v₁, v₂, v₃, rfl, h₁, h₂, h₃⟩ := three hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp h₁
    obtain ⟨r, rfl⟩ := ref_of_type h₂
    obtain ⟨n, rfl⟩ := hasOp_i32.mp h₃
    obtain ⟨addr, ti, ha, hti, _⟩ := hf.tables hx
    by_cases hb : i.toNat + n.toNat ≤ ti.elem.length
    · rcases zero_or_pos n with rfl | hp
      · exact .step (.tableFillZero ha hti (by simpa
          using hb))
      · exact .step (.tableFill ha hti hp hb)
    · exact .step (.tableFillTrap ha hti (Nat.lt_of_not_ge hb))
  case tableCopy x y tx ty he hx hy =>
    obtain ⟨d, src, n, rfl⟩ := three_i32 hargs
    obtain ⟨ax, Tx, hax, htx, _⟩ := hf.tables hx
    obtain ⟨ay, Ty, hay, hty, _⟩ := hf.tables hy
    by_cases hs : src.toNat + n.toNat ≤ Ty.elem.length
    · by_cases hd : d.toNat + n.toNat ≤ Tx.elem.length
      · rcases zero_or_pos n with rfl | hp
        · exact .step (.tableCopyZero hax hay htx hty
            (by simpa using hs)
            (by simpa using hd))
        · by_cases hc : d.toNat ≤ src.toNat
          · exact .step (.tableCopyUp hax hay htx hty hp hs hd hc)
          · exact .step (.tableCopyDown hax hay htx hty hp hs hd (Nat.lt_of_not_ge hc))
      · exact .step (.tableCopyTrap hax hay (.inr ⟨Tx, htx, Nat.lt_of_not_ge hd⟩))
    · exact .step (.tableCopyTrap hax hay (.inl ⟨Ty, hty, Nat.lt_of_not_ge hs⟩))
  case tableInit x y tt rt he hx hy =>
    obtain ⟨d, src, n, rfl⟩ := three_i32 hargs
    obtain ⟨ax, T, hax, htx, _⟩ := hf.tables hx
    obtain ⟨ay, E, hay, hey, _⟩ := hf.elems hy
    by_cases hs : src.toNat + n.toNat ≤ E.elem.length
    · by_cases hd : d.toNat + n.toNat ≤ T.elem.length
      · rcases zero_or_pos n with rfl | hp
        · exact .step (.tableInitZero hax hay htx hey
            (by simpa using hs)
            (by simpa using hd))
        · have hb : src.toNat < E.elem.length := by omega
          exact .step (.tableInit hax hay htx hey hp hs hd (List.getElem?_eq_getElem hb))
      · exact .step (.tableInitTrap hax hay (.inr ⟨T, htx, Nat.lt_of_not_ge hd⟩))
    · exact .step (.tableInitTrap hax hay (.inl ⟨E, hey, Nat.lt_of_not_ge hs⟩))
  case elemDrop x rt hx =>
    cases hargs
    obtain ⟨addr, ei, ha, hei, _⟩ := hf.elems hx
    exact .step (.elemDrop ha hei)
  case load t m lim ha hm =>
    obtain ⟨i, rfl⟩ := one_i32 hargs
    obtain ⟨addr, mem, hma, hmem, _⟩ := hf.mems hm
    by_cases hb : i.toNat + m.offset + t.bytes ≤ mem.size
    · exact .step (.load hma hmem hb)
    · exact .step (.loadTrap hma hmem (Nat.lt_of_not_ge hb))
  case loadPacked w p sx m lim hl ha hm =>
    obtain ⟨i, rfl⟩ := one_i32 hargs
    obtain ⟨addr, mem, hma, hmem, _⟩ := hf.mems hm
    by_cases hb : i.toNat + m.offset + p.bits / 8 ≤ mem.size
    · exact .step (.loadPacked hma hmem hb)
    · exact .step (.loadPackedTrap hma hmem (Nat.lt_of_not_ge hb))
  case store t m lim ha hm =>
    obtain ⟨v, w, rfl, hv, hw⟩ := two hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp hv
    obtain ⟨n, hn⟩ := bits_of_type hw
    obtain ⟨addr, mem, hma, hmem, _⟩ := hf.mems hm
    by_cases hb : i.toNat + m.offset + t.bytes ≤ mem.size
    · exact .step (.store hma hmem hn hb)
    · exact .step (.storeTrap hma hmem hn (Nat.lt_of_not_ge hb))
  case storePacked w p m lim hl ha hm =>
    obtain ⟨v, val, rfl, hv, hw⟩ := two hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp hv
    obtain ⟨n, hn⟩ := intBits_of_type hw
    obtain ⟨addr, mem, hma, hmem, _⟩ := hf.mems hm
    by_cases hb : i.toNat + m.offset + p.bits / 8 ≤ mem.size
    · exact .step (.storePacked hma hmem hn hb)
    · exact .step (.storePackedTrap hma hmem hn (Nat.lt_of_not_ge hb))
  case memorySize lim hm =>
    cases hargs
    obtain ⟨addr, mem, ha, hmem, _⟩ := hf.mems hm
    exact .step (.memorySize ha hmem)
  case memoryGrow lim hm =>
    obtain ⟨n, rfl⟩ := one_i32 hargs
    exact .step (.memoryGrowFail nofun)
  case memoryFill lim hm =>
    obtain ⟨d, v, n, rfl⟩ := three_i32 hargs
    obtain ⟨addr, mem, ha, hmem, _⟩ := hf.mems hm
    by_cases hb : d.toNat + n.toNat ≤ mem.size
    · rcases zero_or_pos n with rfl | hp
      · exact .step (.memoryFillZero ha hmem
          (by simpa using hb))
      · exact .step (.memoryFill ha hmem hp hb)
    · exact .step (.memoryFillTrap ha hmem (Nat.lt_of_not_ge hb))
  case memoryCopy lim hm =>
    obtain ⟨d, src, n, rfl⟩ := three_i32 hargs
    obtain ⟨addr, mem, ha, hmem, _⟩ := hf.mems hm
    by_cases hs : src.toNat + n.toNat ≤ mem.size
    · by_cases hd : d.toNat + n.toNat ≤ mem.size
      · rcases zero_or_pos n with rfl | hp
        · exact .step (.memoryCopyZero ha hmem
            (by simpa using hs)
            (by simpa using hd))
        · by_cases hc : d.toNat ≤ src.toNat
          · exact .step (.memoryCopyUp ha hmem hp hs hd hc)
          · exact .step (.memoryCopyDown ha hmem hp hs hd (Nat.lt_of_not_ge hc))
      · exact .step (.memoryCopyTrap ha hmem (.inr (Nat.lt_of_not_ge hd)))
    · exact .step (.memoryCopyTrap ha hmem (.inl (Nat.lt_of_not_ge hs)))
  case memoryInit x lim hm hd =>
    obtain ⟨d, src, n, rfl⟩ := three_i32 hargs
    obtain ⟨ma, mem, hma, hmem, _⟩ := hf.mems hm
    obtain ⟨da, di, hda, hdi⟩ := hf.datas hd
    by_cases hs : src.toNat + n.toNat ≤ di.data.length
    · by_cases hd : d.toNat + n.toNat ≤ mem.size
      · rcases zero_or_pos n with rfl | hp
        · exact .step (.memoryInitZero hma hda hmem hdi
            (by simpa using hs)
            (by simpa using hd))
        · have hb : src.toNat < di.data.length := by omega
          exact .step (.memoryInit hma hda hmem hdi hp hs hd (List.getElem?_eq_getElem hb))
      · exact .step (.memoryInitTrap hma hda hmem (.inr (Nat.lt_of_not_ge hd)))
    · exact .step (.memoryInitTrap hma hda hmem (.inl ⟨di, hdi, Nat.lt_of_not_ge hs⟩))
  case dataDrop x hd =>
    cases hargs
    obtain ⟨da, di, hda, hdi⟩ := hf.datas hd
    exact .step (.dataDrop hda hdi)
  case nop => cases hargs; exact .step .nop
  case unreachable t₁ t₂ =>
    simpa only [List.append_nil] using FragmentProgress.step (C := C)
      (StepP.seq (H := H) (s := s) (f := f) (vs := args) (rest := []) StepP.unreachable)
  case block bt body ft hb hs =>
    obtain ⟨ft', hft', hp, -⟩ := hf.blockType hb
    exact .step (.block hft' (by simpa only [ops, List.length_map, hp] using hargs.length_eq))
  case loop bt body ft hb hs =>
    obtain ⟨ft', hft', hp, -⟩ := hf.blockType hb
    exact .step (.loop hft' (by simpa only [ops, List.length_map, hp] using hargs.length_eq))
  case if_ bt thn els ft hb ht he =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl⟩ := one_i32 hlast
    have hstep : FragmentProgress H s f C
        [(Val.i32 v).instr, .plain (.if_ bt thn els)] := by
      by_cases hv : v = 0
      · subst v; exact .step .ifFalse
      · exact .step (.ifTrue hv)
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case br l ts t₁ t₂ ht =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    have hl : args.length = ts.length := by
      simpa only [ops, List.length_map] using hlast.length_eq
    simpa only [BlockCtx.fill, List.map_append, List.append_assoc, List.append_nil,
      Nat.zero_add] using FragmentProgress.branch (H := H) (s := s) (f := f)
      (BlockCtx.base pre []) ht hl
  case brIf l ts ht =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl⟩ := one_i32 hlast
    have hstep : FragmentProgress H s f C [(Val.i32 v).instr, .plain (.brIf l)] := by
      by_cases hv : v = 0
      · subst v; exact .step .brIfFalse
      · exact .step (.brIfTrue hv)
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case brTable ls l ts t₁ t₂ ht =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl⟩ := one_i32 hlast
    have hstep : FragmentProgress H s f C [(Val.i32 v).instr, .plain (.brTable ls l)] :=
      .step .brTable
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case return_ ts t₁ t₂ ht =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    have hl : args.length = ts.length := by
      simpa only [ops, List.length_map] using hlast.length_eq
    simpa only [BlockCtx.fill, List.map_append, List.append_assoc, List.append_nil] using
      FragmentProgress.return_ (H := H) (s := s) (f := f) (BlockCtx.base pre []) ht hl
  case call x ft hx =>
    obtain ⟨addr, fi, -, ha, _, _, _⟩ := hf.funcType hx
    simpa only [List.append_nil] using FragmentProgress.step (C := C)
      (StepP.seq (H := H) (s := s) (f := f) (vs := args) (rest := []) (StepP.call ha))
  case callIndirect x y tt ft hx he hy =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl⟩ := one_i32 hlast
    have hstep : FragmentProgress H s f C [(Val.i32 v).instr, .plain (.callIndirect x y)] := by
      by_cases ht : ∃ addr, CallTarget s f x y v addr
      · obtain ⟨addr, ht⟩ := ht; exact .step (.callIndirect ht)
      · exact .step (.callIndirectTrap (by simpa only [not_exists] using ht))
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case refAsNonNull h =>
    obtain ⟨v, rfl, hv⟩ := one hargs
    cases h with
    | none => exact hv.elim
    | some h =>
      obtain ⟨r, rfl⟩ := ref_of_type hv
      by_cases hr : r = .null
      · subst r; exact .step .refAsNonNullNull
      · exact .step (.refAsNonNull hr)
  case brOnNull l ts h hl =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl, hv⟩ := one hlast
    cases h with
    | none => exact hv.elim
    | some h =>
      obtain ⟨r, rfl⟩ := ref_of_type hv
      have hstep : FragmentProgress H s f C [(Val.ref r).instr, .plain (.brOnNull l)] := by
        by_cases hr : r = .null
        · subst r; exact .step .brOnNull
        · exact .step (.brOnNullValue hr)
      simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append] using hstep.prepend pre
  case brOnNonNull l ts n h hl =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl, hv⟩ := one hlast
    obtain ⟨r, rfl⟩ := ref_of_type hv
    have hstep : FragmentProgress H s f C [(Val.ref r).instr, .plain (.brOnNonNull l)] := by
      by_cases hr : r = .null
      · subst r; exact .step .brOnNonNullNull
      · exact .step (.brOnNonNull hr)
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case callRef y dt ft he hy =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl, hv⟩ := one hlast
    obtain ⟨r, rfl⟩ := ref_of_type hv
    have hstep : FragmentProgress H s f C [(Val.ref r).instr, .plain (.callRef y)] := by
      rcases ref_func_cases hok he hv with rfl | ⟨a, rfl⟩
      · exact .step .callRefNull
      · exact .step .callRef
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case returnCall =>
    obtain ⟨addr, fi, -, ha, _, _, _⟩ := hf.funcType (by assumption)
    simpa only [List.append_nil] using FragmentProgress.step (C := C)
      (StepP.seq (H := H) (s := s) (f := f) (vs := args) (rest := []) (StepP.returnCall ha))
  case returnCallRef y dt ft rs t₃ t₄ he hs hy hr =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl, hv⟩ := one hlast
    obtain ⟨r, rfl⟩ := ref_of_type hv
    have hstep : FragmentProgress H s f C [(Val.ref r).instr, .plain (.returnCallRef y)] := by
      rcases ref_func_cases hok he hv with rfl | ⟨a, rfl⟩
      · exact .step .returnCallRefNull
      · exact .step .returnCallRef
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case returnCallIndirect x y tt ft rs t₃ t₄ ht he hy hr hs =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl⟩ := one_i32 hlast
    have hstep : FragmentProgress H s f C
        [(Val.i32 v).instr, .plain (.returnCallIndirect x y)] := by
      by_cases ht : ∃ addr, CallTarget s f x y v addr
      · obtain ⟨addr, ht⟩ := ht; exact .step (.returnCallIndirect ht)
      · exact .step (.returnCallIndirectTrap (by simpa only [not_exists] using ht))
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case throw x ts t₁ t₂ h =>
    obtain ⟨ta, ti, hta, hti, hte⟩ := hf.tagType h
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    have hl : args.length = ts.length := by
      simpa only [ops, List.length_map] using hlast.length_eq
    have hstep : FragmentProgress H s f C (vals args ++ [.plain (.throw x)]) :=
      .step (.throw hta hti hte rfl hl)
    simpa only [List.map_append, List.append_assoc] using hstep.prepend pre
  case throwRef t₁ t₂ =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl, hv⟩ := one hlast
    obtain ⟨r, rfl⟩ := ref_of_type hv
    have hstep : FragmentProgress H s f C [(Val.ref r).instr, .plain .throwRef] := by
      cases r with
      | null => exact .step .throwRefNull
      | exn a => exact .throwing a
      | func a =>
        obtain ⟨_, _, _, hs⟩ := hv
        rcases hs.exn_cases with h | h <;> cases h
      | any v =>
        obtain ⟨h, hh, _, hs⟩ := hv
        rcases hs.exn_cases with rfl | rfl <;> cases v <;>
          simp [AnyVal.heapType, Option.map_eq_some_iff] at hh
      | extern a => simp [HasOpType, Val.HasType] at hv
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case tryTable bt cs body ft hb hs hc =>
    obtain ⟨ft', hft', hp, -⟩ := hf.blockType hb
    exact .step (.tryTable hft' (by simpa only [ops, List.length_map, hp] using hargs.length_eq))
  -- aggregates (3.0 `4.3`)
  case structNew x dt fts hc hx =>
    obtain ⟨fvs, hp⟩ := packFields_some (hasOp_ops_iff.mp hargs)
    exact .step (.structNew (hf.types ▸ hx) hc hp)
  case structNewDefault x dt fts hc hd hx =>
    cases hargs
    obtain ⟨vs, hvs⟩ := defaults_some hd
    exact .step (.structNewDefault (hf.types ▸ hx) hc hvs)
  case structGet sx x i dt fts ft hc hi hsx hx =>
    obtain ⟨v, rfl, hv⟩ := one hargs
    obtain ⟨r, rfl⟩ := ref_of_type hv
    rcases ref_struct_cases hok hc hv with rfl | ⟨a, rfl⟩
    · exact .step .structGetNull
    · obtain ⟨si, fts', hsi, -, hfs, hsub⟩ := struct_inst hok hc hv
      obtain ⟨ft', hft', hfsub⟩ := field_sub hsub hi
      obtain ⟨fv, hfv, hfvt⟩ := forall₂_lookup_right hfs hft'
      obtain ⟨w, hw⟩ := unpackAs_some hfvt hfsub.2.1 hsx
      exact .step (.structGet (hf.types ▸ hx) hc hi hsi hfv hw)
  case structSet x i dt fts ft hc hi hm hx =>
    obtain ⟨v, w, rfl, hv, hw⟩ := two hargs
    obtain ⟨r, rfl⟩ := ref_of_type hv
    rcases ref_struct_cases hok hc hv with rfl | ⟨a, rfl⟩
    · exact .step .structSetNull
    · obtain ⟨si, fts', hsi, -, hfs, hsub⟩ := struct_inst hok hc hv
      obtain ⟨ft', hft', -⟩ := field_sub hsub hi
      obtain ⟨fv, hfv, -⟩ := forall₂_lookup_right hfs hft'
      obtain ⟨fv', hpk⟩ := packVal_some hw
      exact .step (.structSet (hf.types ▸ hx) hc hi hsi
        (List.getElem?_eq_some_iff.mp hfv).1 hpk)
  case arrayNew x dt ft hc hx =>
    obtain ⟨v, w, rfl, hv, hw⟩ := two hargs
    obtain ⟨n, rfl⟩ := hasOp_i32.mp hw
    exact .step .arrayNew
  case arrayNewDefault x dt ft hc hd hx =>
    obtain ⟨n, rfl⟩ := one_i32 hargs
    obtain ⟨v, hv⟩ := default_some hd
    exact .step (.arrayNewDefault (hf.types ▸ hx) hc hv)
  case arrayNewFixed x n dt ft hc hn hx =>
    have hlen : args.length = n := by simpa using hargs.length_eq
    have hall : ∀ v ∈ args, v.HasType s ft.storage.unpacked := by
      intro v hv
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨t, ht, hvt⟩ := forall₂_lookup_left hargs hk
      rw [List.getElem?_replicate] at ht
      split at ht
      · cases ht
        exact hvt
      · cases ht
    obtain ⟨fvs, hm⟩ := mapM_packVal_some hall
    exact .step (.arrayNewFixed (hf.types ▸ hx) hc hlen hm)
  case arrayNewElem x y dt ft rt hc hs hx hy =>
    obtain ⟨v, w, rfl, hv, hw⟩ := two hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp hv
    obtain ⟨n, rfl⟩ := hasOp_i32.mp hw
    obtain ⟨ea, e, hea, he, -⟩ := hf.elems hy
    by_cases hb : i.toNat + n.toNat ≤ e.elem.length
    · exact .step (.arrayNewElem hea he hb)
    · exact .step (.arrayNewElemTrap hea he (Nat.lt_of_not_ge hb))
  case arrayNewData x y dt ft t hc hu hx hy =>
    obtain ⟨v, w, rfl, hv, hw⟩ := two hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp hv
    obtain ⟨n, rfl⟩ := hasOp_i32.mp hw
    obtain ⟨da, di, hda, hdi⟩ := hf.datas hy
    obtain ⟨wd, hwd⟩ := byteWidth_some hu
    by_cases hb : i.toNat + n.toNat * wd ≤ di.data.length
    · obtain ⟨vs, hvs⟩ := mapM_ofBytes_some hu
        (fun k => (di.data.drop (i.toNat + k * wd)).take wd) (List.range n.toNat)
      exact .step (.arrayNewData (hf.types ▸ hx) hc hwd hda hdi hb hvs)
    · exact .step (.arrayNewDataTrap (hf.types ▸ hx) hc hwd hda hdi (Nat.lt_of_not_ge hb))
  case arrayGet sx x dt ft hc hsx hx =>
    obtain ⟨v, w, rfl, hv, hw⟩ := two hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp hw
    obtain ⟨r, rfl⟩ := ref_of_type hv
    rcases ref_array_cases hok hc hv with rfl | ⟨a, rfl⟩
    · exact .step .arrayGetNull
    · obtain ⟨ai, ft', hai, -, hall, hsub⟩ := array_inst hok hc hv
      by_cases hb : i.toNat < ai.elems.length
      · have hfv := List.getElem?_eq_getElem hb
        obtain ⟨u, hu⟩ := unpackAs_some (hall _ (List.mem_of_getElem? hfv)) hsub.2.1 hsx
        exact .step (.arrayGet (hf.types ▸ hx) hc hai hfv hu)
      · exact .step (.arrayGetTrap hai (Nat.le_of_not_gt hb))
  case arraySet x dt ft hc hm hx =>
    obtain ⟨v, w, u, rfl, hv, hw, hu⟩ := three hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp hw
    obtain ⟨r, rfl⟩ := ref_of_type hv
    rcases ref_array_cases hok hc hv with rfl | ⟨a, rfl⟩
    · exact .step .arraySetNull
    · obtain ⟨ai, ft', hai, -, -, -⟩ := array_inst hok hc hv
      by_cases hb : i.toNat < ai.elems.length
      · obtain ⟨fv, hpk⟩ := packVal_some hu
        exact .step (.arraySet (hf.types ▸ hx) hc hai hb hpk)
      · exact .step (.arraySetTrap hai (Nat.le_of_not_gt hb))
  case arrayLen =>
    obtain ⟨v, rfl, hv⟩ := one hargs
    obtain ⟨r, rfl⟩ := ref_of_type hv
    rcases ref_abs_cases hok hv with rfl | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ |
        ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩
    · exact .step .arrayLenNull
    · kind_absurd
    · kind_absurd
    · obtain ⟨h, hh, -⟩ := hv
      cases hai : s.heap.arrays[a]? with
      | none => simp [AnyVal.heapType, hai] at hh
      | some ai => exact .step (.arrayLen hai)
    · kind_absurd
    · kind_absurd
    · cases hk
    · cases hk
  case arrayFill x dt ft hc hm hx =>
    obtain ⟨v₁, v₂, v₃, v₄, rfl, h₁, h₂, h₃, h₄⟩ := four hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp h₂
    obtain ⟨n, rfl⟩ := hasOp_i32.mp h₄
    obtain ⟨r, rfl⟩ := ref_of_type h₁
    rcases ref_array_cases hok hc h₁ with rfl | ⟨a, rfl⟩
    · exact .step .arrayFillNull
    · obtain ⟨ai, ft', hai, -, -, -⟩ := array_inst hok hc h₁
      by_cases hb : i.toNat + n.toNat ≤ ai.elems.length
      · rcases zero_or_pos n with rfl | hp
        · exact .step (.arrayFillZero hai (by simpa using hb))
        · exact .step (.arrayFill hai hp hb)
      · exact .step (.arrayFillTrap hai (Nat.lt_of_not_ge hb))
  case arrayCopy x₁ x₂ dt₁ dt₂ ft₁ ft₂ hc₁ hm hc₂ hs hx₁ hx₂ =>
    obtain ⟨v₁, v₂, v₃, v₄, v₅, rfl, h₁, h₂, h₃, h₄, h₅⟩ := five hargs
    obtain ⟨i₁, rfl⟩ := hasOp_i32.mp h₂
    obtain ⟨i₂, rfl⟩ := hasOp_i32.mp h₄
    obtain ⟨n, rfl⟩ := hasOp_i32.mp h₅
    obtain ⟨r₁, rfl⟩ := ref_of_type h₁
    obtain ⟨r₂, rfl⟩ := ref_of_type h₃
    rcases ref_array_cases hok hc₁ h₁ with rfl | ⟨a₁, rfl⟩
    · exact .step .arrayCopyNull₁
    rcases ref_array_cases hok hc₂ h₃ with rfl | ⟨a₂, rfl⟩
    · exact .step .arrayCopyNull₂
    obtain ⟨ai₁, -, hai₁, -, -, -⟩ := array_inst hok hc₁ h₁
    obtain ⟨ai₂, -, hai₂, -, -, -⟩ := array_inst hok hc₂ h₃
    by_cases hb₁ : i₁.toNat + n.toNat ≤ ai₁.elems.length
    · by_cases hb₂ : i₂.toNat + n.toNat ≤ ai₂.elems.length
      · rcases zero_or_pos n with rfl | hp
        · exact .step (.arrayCopyZero hai₁ hai₂ (by simpa using hb₁) (by simpa using hb₂))
        · by_cases hle : i₁.toNat ≤ i₂.toNat
          · exact .step (.arrayCopyLe hai₁ hai₂ hp hb₁ hb₂ hle (hf.types ▸ hx₂) hc₂)
          · exact .step (.arrayCopyGt hai₁ hai₂ hp hb₁ hb₂ (Nat.lt_of_not_ge hle)
              (hf.types ▸ hx₂) hc₂)
      · exact .step (.arrayCopyTrap₂ hai₂ (Nat.lt_of_not_ge hb₂))
    · exact .step (.arrayCopyTrap₁ hai₁ (Nat.lt_of_not_ge hb₁))
  case arrayInitElem x y dt ft rt hc hm hs hx hy =>
    obtain ⟨v₁, v₂, v₃, v₄, rfl, h₁, h₂, h₃, h₄⟩ := four hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp h₂
    obtain ⟨j, rfl⟩ := hasOp_i32.mp h₃
    obtain ⟨n, rfl⟩ := hasOp_i32.mp h₄
    obtain ⟨r, rfl⟩ := ref_of_type h₁
    rcases ref_array_cases hok hc h₁ with rfl | ⟨a, rfl⟩
    · exact .step .arrayInitElemNull
    · obtain ⟨ai, -, hai, -, -, -⟩ := array_inst hok hc h₁
      by_cases hb₁ : i.toNat + n.toNat ≤ ai.elems.length
      · obtain ⟨ea, e, hea, he, -⟩ := hf.elems hy
        by_cases hb₂ : j.toNat + n.toNat ≤ e.elem.length
        · rcases zero_or_pos n with rfl | hp
          · exact .step (.arrayInitElemZero hai (by simpa using hb₁) hea he (by simpa using hb₂))
          · have hj : j.toNat < e.elem.length := by omega
            exact .step (.arrayInitElem hai hea he hp hb₁ hb₂ (List.getElem?_eq_getElem hj))
        · exact .step (.arrayInitElemTrap₂ hea he (Nat.lt_of_not_ge hb₂))
      · exact .step (.arrayInitElemTrap₁ hai (Nat.lt_of_not_ge hb₁))
  case arrayInitData x y dt ft t hc hm hu hx hy =>
    obtain ⟨v₁, v₂, v₃, v₄, rfl, h₁, h₂, h₃, h₄⟩ := four hargs
    obtain ⟨i, rfl⟩ := hasOp_i32.mp h₂
    obtain ⟨j, rfl⟩ := hasOp_i32.mp h₃
    obtain ⟨n, rfl⟩ := hasOp_i32.mp h₄
    obtain ⟨r, rfl⟩ := ref_of_type h₁
    rcases ref_array_cases hok hc h₁ with rfl | ⟨a, rfl⟩
    · exact .step .arrayInitDataNull
    · obtain ⟨ai, -, hai, -, -, -⟩ := array_inst hok hc h₁
      by_cases hb₁ : i.toNat + n.toNat ≤ ai.elems.length
      · obtain ⟨da, di, hda, hdi⟩ := hf.datas hy
        obtain ⟨wd, hwd⟩ := byteWidth_some hu
        by_cases hb₂ : j.toNat + n.toNat * wd ≤ di.data.length
        · rcases zero_or_pos n with rfl | hp
          · exact .step (.arrayInitDataZero hai (by simpa using hb₁) (hf.types ▸ hx) hc hwd hda
              hdi (by simpa using hb₂))
          · obtain ⟨u, hu'⟩ := ofBytes_some hu ((di.data.drop j.toNat).take wd)
            exact .step (.arrayInitData hai (hf.types ▸ hx) hc hwd hda hdi hp hb₁ hb₂ hu')
        · exact .step (.arrayInitDataTrap₂ (hf.types ▸ hx) hc hwd hda hdi
            (Nat.lt_of_not_ge hb₂))
      · exact .step (.arrayInitDataTrap₁ hai (Nat.lt_of_not_ge hb₁))
  -- scalar, cast + external references
  case refI31 =>
    obtain ⟨i, rfl⟩ := one_i32 hargs
    exact .step .refI31
  case i31Get sx =>
    obtain ⟨v, rfl, hv⟩ := one hargs
    obtain ⟨r, rfl⟩ := ref_of_type hv
    rcases ref_abs_cases hok hv with rfl | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ |
        ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩
    · exact .step .i31GetNull
    · kind_absurd
    · kind_absurd
    · kind_absurd
    · exact .step .i31Get
    · kind_absurd
    · cases hk
    · cases hk
  case refEq =>
    obtain ⟨v, w, rfl, hv, hw⟩ := two hargs
    obtain ⟨r₁, rfl⟩ := ref_of_type hv
    obtain ⟨r₂, rfl⟩ := ref_of_type hw
    exact .step .refEq
  case refTest rt rt' hs hsub =>
    obtain ⟨v, rfl, hv⟩ := one hargs
    obtain ⟨r, rfl⟩ := ref_of_type hv
    by_cases h : Val.HasType s (.ref r) (.ref (rt.close f.inst.types))
    · exact .step (.refTest h)
    · exact .step (.refTestFail h)
  case refCast rt rt' hs hsub =>
    obtain ⟨v, rfl, hv⟩ := one hargs
    obtain ⟨r, rfl⟩ := ref_of_type hv
    by_cases h : Val.HasType s (.ref r) (.ref (rt.close f.inst.types))
    · exact .step (.refCast h)
    · exact .step (.refCastTrap h)
  case brOnCast l ts rt rt₁ rt₂ hl hs₁ hs₂ h₂₁ h₂ =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl, hv⟩ := one hlast
    obtain ⟨r, rfl⟩ := ref_of_type hv
    have hstep : FragmentProgress H s f C [(Val.ref r).instr, .plain (.brOnCast l rt₁ rt₂)] := by
      by_cases h : Val.HasType s (.ref r) (.ref (rt₂.close f.inst.types))
      · exact .step (.brOnCast h)
      · exact .step (.brOnCastFall h)
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case brOnCastFail l ts rt rt₁ rt₂ hl hs₁ hs₂ h₂₁ h₂ =>
    obtain ⟨pre, args, rfl, _, hlast⟩ := typed_split hargs
    obtain ⟨v, rfl, hv⟩ := one hlast
    obtain ⟨r, rfl⟩ := ref_of_type hv
    have hstep : FragmentProgress H s f C
        [(Val.ref r).instr, .plain (.brOnCastFail l rt₁ rt₂)] := by
      by_cases h : Val.HasType s (.ref r) (.ref (rt₂.close f.inst.types))
      · exact .step (.brOnCastFailFall h)
      · exact .step (.brOnCastFail h)
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using hstep.prepend pre
  case externConvertAny n =>
    obtain ⟨v, rfl, hv⟩ := one hargs
    obtain ⟨r, rfl⟩ := ref_of_type hv
    rcases ref_abs_cases hok hv with rfl | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ |
        ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩
    · exact .step .externConvertAnyNull
    · kind_absurd
    all_goals first
      | exact .step .externConvertAny
      | cases hk
  case anyConvertExtern n =>
    obtain ⟨v, rfl, hv⟩ := one hargs
    obtain ⟨r, rfl⟩ := ref_of_type hv
    rcases ref_abs_cases hok hv with rfl | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ |
        ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩ | ⟨a, rfl, hk⟩
    · exact .step .anyConvertExternNull
    · kind_absurd
    · kind_absurd
    · kind_absurd
    · kind_absurd
    · kind_absurd
    · exact .step .anyConvertExtern
    · cases hk

end FVA.Wasm.Valid
