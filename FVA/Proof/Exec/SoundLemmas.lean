import FVA.Impl.Exec.Ref
import FVA.Proof.Valid.Sub
import FVA.Proof.Numerics.Total
import FVA.Proof.Numerics.Adequacy

/-! # Soundness of value recognition and individual reference steps -/

namespace FVA.Wasm.Exec.Ref

open FVA.Wasm FVA.Wasm.Exec FVA.Wasm.Num

theorem toVal_instr (v : Val) : toVal v.instr = some v := by
  cases v with
  | ref r => cases r <;> rfl
  | _ v => simp [Val.instr, toVal, Nat.blt_eq]; exact v.isLt

theorem eq_instr_of_toVal {e : AInstr} {v : Val} (h : toVal e = some v) : e = v.instr := by
  fun_cases toVal e <;> simp_all [toVal, Nat.blt_eq]
  all_goals subst v; simp_all [Val.instr, Nat.mod_eq_of_lt]

theorem implUn_mem {F : FloatFormat} (hF : F.Wide) {z : FVal} (hz : z.WF F)
    (op : FUnOp) : implUn F op z ∈ funop F op z := by
  cases op with
  | abs => exact Set.mem_singleton _
  | neg => exact Set.mem_singleton _
  | sqrt => exact fsqrt_mem hF.1 hz
  | ceil => exact fceil_mem hF hz
  | floor => exact ffloor_mem hF hz
  | trunc => exact ftrunc_mem hF hz
  | nearest => exact fnearest_mem hF hz

theorem implBin_mem {F : FloatFormat} (hF : F.Sane) {a b : FVal}
    (ha : a.WF F) (hb : b.WF F) (op : FBinOp) :
    implBin F op a b ∈ fbinop F op a b := by
  cases op with
  | add => exact fadd_mem hF ha hb
  | sub => exact fsub_mem hF ha hb
  | mul => exact fmul_mem hF ha hb
  | div => exact fdiv_mem hF ha hb
  | min => exact fmin_mem hF ha hb
  | max => exact fmax_mem hF ha hb
  | copysign => exact Set.mem_singleton _

theorem implRel_eq (F : FloatFormat) (op : FRelOp) (a b : FVal) :
    implRel F op a b = frelop F op a b := by
  cases op with
  | eq => exact feq_eq a b
  | ne => exact fne_eq a b
  | lt => exact flt_eq F a b
  | gt => exact fgt_eq F a b
  | le => exact fle_eq F a b
  | ge => exact fge_eq F a b

theorem implTrunc_eq (F : FloatFormat) (N : Nat) (sx : Sx) (z : FVal) :
    implTrunc F N sx z = truncTo F N sx z := by
  cases sx with
  | u => simp only [implTrunc, truncTo, ftruncU_eq]
  | s => simp only [implTrunc, truncTo, ftruncS_eq]

theorem implTruncSat_eq (F : FloatFormat) (N : Nat) (sx : Sx) (z : FVal) :
    implTruncSat F N sx z = truncSatTo F N sx z := by
  cases sx with
  | u => simp only [implTruncSat, truncSatTo, ftruncSatU_eq]
  | s => simp only [implTruncSat, truncSatTo, ftruncSatS_eq]

theorem implConvert_mem {F : FloatFormat} (hF : F.Sane) {M : Nat} (sx : Sx)
    (i : BitVec M) : implConvert F sx i ∈ convertFrom F sx i := by
  cases sx with
  | u => exact fconvertU_mem hF i
  | s => exact fconvertS_mem hF i

/-- The stepper's numeric choice is an allowed result. -/
theorem numStep_mem {i : Instr} {args : List Val} {r : Option Val}
    (h : numStep i args = some r) : r ∈ numResults i args := by
  fun_cases numStep i args <;> simp_all only [numStep, Option.some.injEq, reduceCtorEq]
  all_goals subst r
  all_goals first
    | exact Set.mem_singleton _
    | exact ⟨_, implUn_mem f32fmt_wide (ofBits_wf f32fmt_sane _) _, rfl⟩
    | exact ⟨_, implUn_mem f64fmt_wide (ofBits_wf f64fmt_sane _) _, rfl⟩
    | exact ⟨_, implBin_mem f32fmt_sane (ofBits_wf f32fmt_sane _)
        (ofBits_wf f32fmt_sane _) _, rfl⟩
    | exact ⟨_, implBin_mem f64fmt_sane (ofBits_wf f64fmt_sane _)
        (ofBits_wf f64fmt_sane _) _, rfl⟩
    | exact ⟨_, implConvert_mem f32fmt_sane _ _, rfl⟩
    | exact ⟨_, implConvert_mem f64fmt_sane _ _, rfl⟩
    | exact ⟨_, fdemote_mem (ofBits_wf f64fmt_sane _), rfl⟩
    | exact ⟨_, fpromote_mem (ofBits_wf f32fmt_sane _), rfl⟩
    | simp only [numResults, implRel_eq, implTrunc_eq, implTruncSat_eq,
        Set.mem_singleton_iff]

theorem mem0_eq_some {s : Store} {f : Frame} {a : Nat} {m : MemInst} :
    mem0 s f = some (a, m) ↔ f.inst.mems[0]? = some a ∧ s.mems[a]? = some m := by
  simp only [mem0]
  split <;> simp_all
  grind

theorem tableAt_eq_some {s : Store} {f : Frame} {x a : Nat} {t : TableInst} :
    tableAt s f x = some (a, t) ↔
      f.inst.tables[x]? = some a ∧ s.tables[a]? = some t := by
  simp only [tableAt]
  split <;> simp_all
  grind

theorem callTarget_eq_some {s : Store} {f : Frame} {x y a : Nat} {i : BitVec 32} :
    callTarget s f x y i = some a ↔ CallTarget s f x y i a := by
  fun_cases callTarget s f x y i <;>
    simp_all [CallTarget, tableAt_eq_some, ← Bool.not_eq_true, Valid.Check.defSub_iff]
  all_goals grind

theorem refHasType_iff {s : Store} {r : Ref} {t : RefType} :
    refHasType s r t = true ↔ Val.HasType s (.ref r) (.ref t) := by
  cases r with
  | null => simp [refHasType, Val.HasType]
  | func a =>
    simp only [refHasType, Val.HasType]
    rcases s.funcs[a]? with _ | fi <;> simp [Valid.Check.subType_iff]
  | any v =>
    simp only [refHasType, Val.HasType]
    rcases v.heapType s with _ | ht <;> simp [Valid.Check.subType_iff]
  | extern v =>
    simp only [refHasType, Val.HasType, Bool.and_eq_true]
    exact and_congr_right fun _ => ⟨HeapType.eq_of_beq, fun h => h ▸ HeapType.beq_refl _⟩
  | exn a =>
    simp only [refHasType, Val.HasType, Bool.and_eq_true, Nat.blt_eq]
    exact and_congr_right fun _ => ⟨HeapType.eq_of_beq, fun h => h ▸ HeapType.beq_refl _⟩

theorem refHasType_false {s : Store} {r : Ref} {t : RefType} (h : refHasType s r t = false) :
    ¬ Val.HasType s (.ref r) (.ref t) := fun hv => by rw [refHasType_iff.2 hv] at h; cases h

private theorem ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h

private theorem zero_of_beq {n : BitVec 32} (h : Nat.beq n.toNat 0 = true) : n = 0 :=
  BitVec.eq_of_toNat_eq (by simpa using Nat.eq_of_beq_eq_true h)

private theorem pos_of_beq {n : BitVec 32} (h : Nat.beq n.toNat 0 = false) : 0 < n.toNat :=
  Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false h)

theorem lacks_true {o : Option ArrayInst} {i n : BitVec 32} :
    lacks o i n = true ↔ ∃ ai, o = some ai ∧ ai.elems.length < i.toNat + n.toNat := by
  cases o <;> simp [lacks, Nat.blt_eq]

theorem lacks_some_false {ai : ArrayInst} {i n : BitVec 32} :
    lacks (some ai) i n = false ↔ i.toNat + n.toNat ≤ ai.elems.length := by
  simp [lacks, nblt_false]

theorem arrayFillStep_sound {H : HostSem} {s s' : Store} {f f' : Frame} {x a : Nat}
    {i n : BitVec 32} {v : Val} {stk stk' : List Val} {out : List AInstr}
    (h : arrayFillStep s f x a i v n stk = some (s', f', stk', out)) :
    s' = s ∧ f' = f ∧ stk' = stk ∧ Step H ⟨s, f, [.refAnyAddr (.array a), (Val.i32 i).instr,
      v.instr, (Val.i32 n).instr, .plain (.arrayFill x)]⟩ ⟨s, f, out⟩ := by
  simp only [arrayFillStep, Option.map_eq_some_iff] at h
  obtain ⟨ai, hai, h⟩ := h
  cases hb : Nat.blt ai.elems.length (i.toNat + n.toNat)
  · cases hz : Nat.beq n.toNat 0
    · simp only [hb, hz, Bool.cond_false, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, StepP.arrayFill hai (pos_of_beq hz) (nblt_false.mp hb)⟩
    · simp only [hb, hz, Bool.cond_false, Bool.cond_true, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain rfl := zero_of_beq hz
      exact ⟨rfl, rfl, rfl, StepP.arrayFillZero hai (by simpa using nblt_false.mp hb)⟩
  · simp only [hb, Bool.cond_true, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, StepP.arrayFillTrap hai (by simpa only [Nat.blt_eq] using hb)⟩

theorem arrayCopyStep_sound {H : HostSem} {s s' : Store} {f f' : Frame} {x₁ x₂ a₁ a₂ : Nat}
    {i₁ i₂ n : BitVec 32} {stk stk' : List Val} {out : List AInstr}
    (h : arrayCopyStep s f x₁ x₂ a₁ i₁ a₂ i₂ n stk = some (s', f', stk', out)) :
    s' = s ∧ f' = f ∧ stk' = stk ∧ Step H ⟨s, f, [.refAnyAddr (.array a₁), (Val.i32 i₁).instr,
      .refAnyAddr (.array a₂), (Val.i32 i₂).instr, (Val.i32 n).instr,
      .plain (.arrayCopy x₁ x₂)]⟩ ⟨s, f, out⟩ := by
  simp only [arrayCopyStep] at h
  cases hl₁ : lacks s.heap.arrays[a₁]? i₁ n
  · cases hl₂ : lacks s.heap.arrays[a₂]? i₂ n
    · simp only [hl₁, hl₂, Bool.or_false, Bool.cond_false] at h
      rcases h₁ : s.heap.arrays[a₁]? with _ | ai₁
      · simp [h₁] at h
      rcases h₂ : s.heap.arrays[a₂]? with _ | ai₂
      · simp [h₁, h₂] at h
      rw [h₁] at hl₁
      rw [h₂] at hl₂
      have hb₁ := lacks_some_false.1 hl₁
      have hb₂ := lacks_some_false.1 hl₂
      simp only [h₁, h₂] at h
      cases hz : Nat.beq n.toNat 0
      · simp only [hz, Bool.cond_false] at h
        rcases ht : (f.inst.types[x₂]?).bind (·.comp) with _ | c
        · simp [ht] at h
        cases c with
        | array ft =>
          obtain ⟨dt, hdt, hc⟩ := Option.bind_eq_some_iff.1 ht
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨rfl, rfl, rfl, ?_⟩
          cases hle : Nat.ble i₁.toNat i₂.toNat
          · exact StepP.arrayCopyGt h₁ h₂ (pos_of_beq hz) hb₁ hb₂ (ble_false hle) hdt hc
          · exact StepP.arrayCopyLe h₁ h₂ (pos_of_beq hz) hb₁ hb₂ (Nat.le_of_ble_eq_true hle) hdt hc
        | _ => simp [ht] at h
      · simp only [hz, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain rfl := zero_of_beq hz
        exact ⟨rfl, rfl, rfl, StepP.arrayCopyZero h₁ h₂ (by simpa using hb₁) (by simpa using hb₂)⟩
    · simp only [hl₁, hl₂, Bool.or_true, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨ai₂, h₂, hb⟩ := lacks_true.1 hl₂
      exact ⟨rfl, rfl, rfl, StepP.arrayCopyTrap₂ h₂ hb⟩
  · simp only [hl₁, Bool.true_or, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨ai₁, h₁, hb⟩ := lacks_true.1 hl₁
    exact ⟨rfl, rfl, rfl, StepP.arrayCopyTrap₁ h₁ hb⟩

theorem arrayInitElemStep_sound {H : HostSem} {s s' : Store} {f f' : Frame} {x y a : Nat}
    {i j n : BitVec 32} {stk stk' : List Val} {out : List AInstr}
    (h : arrayInitElemStep s f x y a i j n stk = some (s', f', stk', out)) :
    s' = s ∧ f' = f ∧ stk' = stk ∧ Step H ⟨s, f, [.refAnyAddr (.array a), (Val.i32 i).instr,
      (Val.i32 j).instr, (Val.i32 n).instr, .plain (.arrayInitElem x y)]⟩ ⟨s, f, out⟩ := by
  simp only [arrayInitElemStep] at h
  cases hl : lacks s.heap.arrays[a]? i n
  · rcases he : (f.inst.elems[y]?).bind fun ea => s.elems[ea]? with _ | e
    · simp only [hl, he, Bool.or_false, Bool.cond_false] at h
      rcases h₁ : s.heap.arrays[a]? with _ | ai <;> simp [h₁] at h
    obtain ⟨ea, hea, hee⟩ := Option.bind_eq_some_iff.1 he
    cases hs : Nat.blt e.elem.length (j.toNat + n.toNat)
    · simp only [hl, he, hs, Bool.or_false, Bool.cond_false] at h
      rcases h₁ : s.heap.arrays[a]? with _ | ai
      · simp [h₁] at h
      rw [h₁] at hl
      have hb := lacks_some_false.1 hl
      simp only [h₁] at h
      cases hz : Nat.beq n.toNat 0
      · simp only [hz, Bool.cond_false, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨r, hr, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl, rfl, StepP.arrayInitElem h₁ hea hee (pos_of_beq hz) hb
          (nblt_false.mp hs) hr⟩
      · simp only [hz, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain rfl := zero_of_beq hz
        exact ⟨rfl, rfl, rfl, StepP.arrayInitElemZero h₁ (by simpa using hb) hea hee
          (by simpa using nblt_false.mp hs)⟩
    · simp only [hl, he, hs, Bool.or_true, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, StepP.arrayInitElemTrap₂ hea hee (by simpa only [Nat.blt_eq] using hs)⟩
  · simp only [hl, Bool.true_or, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨ai, h₁, hb⟩ := lacks_true.1 hl
    exact ⟨rfl, rfl, rfl, StepP.arrayInitElemTrap₁ h₁ hb⟩

theorem initDataSrc_some {s : Store} {f : Frame} {x y : Nat} {ft : FieldType} {w : Nat}
    {di : DataInst} (h : initDataSrc s f x y = some (ft, w, di)) :
    ∃ dt da, f.inst.types[x]? = some dt ∧ dt.comp = some (.array ft) ∧
      ft.storage.byteWidth = some w ∧ f.inst.datas[y]? = some da ∧ s.datas[da]? = some di := by
  unfold initDataSrc at h
  rcases hx : f.inst.types[x]? with _ | dt
  · simp [hx] at h
  rcases hc : dt.comp with _ | (_ | _ | ft')
  · simp [hx, hc] at h
  · simp [hx, hc] at h
  · simp [hx, hc] at h
  rcases hw : ft'.storage.byteWidth with _ | w'
  · simp [hx, hc, hw] at h
  rcases hy : f.inst.datas[y]? with _ | da
  · simp [hx, hc, hw, hy] at h
  simp only [hx, hc, hw, hy, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨di', hdi, rfl, rfl, rfl⟩ := h
  exact ⟨dt, da, rfl, hc, hw, rfl, hdi⟩

theorem arrayInitDataStep_sound {H : HostSem} {s s' : Store} {f f' : Frame} {x y a : Nat}
    {i j n : BitVec 32} {stk stk' : List Val} {out : List AInstr}
    (h : arrayInitDataStep s f x y a i j n stk = some (s', f', stk', out)) :
    s' = s ∧ f' = f ∧ stk' = stk ∧ Step H ⟨s, f, [.refAnyAddr (.array a), (Val.i32 i).instr,
      (Val.i32 j).instr, (Val.i32 n).instr, .plain (.arrayInitData x y)]⟩ ⟨s, f, out⟩ := by
  simp only [arrayInitDataStep] at h
  cases hl : lacks s.heap.arrays[a]? i n
  · rcases hsrc : initDataSrc s f x y with _ | ⟨ft, w, di⟩
    · simp only [hl, hsrc, Bool.or_false, Bool.cond_false] at h
      rcases h₁ : s.heap.arrays[a]? with _ | ai <;> simp [h₁] at h
    obtain ⟨dt, da, hdt, hc, hw, hda, hdi⟩ := initDataSrc_some hsrc
    cases hs : Nat.blt di.data.length (j.toNat + n.toNat * w)
    · simp only [hl, hsrc, hs, Bool.or_false, Bool.cond_false] at h
      rcases h₁ : s.heap.arrays[a]? with _ | ai
      · simp [h₁] at h
      rw [h₁] at hl
      have hb := lacks_some_false.1 hl
      simp only [h₁] at h
      cases hz : Nat.beq n.toNat 0
      · simp only [hz, Bool.cond_false, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨v, hv, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl, rfl, StepP.arrayInitData h₁ hdt hc hw hda hdi (pos_of_beq hz) hb
          (nblt_false.mp hs) hv⟩
      · simp only [hz, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain rfl := zero_of_beq hz
        exact ⟨rfl, rfl, rfl, StepP.arrayInitDataZero h₁ (by simpa using hb) hdt hc hw hda hdi
          (by simpa using nblt_false.mp hs)⟩
    · simp only [hl, hsrc, hs, Bool.or_true, Bool.cond_true, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, StepP.arrayInitDataTrap₂ hdt hc hw hda hdi
        (by simpa only [Nat.blt_eq] using hs)⟩
  · simp only [hl, Bool.true_or, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨ai, h₁, hb⟩ := lacks_true.1 hl
    exact ⟨rfl, rfl, rfl, StepP.arrayInitDataTrap₁ h₁ hb⟩

set_option maxHeartbeats 2000000 in
theorem gcStep_sound {H : HostSem} {s s' : Store} {f f' : Frame} {i : Instr}
    {stk stk' : List Val} {out : List AInstr}
    (h : gcStep s f i stk = some (s', f', stk', out)) :
    ∃ args, stk = args.reverse ++ stk' ∧
      Step H ⟨s, f, vals args ++ [.plain i]⟩ ⟨s', f', out⟩ := by
  fun_cases gcStep s f i stk <;>
    simp_all only [gcStep, Option.map_eq_some_iff, Option.bind_eq_some_iff,
      Bool.cond_true, Bool.cond_false, Option.some.injEq, Prod.mk.injEq, reduceCtorEq]
  case case2 x dt hx fts hc hlen =>
    rcases h with ⟨fvs, hfvs, rfl, rfl, rfl, rfl⟩
    exact ⟨(stk.take fts.length).reverse, by rw [List.reverse_reverse, List.take_append_drop],
      StepP.structNew hx hc hfvs⟩
  case case5 x dt hx fts hc =>
    rcases h with ⟨vs, hvs, rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.structNewDefault hx hc hvs⟩
  case case8 sx x i stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref .null], rfl, StepP.structGetNull⟩
  case case9 sx x i a stk dt hx fts hc ft si hsi hft =>
    rcases h with ⟨v, ⟨fv, hfv, hv⟩, rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref (.any (.struct a))], rfl, StepP.structGet hx hc hft hsi hfv hv⟩
  case case13 x i v stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref .null, v], rfl, StepP.structSetNull⟩
  case case14 x i v a stk dt hx fts hc ft si hsi hft hlen =>
    rcases h with ⟨fv, hfv, rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref (.any (.struct a)), v], rfl,
      StepP.structSet hx hc hft hsi (by simpa only [Nat.blt_eq] using hlen) hfv⟩
  case case19 x n v stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[v, .i32 n], rfl, StepP.arrayNew⟩
  case case20 x n stk dt hx ft hc =>
    rcases h with ⟨v, hv, rfl, rfl, rfl, rfl⟩
    exact ⟨[.i32 n], rfl, StepP.arrayNewDefault hx hc hv⟩
  case case24 x n dt hx ft hc hlen =>
    rcases h with ⟨fvs, hfvs, rfl, rfl, rfl, rfl⟩
    have hn : n ≤ stk.length := nblt_false.mp hlen
    exact ⟨(stk.take n).reverse, by rw [List.reverse_reverse, List.take_append_drop],
      StepP.arrayNewFixed hx hc (by simp [List.length_take, hn]) hfvs⟩
  case case27 x y n i stk ea hea =>
    rcases h with ⟨e, he, h⟩
    cases hb : e.elem.length.blt (i.toNat + n.toNat) <;>
      simp only [hb, Bool.cond_true, Bool.cond_false, Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨[.i32 i, .i32 n], rfl, StepP.arrayNewElem hea he (nblt_false.mp hb)⟩
    · exact ⟨[.i32 i, .i32 n], rfl,
        StepP.arrayNewElemTrap hea he (by simpa only [Nat.blt_eq] using hb)⟩
  case case29 x y n i stk dt hx ft hc w da hda hw =>
    rcases h with ⟨di, hdi, h⟩
    cases hb : di.data.length.blt (i.toNat + n.toNat * w) <;>
      simp only [hb, Bool.cond_true, Bool.cond_false, Option.some.injEq, Option.map_eq_some_iff,
        Prod.mk.injEq] at h
    · rcases h with ⟨vs, hvs, rfl, rfl, rfl, rfl⟩
      exact ⟨[.i32 i, .i32 n], rfl, StepP.arrayNewData hx hc hw hda hdi (nblt_false.mp hb) hvs⟩
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[.i32 i, .i32 n], rfl,
        StepP.arrayNewDataTrap hx hc hw hda hdi (by simpa only [Nat.blt_eq] using hb)⟩
  case case33 sx x i stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref .null, .i32 i], rfl, StepP.arrayGetNull⟩
  case case34 sx x i a stk ai hai hb =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref (.any (.array a)), .i32 i], rfl,
      StepP.arrayGetTrap hai (by simpa only [Nat.ble_eq] using hb)⟩
  case case35 sx x i a stk ai hai hb dt hx ft hc =>
    rcases h with ⟨v, ⟨fv, hfv, hv⟩, rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref (.any (.array a)), .i32 i], rfl, StepP.arrayGet hx hc hai hfv hv⟩
  case case39 x v i stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref .null, .i32 i, v], rfl, StepP.arraySetNull⟩
  case case40 x v i a stk ai hai hb =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref (.any (.array a)), .i32 i, v], rfl,
      StepP.arraySetTrap hai (by simpa only [Nat.ble_eq] using hb)⟩
  case case41 x v i a stk ai hai hb dt hx ft hc =>
    rcases h with ⟨fv, hfv, rfl, rfl, rfl, rfl⟩
    have hi : i.toNat < ai.elems.length := by
      rw [← Bool.not_eq_true, Nat.ble_eq] at hb
      omega
    exact ⟨[.ref (.any (.array a)), .i32 i, v], rfl, StepP.arraySet hx hc hai hi hfv⟩
  case case45 stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref .null], rfl, StepP.arrayLenNull⟩
  case case46 a stk =>
    rcases h with ⟨ai, hai, rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref (.any (.array a))], rfl, StepP.arrayLen hai⟩
  case case47 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_, _, _, _], rfl, StepP.arrayFillNull⟩
  case case48 =>
    obtain ⟨rfl, rfl, rfl, hs⟩ := arrayFillStep_sound (H := H) h
    exact ⟨[_, _, _, _], rfl, hs⟩
  case case49 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_, _, _, _, _], rfl, StepP.arrayCopyNull₁⟩
  case case50 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_, _, _, _, _], rfl, StepP.arrayCopyNull₂⟩
  case case51 =>
    obtain ⟨rfl, rfl, rfl, hs⟩ := arrayCopyStep_sound (H := H) h
    exact ⟨[_, _, _, _, _], rfl, hs⟩
  case case52 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_, _, _, _], rfl, StepP.arrayInitElemNull⟩
  case case53 =>
    obtain ⟨rfl, rfl, rfl, hs⟩ := arrayInitElemStep_sound (H := H) h
    exact ⟨[_, _, _, _], rfl, hs⟩
  case case54 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_, _, _, _], rfl, StepP.arrayInitDataNull⟩
  case case55 =>
    obtain ⟨rfl, rfl, rfl, hs⟩ := arrayInitDataStep_sound (H := H) h
    exact ⟨[_, _, _, _], rfl, hs⟩
  case case56 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.refI31⟩
  case case57 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.i31GetNull⟩
  case case58 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.i31Get⟩
  case case59 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[_, _], rfl, ?_⟩
    rw [Bool.cond_decide]
    exact StepP.refEq
  case case60 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[_], rfl, ?_⟩
    rename_i rt r _
    cases hb : refHasType s r (rt.close f.inst.types)
    · exact StepP.refTestFail (refHasType_false hb)
    · exact StepP.refTest (refHasType_iff.1 hb)
  case case61 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[_], rfl, ?_⟩
    rename_i rt r _
    cases hb : refHasType s r (rt.close f.inst.types)
    · exact StepP.refCastTrap (refHasType_false hb)
    · exact StepP.refCast (refHasType_iff.1 hb)
  case case62 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[_], rfl, ?_⟩
    rename_i l rt₁ rt₂ r _
    cases hb : refHasType s r (rt₂.close f.inst.types)
    · exact StepP.brOnCastFall (refHasType_false hb)
    · exact StepP.brOnCast (refHasType_iff.1 hb)
  case case63 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[_], rfl, ?_⟩
    rename_i l rt₁ rt₂ r _
    cases hb : refHasType s r (rt₂.close f.inst.types)
    · exact StepP.brOnCastFail (refHasType_false hb)
    · exact StepP.brOnCastFailFall (refHasType_iff.1 hb)
  case case64 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.externConvertAnyNull⟩
  case case65 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.externConvertAny⟩
  case case66 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.anyConvertExternNull⟩
  case case67 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.anyConvertExtern⟩

set_option maxHeartbeats 2000000 in
theorem instrStep_sound {H : HostSem} {s s' : Store} {f f' : Frame} {i : Instr}
    {stk stk' : List Val} {out : List AInstr}
    (h : instrStep s f i stk = some (s', f', stk', out)) :
    ∃ args, stk = args.reverse ++ stk' ∧
      Step H ⟨s, f, vals args ++ [.plain i]⟩ ⟨s', f', out⟩ := by
  fun_cases instrStep s f i stk <;>
    simp_all only [instrStep, Option.map_eq_some_iff, Option.bind_eq_some_iff,
      Bool.cond_true, Bool.cond_false, Option.some.injEq, Prod.mk.injEq, reduceCtorEq]
  case case1 | case2 | case3 | case4 | case5 | case6 | case7 | case8 =>
    rcases h with ⟨r, hr, rfl, rfl, rfl, rfl⟩
    exact ⟨_, rfl, StepP.num (numStep_mem hr)⟩
  case case9 r stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[.ref r], rfl, ?_⟩
    cases hr : r.isNull <;>
      simpa [hr] using (StepP.refIsNull (H := H) (s := s) (f := f) (r := r))
  case case10 =>
    rcases h with ⟨a, ha, rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.refFunc ha⟩
  case case11 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.drop⟩
  case case12 ts c v₂ v₁ stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[v₁, v₂, .i32 c], rfl, ?_⟩
    by_cases hc : c = 0 <;>
      simpa [hc] using (StepP.select (H := H) (s := s) (f := f) (ts := ts)
        (v₁ := v₁) (v₂ := v₂) (c := c))
  case case13 =>
    rcases h with ⟨v, hv, rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.localGet (Option.join_eq_some_iff.mp hv)⟩
  case case14 x v stk hx =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.localSet (by simpa only [Nat.blt_eq, decide_eq_true_eq] using hx)⟩
  case case16 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.localTee⟩
  case case17 x a ha =>
    rcases h with ⟨g, hg, rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.globalGet ha hg⟩
  case case19 x v stk a ha =>
    rcases h with ⟨g, hg, rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.globalSet ha hg⟩
  case case23 =>
    rcases h with ⟨⟨a, t⟩, ht, rfl, rfl, rfl, rfl⟩
    rcases tableAt_eq_some.mp ht with ⟨ha, ht⟩
    exact ⟨[], rfl, StepP.tableSize ha ht⟩
  case case33 x a ha =>
    rcases h with ⟨e, he, rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.elemDrop ha he⟩
  case case43 =>
    rcases h with ⟨⟨a, mem⟩, hm, rfl, rfl, rfl, rfl⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    exact ⟨[], rfl, StepP.memorySize ha hm⟩
  case case49 x a ha =>
    rcases h with ⟨di, hdi, rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.dataDrop ha hdi⟩
  case case51 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.nop⟩
  case case52 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.unreachable⟩
  case case55 bt thn els c stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[.i32 c], rfl, ?_⟩
    by_cases hc : c = 0
    · subst c; simpa using (StepP.ifFalse (H := H) (s := s) (f := f)
        (bt := bt) (thn := thn) (els := els))
    · have hb : (c == 0) = false := beq_eq_false_iff_ne.mpr hc
      rw [hb]
      exact StepP.ifTrue hc
  case case56 l c stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[.i32 c], rfl, ?_⟩
    by_cases hc : c = 0
    · subst c; simpa using (StepP.brIfFalse (H := H) (s := s) (f := f) (l := l))
    · have hb : (c == 0) = false := beq_eq_false_iff_ne.mpr hc
      rw [hb]
      exact StepP.brIfTrue hc
  case case57 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[_], rfl, StepP.brTable⟩
  case case58 =>
    rcases h with ⟨a, ha, rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.call ha⟩
  case case59 x y i stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[.i32 i], rfl, ?_⟩
    cases ht : callTarget s f x y i with
    | some a => exact StepP.callIndirect (callTarget_eq_some.mp ht)
    | none =>
      apply StepP.callIndirectTrap
      intro a ha
      have := callTarget_eq_some.mpr ha
      simp only [ht, reduceCtorEq] at this
  case case60 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.refNull⟩
  case case21 x i stk =>
    rcases h with ⟨⟨a, t⟩, ht, h⟩
    rcases tableAt_eq_some.mp ht with ⟨ha, ht⟩
    cases hr : t.elem[i.toNat]? <;> simp only [hr, Prod.mk.injEq] at h
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[_], rfl, StepP.tableGetTrap ha ht (by simpa using hr)⟩
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[_], rfl, StepP.tableGet ha ht hr⟩
  case case22 x r i stk =>
    rcases h with ⟨⟨a, t⟩, ht, h⟩
    rcases tableAt_eq_some.mp ht with ⟨ha, ht⟩
    cases hb : Nat.blt i.toNat t.elem.length <;>
      simp only [hb, Bool.cond_true, Bool.cond_false, Prod.mk.injEq] at h
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[_, _], rfl, StepP.tableSetTrap ha ht (nblt_false.mp hb)⟩
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[_, _], rfl, StepP.tableSet ha ht (nblt_true.mp hb)⟩
  case case24 x n r stk =>
    rcases h with ⟨⟨a, t⟩, ht, h⟩
    rcases tableAt_eq_some.mp ht with ⟨ha, ht⟩
    cases hg : t.grow n.toNat r <;> simp only [hg, Prod.mk.injEq] at h
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[_, _], rfl, StepP.tableGrowFail nofun⟩
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[_, _], rfl, StepP.tableGrow ha ht hg⟩
  case case25 x n r i stk =>
    rcases h with ⟨⟨a, t⟩, ht, h⟩
    rcases tableAt_eq_some.mp ht with ⟨ha, ht⟩
    simp only [cond] at h
    split at h
    · rename_i hb
      rcases Prod.mk.inj h with ⟨rfl, h⟩
      rcases h with ⟨⟩
      exact ⟨[_, _, _], rfl, StepP.tableFillTrap ha ht (nblt_true.mp hb)⟩
    · rename_i hb
      have hb := nblt_false.mp hb
      split at h
      · rename_i hz
        have hn : n = 0 := by
          apply BitVec.eq_of_toNat_eq
          simpa using Nat.beq_eq.mp hz
        subst n
        cases h
        exact ⟨[_, _, _], rfl, StepP.tableFillZero ha ht (by simpa using hb)⟩
      · rename_i hn
        cases h
        have hn : 0 < n.toNat := Nat.pos_of_ne_zero (by
          simpa only [← Bool.not_eq_true, Nat.beq_eq] using hn)
        exact ⟨[_, _, _], rfl, StepP.tableFill ha ht hn hb⟩
  case case26 x y n src dst stk tx Tx ty Ty hty htx hb =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rcases tableAt_eq_some.mp htx with ⟨hx, hTx⟩
    rcases tableAt_eq_some.mp hty with ⟨hy, hTy⟩
    refine ⟨[_, _, _], rfl, StepP.tableCopyTrap hx hy ?_⟩
    simp only [Bool.or_eq_true, nblt_true] at hb
    exact hb.elim (fun h => Or.inl ⟨Ty, hTy, h⟩) (fun h => Or.inr ⟨Tx, hTx, h⟩)
  case case27 x y n src dst stk tx Tx ty Ty hty htx hb hz =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rcases tableAt_eq_some.mp htx with ⟨hx, hTx⟩
    rcases tableAt_eq_some.mp hty with ⟨hy, hTy⟩
    have hn : n = 0 := by
      apply BitVec.eq_of_toNat_eq
      simpa using Nat.beq_eq.mp hz
    subst n
    simp only [Bool.or_eq_false_iff, nblt_false] at hb
    exact ⟨[_, _, _], rfl, StepP.tableCopyZero hx hy hTx hTy hb.1 hb.2⟩
  case case28 x y n src dst stk tx Tx ty Ty hty htx hb hn hdir =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rcases tableAt_eq_some.mp htx with ⟨hx, hTx⟩
    rcases tableAt_eq_some.mp hty with ⟨hy, hTy⟩
    simp only [Bool.or_eq_false_iff, nblt_false] at hb
    have hn : 0 < n.toNat := Nat.pos_of_ne_zero (by
      simpa only [← Bool.not_eq_true, Nat.beq_eq] using hn)
    exact ⟨[_, _, _], rfl, StepP.tableCopyUp hx hy hTx hTy hn hb.1 hb.2
      (by simpa only [Nat.ble_eq, decide_eq_true_eq] using hdir)⟩
  case case29 x y n src dst stk tx Tx ty Ty hty htx hb hn hdir =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rcases tableAt_eq_some.mp htx with ⟨hx, hTx⟩
    rcases tableAt_eq_some.mp hty with ⟨hy, hTy⟩
    simp only [Bool.or_eq_false_iff, nblt_false] at hb
    have hn : 0 < n.toNat := Nat.pos_of_ne_zero (by
      simpa only [← Bool.not_eq_true, Nat.beq_eq] using hn)
    exact ⟨[_, _, _], rfl, StepP.tableCopyDown hx hy hTx hTy hn hb.1 hb.2
      (by simpa only [← Bool.not_eq_true, Nat.ble_eq, Nat.not_le] using hdir)⟩
  case case31 x y n src dst stk tx t ea hea htx =>
    rcases h with ⟨e, he, h⟩
    rcases tableAt_eq_some.mp htx with ⟨hx, ht⟩
    simp only [cond] at h
    split at h
    · rename_i hb
      cases h
      refine ⟨[_, _, _], rfl, StepP.tableInitTrap hx hea ?_⟩
      simp only [Bool.or_eq_true, nblt_true] at hb
      exact hb.elim (fun h => Or.inl ⟨e, he, h⟩) (fun h => Or.inr ⟨t, ht, h⟩)
    · rename_i hb
      simp only [Bool.or_eq_false_iff, nblt_false] at hb
      split at h
      · rename_i hz
        have hn : n = 0 := by
          apply BitVec.eq_of_toNat_eq
          simpa using Nat.beq_eq.mp hz
        subst n
        cases h
        exact ⟨[_, _, _], rfl, StepP.tableInitZero hx hea ht he hb.1 hb.2⟩
      · rename_i hn
        have hn : 0 < n.toNat := Nat.pos_of_ne_zero (by
      simpa only [← Bool.not_eq_true, Nat.beq_eq] using hn)
        split at h
        · rename_i r hr
          cases h
          exact ⟨[_, _, _], rfl, StepP.tableInit hx hea ht he hn hb.1 hb.2 hr⟩
        · rename_i hr
          have hbad : e.elem.length ≤ src.toNat := by simpa using hr
          omega
  case case35 t m i stk =>
    rcases h with ⟨⟨a, mem⟩, hm, h⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    simp only [cond] at h
    split at h <;> rename_i hb <;> cases h
    · exact ⟨[_], rfl, StepP.loadTrap ha hm (nblt_true.mp hb)⟩
    · exact ⟨[_], rfl, StepP.load ha hm (nblt_false.mp hb)⟩
  case case36 w p sx m i stk =>
    rcases h with ⟨⟨a, mem⟩, hm, h⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    simp only [cond] at h
    split at h <;> rename_i hb <;> cases h
    · exact ⟨[_], rfl, StepP.loadPackedTrap ha hm (nblt_true.mp hb)⟩
    · exact ⟨[_], rfl, StepP.loadPacked ha hm (nblt_false.mp hb)⟩
  case case37 t m v i stk a mem c hv hm ea hb =>
    dsimp only [ea] at hb
    simp only [hb, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    exact ⟨[_, _], rfl, StepP.storeTrap ha hm hv (nblt_true.mp hb)⟩
  case case38 t m v i stk a mem c hv hm ea hb =>
    dsimp only [ea] at hb
    simp only [hb, Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    exact ⟨[_, _], rfl, StepP.store ha hm hv (nblt_false.mp hb)⟩
  case case40 w p m v i stk a mem c hv hm ea hb =>
    dsimp only [ea] at hb
    simp only [hb, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    exact ⟨[_, _], rfl, StepP.storePackedTrap ha hm hv (nblt_true.mp hb)⟩
  case case41 w p m v i stk a mem c hv hm ea hb =>
    dsimp only [ea] at hb
    simp only [hb, Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    exact ⟨[_, _], rfl, StepP.storePacked ha hm hv (nblt_false.mp hb)⟩
  case case44 n stk =>
    rcases h with ⟨⟨a, mem⟩, hm, h⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    cases hg : mem.grow n.toNat <;> simp only [hg, Prod.mk.injEq] at h
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[_], rfl, StepP.memoryGrowFail nofun⟩
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[_], rfl, StepP.memoryGrow ha hm hg⟩
  case case45 n v d stk =>
    rcases h with ⟨⟨a, mem⟩, hm, h⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    simp only [cond] at h
    split at h
    · rename_i hb
      cases h
      exact ⟨[_, _, _], rfl, StepP.memoryFillTrap ha hm (nblt_true.mp hb)⟩
    · rename_i hb
      have hb := nblt_false.mp hb
      split at h
      · rename_i hz
        have hn : n = 0 := by
          apply BitVec.eq_of_toNat_eq
          simpa using Nat.beq_eq.mp hz
        subst n
        cases h
        exact ⟨[_, _, _], rfl, StepP.memoryFillZero ha hm (by simpa using hb)⟩
      · rename_i hn
        cases h
        have hn : 0 < n.toNat := Nat.pos_of_ne_zero (by
          simpa only [← Bool.not_eq_true, Nat.beq_eq] using hn)
        exact ⟨[_, _, _], rfl, StepP.memoryFill ha hm hn hb⟩
  case case46 n src dst stk =>
    rcases h with ⟨⟨a, mem⟩, hm, h⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    simp only [cond] at h
    split at h
    · rename_i hb
      cases h
      exact ⟨[_, _, _], rfl, StepP.memoryCopyTrap ha hm (by
        simpa only [Bool.or_eq_true, nblt_true] using hb)⟩
    · rename_i hb
      simp only [Bool.or_eq_false_iff, nblt_false] at hb
      split at h
      · rename_i hz
        have hn : n = 0 := by
          apply BitVec.eq_of_toNat_eq
          simpa using Nat.beq_eq.mp hz
        subst n
        cases h
        exact ⟨[_, _, _], rfl, StepP.memoryCopyZero ha hm hb.1 hb.2⟩
      · rename_i hn
        have hn : 0 < n.toNat := Nat.pos_of_ne_zero (by
      simpa only [← Bool.not_eq_true, Nat.beq_eq] using hn)
        split at h <;> rename_i hdir <;> cases h
        · exact ⟨[_, _, _], rfl, StepP.memoryCopyUp ha hm hn hb.1 hb.2
            (by simpa only [Nat.ble_eq, decide_eq_true_eq] using hdir)⟩
        · exact ⟨[_, _, _], rfl, StepP.memoryCopyDown ha hm hn hb.1 hb.2
            (by simpa only [← Bool.not_eq_true, Nat.ble_eq, Nat.not_le] using hdir)⟩
  case case47 x n src dst stk a mem da hda hm =>
    rcases h with ⟨di, hdi, h⟩
    rcases mem0_eq_some.mp hm with ⟨ha, hm⟩
    simp only [cond] at h
    split at h
    · rename_i hb
      cases h
      refine ⟨[_, _, _], rfl, StepP.memoryInitTrap ha hda hm ?_⟩
      simp only [Bool.or_eq_true, nblt_true] at hb
      exact hb.elim (fun h => Or.inl ⟨di, hdi, h⟩) Or.inr
    · rename_i hb
      simp only [Bool.or_eq_false_iff, nblt_false] at hb
      split at h
      · rename_i hz
        have hn : n = 0 := by
          apply BitVec.eq_of_toNat_eq
          simpa using Nat.beq_eq.mp hz
        subst n
        cases h
        exact ⟨[_, _, _], rfl, StepP.memoryInitZero ha hda hm hdi hb.1 hb.2⟩
      · rename_i hn
        have hn : 0 < n.toNat := Nat.pos_of_ne_zero (by
      simpa only [← Bool.not_eq_true, Nat.beq_eq] using hn)
        split at h
        · rename_i b hbyte
          cases h
          exact ⟨[_, _, _], rfl, StepP.memoryInit ha hda hm hdi hn hb.1 hb.2 hbyte⟩
        · rename_i hbyte
          have hbad : di.data.length ≤ src.toNat := by simpa using hbyte
          omega
  case case53 bt body =>
    rcases h with ⟨ft, hft, h⟩
    simp only [cond] at h
    split at h
    · contradiction
    · rename_i hb
      cases h
      refine ⟨(stk.take ft.params.length).reverse, ?_, StepP.block hft ?_⟩
      · simp
      · simp [Nat.min_eq_left (nblt_false.mp hb)]
  case case54 bt body =>
    rcases h with ⟨ft, hft, h⟩
    simp only [cond] at h
    split at h
    · contradiction
    · rename_i hb
      cases h
      refine ⟨(stk.take ft.params.length).reverse, ?_, StepP.loop hft ?_⟩
      · simp
      · simp [Nat.min_eq_left (nblt_false.mp hb)]
  case case61 bt cs body =>
    rcases h with ⟨ft, hft, h⟩
    simp only [cond] at h
    split at h
    · contradiction
    · rename_i hb
      cases h
      refine ⟨(stk.take ft.params.length).reverse, ?_, StepP.tryTable hft ?_⟩
      · simp
      · simp [Nat.min_eq_left (nblt_false.mp hb)]
  case case62 x ta hta ti hti =>
    rcases h with ⟨ft, hft, h⟩
    simp only [cond] at h
    split at h
    · contradiction
    · rename_i hb
      cases h
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hb
      refine ⟨(stk.take ft.params.length).reverse, ?_, StepP.throw hta hti hft hb.1 ?_⟩
      · simp
      · simp [Nat.min_eq_left (nblt_false.mp hb.2)]
  case case65 =>
    rcases h with ⟨a, ha, rfl, rfl, rfl, rfl⟩
    exact ⟨[], rfl, StepP.returnCall ha⟩
  case case66 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref (.func _)], rfl, StepP.returnCallRef⟩
  case case67 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref .null], rfl, StepP.returnCallRefNull⟩
  case case68 x y i stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[.i32 i], rfl, ?_⟩
    cases ht : callTarget s f x y i with
    | some a => exact StepP.returnCallIndirect (callTarget_eq_some.mp ht)
    | none =>
      apply StepP.returnCallIndirectTrap
      intro a ha
      have := callTarget_eq_some.mpr ha
      simp only [ht, reduceCtorEq] at this
  case case69 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref (.func _)], rfl, StepP.callRef⟩
  case case70 =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[.ref .null], rfl, StepP.callRefNull⟩
  case case71 r stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[.ref r], rfl, ?_⟩
    cases r with
    | null => exact StepP.refAsNonNullNull
    | _ => exact StepP.refAsNonNull nofun
  case case72 l r stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[.ref r], rfl, ?_⟩
    cases r with
    | null => exact StepP.brOnNull
    | _ => exact StepP.brOnNullValue nofun
  case case73 l r stk =>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨[.ref r], rfl, ?_⟩
    cases r with
    | null => exact StepP.brOnNonNullNull
    | _ => exact StepP.brOnNonNull nofun
  all_goals exact gcStep_sound h

end FVA.Wasm.Exec.Ref
