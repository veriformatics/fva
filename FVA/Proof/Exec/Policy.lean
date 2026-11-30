import FVA.Proof.Exec.HostFocus

/-!
# Growth policy (U27 T1)

`StepP H fits` against the spec's `Step H` (`fits = false`): monotone in the host relation, the
`true` policy included in `false`, and total wherever `false` steps (a growth failure that the
embedder refuses has its success in its place).
-/

namespace FVA.Wasm.Exec

open FVA.Wasm

/-- A step under host relation `H` and policy `fits` is one under any larger host relation and
any policy that grants growth no more often. -/
theorem StepP.map {H H' : HostSem} {fits fits' : Bool}
    (hH : ∀ id s vs o, H id s vs o → H' id s vs o) (hf : fits' = true → fits = true)
    {c d : Config} (h : StepP H fits c d) : StepP H' fits' c d := by
  induction h
  case num => exact .num ‹_›
  case refNull => exact .refNull
  case refIsNull => exact .refIsNull
  case refFunc => exact .refFunc ‹_›
  case drop => exact .drop
  case select => exact .select
  case localGet => exact .localGet ‹_›
  case localSet => exact .localSet ‹_›
  case localTee => exact .localTee
  case globalGet => exact .globalGet ‹_› ‹_›
  case globalSet => exact .globalSet ‹_› ‹_›
  case tableGet => exact .tableGet ‹_› ‹_› ‹_›
  case tableGetTrap => exact .tableGetTrap ‹_› ‹_› ‹_›
  case tableSet => exact .tableSet ‹_› ‹_› ‹_›
  case tableSetTrap => exact .tableSetTrap ‹_› ‹_› ‹_›
  case tableSize => exact .tableSize ‹_› ‹_›
  case tableGrow => exact .tableGrow ‹_› ‹_› ‹_›
  case tableGrowFail =>
    rename_i hp
    exact .tableGrowFail fun e => hp (hf e)
  case structNew => exact .structNew ‹_› ‹_› ‹_›
  case structNewDefault => exact .structNewDefault ‹_› ‹_› ‹_›
  case structGetNull => exact .structGetNull
  case structGet => exact .structGet ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case structSetNull => exact .structSetNull
  case structSet => exact .structSet ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case arrayNew => exact .arrayNew
  case arrayNewDefault => exact .arrayNewDefault ‹_› ‹_› ‹_›
  case arrayNewFixed => exact .arrayNewFixed ‹_› ‹_› ‹_› ‹_›
  case arrayNewElemTrap => exact .arrayNewElemTrap ‹_› ‹_› ‹_›
  case arrayNewElem => exact .arrayNewElem ‹_› ‹_› ‹_›
  case arrayNewDataTrap => exact .arrayNewDataTrap ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case arrayNewData => exact .arrayNewData ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case arrayGetNull => exact .arrayGetNull
  case arrayGetTrap => exact .arrayGetTrap ‹_› ‹_›
  case arrayGet => exact .arrayGet ‹_› ‹_› ‹_› ‹_› ‹_›
  case arraySetNull => exact .arraySetNull
  case arraySetTrap => exact .arraySetTrap ‹_› ‹_›
  case arraySet => exact .arraySet ‹_› ‹_› ‹_› ‹_› ‹_›
  case arrayLenNull => exact .arrayLenNull
  case arrayLen => exact .arrayLen ‹_›
  case arrayFillNull => exact .arrayFillNull
  case arrayFillTrap => exact .arrayFillTrap ‹_› ‹_›
  case arrayFillZero => exact .arrayFillZero ‹_› ‹_›
  case arrayFill => exact .arrayFill ‹_› ‹_› ‹_›
  case arrayCopyNull₁ => exact .arrayCopyNull₁
  case arrayCopyNull₂ => exact .arrayCopyNull₂
  case arrayCopyTrap₁ => exact .arrayCopyTrap₁ ‹_› ‹_›
  case arrayCopyTrap₂ => exact .arrayCopyTrap₂ ‹_› ‹_›
  case arrayCopyZero => exact .arrayCopyZero ‹_› ‹_› ‹_› ‹_›
  case arrayCopyLe => exact .arrayCopyLe ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case arrayCopyGt => exact .arrayCopyGt ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case arrayInitElemNull => exact .arrayInitElemNull
  case arrayInitElemTrap₁ => exact .arrayInitElemTrap₁ ‹_› ‹_›
  case arrayInitElemTrap₂ => exact .arrayInitElemTrap₂ ‹_› ‹_› ‹_›
  case arrayInitElemZero => exact .arrayInitElemZero ‹_› ‹_› ‹_› ‹_› ‹_›
  case arrayInitElem => exact .arrayInitElem ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case arrayInitDataNull => exact .arrayInitDataNull
  case arrayInitDataTrap₁ => exact .arrayInitDataTrap₁ ‹_› ‹_›
  case arrayInitDataTrap₂ => exact .arrayInitDataTrap₂ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case arrayInitDataZero => exact .arrayInitDataZero ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case arrayInitData => exact .arrayInitData ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case refI31 => exact .refI31
  case i31GetNull => exact .i31GetNull
  case i31Get => exact .i31Get
  case refEq => exact .refEq
  case refTest => exact .refTest ‹_›
  case refTestFail => exact .refTestFail ‹_›
  case refCast => exact .refCast ‹_›
  case refCastTrap => exact .refCastTrap ‹_›
  case brOnCast => exact .brOnCast ‹_›
  case brOnCastFall => exact .brOnCastFall ‹_›
  case brOnCastFail => exact .brOnCastFail ‹_›
  case brOnCastFailFall => exact .brOnCastFailFall ‹_›
  case externConvertAnyNull => exact .externConvertAnyNull
  case externConvertAny => exact .externConvertAny
  case anyConvertExternNull => exact .anyConvertExternNull
  case anyConvertExtern => exact .anyConvertExtern
  case tableFillTrap => exact .tableFillTrap ‹_› ‹_› ‹_›
  case tableFillZero => exact .tableFillZero ‹_› ‹_› ‹_›
  case tableFill => exact .tableFill ‹_› ‹_› ‹_› ‹_›
  case tableCopyTrap => exact .tableCopyTrap ‹_› ‹_› ‹_›
  case tableCopyZero => exact .tableCopyZero ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case tableCopyUp => exact .tableCopyUp ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case tableCopyDown => exact .tableCopyDown ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case tableInitTrap => exact .tableInitTrap ‹_› ‹_› ‹_›
  case tableInitZero => exact .tableInitZero ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case tableInit => exact .tableInit ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case elemDrop => exact .elemDrop ‹_› ‹_›
  case load => exact .load ‹_› ‹_› ‹_›
  case loadTrap => exact .loadTrap ‹_› ‹_› ‹_›
  case loadPacked => exact .loadPacked ‹_› ‹_› ‹_›
  case loadPackedTrap => exact .loadPackedTrap ‹_› ‹_› ‹_›
  case store => exact .store ‹_› ‹_› ‹_› ‹_›
  case storeTrap => exact .storeTrap ‹_› ‹_› ‹_› ‹_›
  case storePacked => exact .storePacked ‹_› ‹_› ‹_› ‹_›
  case storePackedTrap => exact .storePackedTrap ‹_› ‹_› ‹_› ‹_›
  case memorySize => exact .memorySize ‹_› ‹_›
  case memoryGrow => exact .memoryGrow ‹_› ‹_› ‹_›
  case memoryGrowFail =>
    rename_i hp
    exact .memoryGrowFail fun e => hp (hf e)
  case memoryFillTrap => exact .memoryFillTrap ‹_› ‹_› ‹_›
  case memoryFillZero => exact .memoryFillZero ‹_› ‹_› ‹_›
  case memoryFill => exact .memoryFill ‹_› ‹_› ‹_› ‹_›
  case memoryCopyTrap => exact .memoryCopyTrap ‹_› ‹_› ‹_›
  case memoryCopyZero => exact .memoryCopyZero ‹_› ‹_› ‹_› ‹_›
  case memoryCopyUp => exact .memoryCopyUp ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case memoryCopyDown => exact .memoryCopyDown ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case memoryInitTrap => exact .memoryInitTrap ‹_› ‹_› ‹_› ‹_›
  case memoryInitZero => exact .memoryInitZero ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case memoryInit => exact .memoryInit ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  case dataDrop => exact .dataDrop ‹_› ‹_›
  case nop => exact .nop
  case unreachable => exact .unreachable
  case block => exact .block ‹_› ‹_›
  case loop => exact .loop ‹_› ‹_›
  case ifTrue => exact .ifTrue ‹_›
  case ifFalse => exact .ifFalse
  case labelExit => exact .labelExit
  case br => exact .br _ ‹_›
  case brIfTrue => exact .brIfTrue ‹_›
  case brIfFalse => exact .brIfFalse
  case brTable => exact .brTable
  case return_ => exact .return_ _ ‹_›
  case call => exact .call ‹_›
  case callIndirect => exact .callIndirect ‹_›
  case callIndirectTrap => exact .callIndirectTrap ‹_›
  case invoke => exact .invoke ‹_› ‹_› ‹_›
  case frameExit => exact .frameExit ‹_›
  case invokeHost =>
    rename_i h₀ h₁ h₂ h₃
    exact .invokeHost h₀ h₁ h₂ (hH _ _ _ _ h₃)
  case invokeHostTrap =>
    rename_i h₀ h₁ h₂ h₃
    exact .invokeHostTrap h₀ h₁ h₂ (hH _ _ _ _ h₃)
  case invokeHostDiverge =>
    rename_i h₀ h₁ h₂ h₃
    exact .invokeHostDiverge h₀ h₁ h₂ (hH _ _ _ _ h₃)
  case seq ih => exact .seq ih
  case label ih => exact .label ih
  case frame ih => exact .frame ih
  case trap => exact .trap _ ‹_›
  case trapFrame => exact .trapFrame
  case handler ih => exact .handler ih
  case tryTable => exact .tryTable ‹_› ‹_›
  case handlerExit => exact .handlerExit
  case throw => exact .throw ‹_› ‹_› ‹_› ‹_› ‹_›
  case throwRefNull => exact .throwRefNull
  case throwRefInstrs => exact .throwRefInstrs ‹_›
  case throwRefLabel => exact .throwRefLabel
  case throwRefFrame => exact .throwRefFrame
  case throwRefHandlerEmpty => exact .throwRefHandlerEmpty
  case throwRefCatch => exact .throwRefCatch ‹_› ‹_›
  case throwRefCatchRef => exact .throwRefCatchRef ‹_› ‹_›
  case throwRefCatchAll => exact .throwRefCatchAll
  case throwRefCatchAllRef => exact .throwRefCatchAllRef
  case throwRefHandlerNext => exact .throwRefHandlerNext ‹_›
  case returnCall => exact .returnCall ‹_›
  case returnCallRef => exact .returnCallRef
  case returnCallRefNull => exact .returnCallRefNull
  case returnCallIndirect => exact .returnCallIndirect ‹_›
  case returnCallIndirectTrap => exact .returnCallIndirectTrap ‹_›
  case callRef => exact .callRef
  case callRefNull => exact .callRefNull
  case refAsNonNull => exact .refAsNonNull ‹_›
  case refAsNonNullNull => exact .refAsNonNullNull
  case brOnNull => exact .brOnNull
  case brOnNullValue => exact .brOnNullValue ‹_›
  case brOnNonNull => exact .brOnNonNull ‹_›
  case brOnNonNullNull => exact .brOnNonNullNull
  case returnInvoke => exact .returnInvoke _ ‹_› ‹_› ‹_›

theorem StepP.mono {H H' : HostSem} {fits : Bool}
    (hH : ∀ id s vs o, H id s vs o → H' id s vs o) {c d : Config} (h : StepP H fits c d) :
    StepP H' fits c d :=
  h.map hH id

theorem StepP.fits_le {H : HostSem} {c d : Config} (h : StepP H true c d) : Step H c d :=
  h.map (fun _ _ _ _ => id) (fun _ => rfl)

/-- Every policy's step is a step of the spec. -/
theorem StepP.toStep {H : HostSem} {fits : Bool} {c d : Config} (h : StepP H fits c d) :
    Step H c d :=
  h.map (fits' := false) (fun _ _ _ _ => id) nofun

theorem StepP.fits_total {H : HostSem} {c d : Config} (h : Step H c d) :
    ∃ d', StepP H true c d' := by
  induction h
  case num => exact ⟨_, .num ‹_›⟩
  case refNull => exact ⟨_, .refNull⟩
  case refIsNull => exact ⟨_, .refIsNull⟩
  case refFunc => exact ⟨_, .refFunc ‹_›⟩
  case drop => exact ⟨_, .drop⟩
  case select => exact ⟨_, .select⟩
  case localGet => exact ⟨_, .localGet ‹_›⟩
  case localSet => exact ⟨_, .localSet ‹_›⟩
  case localTee => exact ⟨_, .localTee⟩
  case globalGet => exact ⟨_, .globalGet ‹_› ‹_›⟩
  case globalSet => exact ⟨_, .globalSet ‹_› ‹_›⟩
  case tableGet => exact ⟨_, .tableGet ‹_› ‹_› ‹_›⟩
  case tableGetTrap => exact ⟨_, .tableGetTrap ‹_› ‹_› ‹_›⟩
  case tableSet => exact ⟨_, .tableSet ‹_› ‹_› ‹_›⟩
  case tableSetTrap => exact ⟨_, .tableSetTrap ‹_› ‹_› ‹_›⟩
  case tableSize => exact ⟨_, .tableSize ‹_› ‹_›⟩
  case tableGrow => exact ⟨_, .tableGrow ‹_› ‹_› ‹_›⟩
  case structNew => exact ⟨_, .structNew ‹_› ‹_› ‹_›⟩
  case structNewDefault => exact ⟨_, .structNewDefault ‹_› ‹_› ‹_›⟩
  case structGetNull => exact ⟨_, .structGetNull⟩
  case structGet => exact ⟨_, .structGet ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case structSetNull => exact ⟨_, .structSetNull⟩
  case structSet => exact ⟨_, .structSet ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arrayNew => exact ⟨_, .arrayNew⟩
  case arrayNewDefault => exact ⟨_, .arrayNewDefault ‹_› ‹_› ‹_›⟩
  case arrayNewFixed => exact ⟨_, .arrayNewFixed ‹_› ‹_› ‹_› ‹_›⟩
  case arrayNewElemTrap => exact ⟨_, .arrayNewElemTrap ‹_› ‹_› ‹_›⟩
  case arrayNewElem => exact ⟨_, .arrayNewElem ‹_› ‹_› ‹_›⟩
  case arrayNewDataTrap => exact ⟨_, .arrayNewDataTrap ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arrayNewData => exact ⟨_, .arrayNewData ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arrayGetNull => exact ⟨_, .arrayGetNull⟩
  case arrayGetTrap => exact ⟨_, .arrayGetTrap ‹_› ‹_›⟩
  case arrayGet => exact ⟨_, .arrayGet ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arraySetNull => exact ⟨_, .arraySetNull⟩
  case arraySetTrap => exact ⟨_, .arraySetTrap ‹_› ‹_›⟩
  case arraySet => exact ⟨_, .arraySet ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arrayLenNull => exact ⟨_, .arrayLenNull⟩
  case arrayLen => exact ⟨_, .arrayLen ‹_›⟩
  case arrayFillNull => exact ⟨_, .arrayFillNull⟩
  case arrayFillTrap => exact ⟨_, .arrayFillTrap ‹_› ‹_›⟩
  case arrayFillZero => exact ⟨_, .arrayFillZero ‹_› ‹_›⟩
  case arrayFill => exact ⟨_, .arrayFill ‹_› ‹_› ‹_›⟩
  case arrayCopyNull₁ => exact ⟨_, .arrayCopyNull₁⟩
  case arrayCopyNull₂ => exact ⟨_, .arrayCopyNull₂⟩
  case arrayCopyTrap₁ => exact ⟨_, .arrayCopyTrap₁ ‹_› ‹_›⟩
  case arrayCopyTrap₂ => exact ⟨_, .arrayCopyTrap₂ ‹_› ‹_›⟩
  case arrayCopyZero => exact ⟨_, .arrayCopyZero ‹_› ‹_› ‹_› ‹_›⟩
  case arrayCopyLe => exact ⟨_, .arrayCopyLe ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arrayCopyGt => exact ⟨_, .arrayCopyGt ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arrayInitElemNull => exact ⟨_, .arrayInitElemNull⟩
  case arrayInitElemTrap₁ => exact ⟨_, .arrayInitElemTrap₁ ‹_› ‹_›⟩
  case arrayInitElemTrap₂ => exact ⟨_, .arrayInitElemTrap₂ ‹_› ‹_› ‹_›⟩
  case arrayInitElemZero => exact ⟨_, .arrayInitElemZero ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arrayInitElem => exact ⟨_, .arrayInitElem ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arrayInitDataNull => exact ⟨_, .arrayInitDataNull⟩
  case arrayInitDataTrap₁ => exact ⟨_, .arrayInitDataTrap₁ ‹_› ‹_›⟩
  case arrayInitDataTrap₂ => exact ⟨_, .arrayInitDataTrap₂ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arrayInitDataZero => exact ⟨_, .arrayInitDataZero ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case arrayInitData => exact ⟨_, .arrayInitData ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case refI31 => exact ⟨_, .refI31⟩
  case i31GetNull => exact ⟨_, .i31GetNull⟩
  case i31Get => exact ⟨_, .i31Get⟩
  case refEq => exact ⟨_, .refEq⟩
  case refTest => exact ⟨_, .refTest ‹_›⟩
  case refTestFail => exact ⟨_, .refTestFail ‹_›⟩
  case refCast => exact ⟨_, .refCast ‹_›⟩
  case refCastTrap => exact ⟨_, .refCastTrap ‹_›⟩
  case brOnCast => exact ⟨_, .brOnCast ‹_›⟩
  case brOnCastFall => exact ⟨_, .brOnCastFall ‹_›⟩
  case brOnCastFail => exact ⟨_, .brOnCastFail ‹_›⟩
  case brOnCastFailFall => exact ⟨_, .brOnCastFailFall ‹_›⟩
  case externConvertAnyNull => exact ⟨_, .externConvertAnyNull⟩
  case externConvertAny => exact ⟨_, .externConvertAny⟩
  case anyConvertExternNull => exact ⟨_, .anyConvertExternNull⟩
  case anyConvertExtern => exact ⟨_, .anyConvertExtern⟩
  case tableGrowFail s f x r n _ =>
    by_cases hno : ∀ ta t, f.inst.tables[x]? = some ta → s.tables[ta]? = some t →
        t.grow n.toNat r = none
    · exact ⟨_, .tableGrowFail fun _ => hno⟩
    · push Not at hno
      obtain ⟨ta, t, ha, ht, hg⟩ := hno
      cases hg' : t.grow n.toNat r with
      | none => exact absurd hg' hg
      | some t' => exact ⟨_, .tableGrow ha ht hg'⟩
  case tableFillTrap => exact ⟨_, .tableFillTrap ‹_› ‹_› ‹_›⟩
  case tableFillZero => exact ⟨_, .tableFillZero ‹_› ‹_› ‹_›⟩
  case tableFill => exact ⟨_, .tableFill ‹_› ‹_› ‹_› ‹_›⟩
  case tableCopyTrap => exact ⟨_, .tableCopyTrap ‹_› ‹_› ‹_›⟩
  case tableCopyZero => exact ⟨_, .tableCopyZero ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case tableCopyUp => exact ⟨_, .tableCopyUp ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case tableCopyDown => exact ⟨_, .tableCopyDown ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case tableInitTrap => exact ⟨_, .tableInitTrap ‹_› ‹_› ‹_›⟩
  case tableInitZero => exact ⟨_, .tableInitZero ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case tableInit => exact ⟨_, .tableInit ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case elemDrop => exact ⟨_, .elemDrop ‹_› ‹_›⟩
  case load => exact ⟨_, .load ‹_› ‹_› ‹_›⟩
  case loadTrap => exact ⟨_, .loadTrap ‹_› ‹_› ‹_›⟩
  case loadPacked => exact ⟨_, .loadPacked ‹_› ‹_› ‹_›⟩
  case loadPackedTrap => exact ⟨_, .loadPackedTrap ‹_› ‹_› ‹_›⟩
  case store => exact ⟨_, .store ‹_› ‹_› ‹_› ‹_›⟩
  case storeTrap => exact ⟨_, .storeTrap ‹_› ‹_› ‹_› ‹_›⟩
  case storePacked => exact ⟨_, .storePacked ‹_› ‹_› ‹_› ‹_›⟩
  case storePackedTrap => exact ⟨_, .storePackedTrap ‹_› ‹_› ‹_› ‹_›⟩
  case memorySize => exact ⟨_, .memorySize ‹_› ‹_›⟩
  case memoryGrow => exact ⟨_, .memoryGrow ‹_› ‹_› ‹_›⟩
  case memoryGrowFail s f n _ =>
    by_cases hno : ∀ a mem, f.inst.mems[0]? = some a → s.mems[a]? = some mem →
        mem.grow n.toNat = none
    · exact ⟨_, .memoryGrowFail fun _ => hno⟩
    · push Not at hno
      obtain ⟨a, mem, ha, hm, hg⟩ := hno
      cases hg' : mem.grow n.toNat with
      | none => exact absurd hg' hg
      | some mem' => exact ⟨_, .memoryGrow ha hm hg'⟩
  case memoryFillTrap => exact ⟨_, .memoryFillTrap ‹_› ‹_› ‹_›⟩
  case memoryFillZero => exact ⟨_, .memoryFillZero ‹_› ‹_› ‹_›⟩
  case memoryFill => exact ⟨_, .memoryFill ‹_› ‹_› ‹_› ‹_›⟩
  case memoryCopyTrap => exact ⟨_, .memoryCopyTrap ‹_› ‹_› ‹_›⟩
  case memoryCopyZero => exact ⟨_, .memoryCopyZero ‹_› ‹_› ‹_› ‹_›⟩
  case memoryCopyUp => exact ⟨_, .memoryCopyUp ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case memoryCopyDown => exact ⟨_, .memoryCopyDown ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case memoryInitTrap => exact ⟨_, .memoryInitTrap ‹_› ‹_› ‹_› ‹_›⟩
  case memoryInitZero => exact ⟨_, .memoryInitZero ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case memoryInit => exact ⟨_, .memoryInit ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case dataDrop => exact ⟨_, .dataDrop ‹_› ‹_›⟩
  case nop => exact ⟨_, .nop⟩
  case unreachable => exact ⟨_, .unreachable⟩
  case block => exact ⟨_, .block ‹_› ‹_›⟩
  case loop => exact ⟨_, .loop ‹_› ‹_›⟩
  case ifTrue => exact ⟨_, .ifTrue ‹_›⟩
  case ifFalse => exact ⟨_, .ifFalse⟩
  case labelExit => exact ⟨_, .labelExit⟩
  case br => exact ⟨_, .br _ ‹_›⟩
  case brIfTrue => exact ⟨_, .brIfTrue ‹_›⟩
  case brIfFalse => exact ⟨_, .brIfFalse⟩
  case brTable => exact ⟨_, .brTable⟩
  case return_ => exact ⟨_, .return_ _ ‹_›⟩
  case call => exact ⟨_, .call ‹_›⟩
  case callIndirect => exact ⟨_, .callIndirect ‹_›⟩
  case callIndirectTrap => exact ⟨_, .callIndirectTrap ‹_›⟩
  case invoke => exact ⟨_, .invoke ‹_› ‹_› ‹_›⟩
  case frameExit => exact ⟨_, .frameExit ‹_›⟩
  case invokeHost =>
    rename_i h₀ h₁ h₂ h₃
    exact ⟨_, .invokeHost h₀ h₁ h₂ h₃⟩
  case invokeHostTrap =>
    rename_i h₀ h₁ h₂ h₃
    exact ⟨_, .invokeHostTrap h₀ h₁ h₂ h₃⟩
  case invokeHostDiverge =>
    rename_i h₀ h₁ h₂ h₃
    exact ⟨_, .invokeHostDiverge h₀ h₁ h₂ h₃⟩
  case seq ih =>
    obtain ⟨⟨s', f', es'⟩, h'⟩ := ih
    exact ⟨_, .seq h'⟩
  case label ih =>
    obtain ⟨⟨s', f', es'⟩, h'⟩ := ih
    exact ⟨_, .label h'⟩
  case frame ih =>
    obtain ⟨⟨s', f', es'⟩, h'⟩ := ih
    exact ⟨_, .frame h'⟩
  case trap => exact ⟨_, .trap _ ‹_›⟩
  case trapFrame => exact ⟨_, .trapFrame⟩
  case handler ih =>
    obtain ⟨⟨s', f', es'⟩, h'⟩ := ih
    exact ⟨_, .handler h'⟩
  case tryTable => exact ⟨_, .tryTable ‹_› ‹_›⟩
  case handlerExit => exact ⟨_, .handlerExit⟩
  case throw => exact ⟨_, .throw ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  case throwRefNull => exact ⟨_, .throwRefNull⟩
  case throwRefInstrs => exact ⟨_, .throwRefInstrs ‹_›⟩
  case throwRefLabel => exact ⟨_, .throwRefLabel⟩
  case throwRefFrame => exact ⟨_, .throwRefFrame⟩
  case throwRefHandlerEmpty => exact ⟨_, .throwRefHandlerEmpty⟩
  case throwRefCatch => exact ⟨_, .throwRefCatch ‹_› ‹_›⟩
  case throwRefCatchRef => exact ⟨_, .throwRefCatchRef ‹_› ‹_›⟩
  case throwRefCatchAll => exact ⟨_, .throwRefCatchAll⟩
  case throwRefCatchAllRef => exact ⟨_, .throwRefCatchAllRef⟩
  case throwRefHandlerNext => exact ⟨_, .throwRefHandlerNext ‹_›⟩
  case returnCall => exact ⟨_, .returnCall ‹_›⟩
  case returnCallRef => exact ⟨_, .returnCallRef⟩
  case returnCallRefNull => exact ⟨_, .returnCallRefNull⟩
  case returnCallIndirect => exact ⟨_, .returnCallIndirect ‹_›⟩
  case returnCallIndirectTrap => exact ⟨_, .returnCallIndirectTrap ‹_›⟩
  case callRef => exact ⟨_, .callRef⟩
  case callRefNull => exact ⟨_, .callRefNull⟩
  case refAsNonNull => exact ⟨_, .refAsNonNull ‹_›⟩
  case refAsNonNullNull => exact ⟨_, .refAsNonNullNull⟩
  case brOnNull => exact ⟨_, .brOnNull⟩
  case brOnNullValue => exact ⟨_, .brOnNullValue ‹_›⟩
  case brOnNonNull => exact ⟨_, .brOnNonNull ‹_›⟩
  case brOnNonNullNull => exact ⟨_, .brOnNonNullNull⟩
  case returnInvoke => exact ⟨_, .returnInvoke _ ‹_› ‹_› ‹_›⟩

end FVA.Wasm.Exec
