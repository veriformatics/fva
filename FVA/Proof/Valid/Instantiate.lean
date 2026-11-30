import FVA.Proof.Valid.InstantiatePrepare

namespace FVA.Wasm.Valid

open FVA.Wasm FVA.Wasm.Exec

/-- Instantiation is well typed: the prepared store and instance are (`InitProof.prepared_ok`);
the typed initialization code then inherits preservation along its successful execution. -/
theorem instantiationOK (pres : Preservation) : InstantiationOK := by
  intro H m s s' imports inst hv hh hs hi
  obtain ⟨him, s₁, hprep, hsteps⟩ := hi
  obtain ⟨hstore, hext₁, C, hinst, hctx⟩ := InitProof.prepared_ok pres hv hs him hprep
  have hcfg : ConfigOK ⟨s₁, ⟨[], inst⟩, (initCode m).map .plain⟩ [] :=
    ⟨hstore, C, InitProof.empty_frame hinst,
      ASeqT.plain ((InitProof.initCode_typed hv).transport hctx)⟩
  obtain ⟨hext, hfinal⟩ := InitProof.preservation_path pres hh hcfg hsteps
  refine ⟨hfinal.1, InitProof.extends_trans hext₁ hext, ?_⟩
  obtain ⟨D, hframe, _⟩ := hfinal.2
  obtain ⟨D₀, ts, hinst', _, _⟩ := hframe
  exact ⟨D₀, hinst'⟩

end FVA.Wasm.Valid
