import FVA.Proof.Wasi.WfRun

/-!
# Every valid start is well formed (D89)

`init_wf`: a process `State.init` builds from inputs `InitOK` admits is `State.Wf`, given
fewer than 2^31 − 3 preopens (descriptors `3 + i` below 2^31) and fewer than 2^64 nodes (serial
numbers `i + 1` below 2^64). `initNodes` = the trees flattened consecutively (`initNodes_eq`);
the roots then every entry's target enumerate the node indices exactly once (`Tree.flats_targets`),
so no node has two parents or is both a root and an entry's target.
-/

namespace FVA.Wasi

/-- A body's entries (none for a file). -/
def Body.ents : Body → List (Bytes × Nat)
  | .file _ => []
  | .dir es => es

/-- The nodes every entry of `bs` points to, in order. -/
def nodeTargets (bs : List Body) : List Nat := bs.flatMap fun b => b.ents.map (·.2)

/-- What `State.Wf` asks of one node's body: distinct valid entry names, a size below 2^64. -/
def Body.Ok (b : Body) : Prop :=
  (b.ents.map (·.1)).Nodup ∧ (∀ e ∈ b.ents, Name.Ok e.1) ∧ b.size < 2 ^ 64

theorem nodeTargets_cons (b : Body) (bs : List Body) :
    nodeTargets (b :: bs) = b.ents.map (·.2) ++ nodeTargets bs := by
  simp [nodeTargets]

theorem nodeTargets_append (as bs : List Body) :
    nodeTargets (as ++ bs) = nodeTargets as ++ nodeTargets bs := by
  simp [nodeTargets]

private theorem range'_add (k a b : Nat) :
    List.range' k (a + b) = List.range' k a ++ List.range' (k + a) b := by
  induction a generalizing k with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, List.range'_succ, List.range'_succ, ih,
      List.cons_append, show k + 1 + a = k + (a + 1) by omega]

private theorem range'_cons (k s S : Nat) (hs : 0 < s) :
    List.range' k (s + S) = k :: (List.range' (k + 1) (s - 1) ++ List.range' (k + s) S) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [range'_add, List.range'_succ, Nat.add_sub_cancel, List.cons_append]

private theorem range'_nodup (k n : Nat) : (List.range' k n).Nodup := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.nodup_cons]
    refine ⟨fun h => ?_, ih (k + 1)⟩
    have := List.mem_range'_1.mp h
    omega

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  cases t <;> simp only [Tree.size] <;> omega

mutual
theorem Tree.flat_length (k : Nat) : (t : Tree) → (t.flat k).length = t.size
  | .file _ => by simp only [Tree.flat, Tree.size, List.length_cons, List.length_nil]
  | .dir es => by
    simp only [Tree.flat, Tree.size, List.length_cons, Tree.flats_length (k + 1) es]
    omega
theorem Tree.flats_length (k : Nat) :
    (es : List (Bytes × Tree)) → (Tree.flats k es).length = Tree.sizes es
  | [] => by simp only [Tree.flats, Tree.sizes, List.length_nil]
  | (_, t) :: es => by
    simp only [Tree.flats, Tree.sizes, List.length_append, Tree.flat_length k t,
      Tree.flats_length (k + t.size) es]
end

theorem Tree.links_length (k : Nat) :
    (es : List (Bytes × Tree)) → (Tree.links k es).length = es.length
  | [] => by simp only [Tree.links, List.length_nil]
  | (_, t) :: es => by
    simp only [Tree.links, List.length_cons, Tree.links_length (k + t.size) es]

theorem Tree.links_names (k : Nat) :
    (es : List (Bytes × Tree)) → (Tree.links k es).map (·.1) = es.map (·.1)
  | [] => by simp only [Tree.links, List.map_nil]
  | (_, t) :: es => by
    simp only [Tree.links, List.map_cons, Tree.links_names (k + t.size) es]

private theorem foldl_init (dirs : List (Bytes × Tree)) (A : List Body) (R : List (Bytes × Nat)) :
    dirs.foldl (fun acc d => (acc.1 ++ d.2.flat acc.1.length, acc.2 ++ [(d.1, acc.1.length)]))
      (A, R) = (A ++ Tree.flats A.length dirs, R ++ Tree.links A.length dirs) := by
  induction dirs generalizing A R with
  | nil => simp [Tree.flats, Tree.links]
  | cons d ds ih =>
    obtain ⟨n, t⟩ := d
    simp only [List.foldl_cons]
    rw [ih]
    simp only [Tree.flats, Tree.links, List.length_append, Tree.flat_length, List.append_assoc,
      List.singleton_append]

theorem initNodes_eq (dirs : List (Bytes × Tree)) :
    initNodes dirs = (Tree.flats 0 dirs, Tree.links 0 dirs) := by
  unfold initNodes
  simpa using foldl_init dirs [] []

/-! ## Each node index is a root or one entry's target, once -/

mutual
theorem Tree.flat_targets (k : Nat) : (t : Tree) →
    (nodeTargets (t.flat k)).Perm (List.range' (k + 1) (t.size - 1))
  | .file _ => by simp [Tree.flat, Tree.size, nodeTargets, Body.ents]
  | .dir es => by
    rw [Tree.flat, nodeTargets_cons, Tree.size, Nat.add_sub_cancel_left]
    exact Tree.flats_targets (k + 1) es
theorem Tree.flats_targets (k : Nat) : (es : List (Bytes × Tree)) →
    ((Tree.links k es).map (·.2) ++ nodeTargets (Tree.flats k es)).Perm
      (List.range' k (Tree.sizes es))
  | [] => by simp [Tree.links, Tree.flats, Tree.sizes, nodeTargets]
  | (_, t) :: es => by
    rw [Tree.links, Tree.flats, Tree.sizes, nodeTargets_append, List.map_cons, List.cons_append,
      range'_cons k t.size (Tree.sizes es) (Tree.size_pos t)]
    refine List.Perm.cons k ?_
    rw [← List.append_assoc]
    refine (List.perm_append_comm.append_right _).trans ?_
    rw [List.append_assoc]
    exact (Tree.flat_targets k t).append (Tree.flats_targets (k + t.size) es)
end

/-- Distinct targets across a node list: an entry's target names its node and the entry. -/
theorem parent_unique : ∀ (bs : List Body), (nodeTargets bs).Nodup →
    ∀ p (hp : p < bs.length) q (hq : q < bs.length), ∀ e ∈ bs[p].ents, ∀ f ∈ bs[q].ents,
      e.2 = f.2 → p = q ∧ e = f
  | [], _ => by simp
  | b :: bs, h => by
    rw [nodeTargets_cons, List.nodup_append] at h
    obtain ⟨h1, h2, h3⟩ := h
    intro p hp q hq e he f hf hef
    have hx : ∀ x ∈ b.ents, ∀ y ∈ nodeTargets bs, x.2 ≠ y := fun x hx y hy =>
      h3 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ hy
    have hy : ∀ i (hi : i < bs.length), ∀ y ∈ bs[i].ents, y.2 ∈ nodeTargets bs := fun i hi y hy =>
      List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    cases p with
    | zero =>
      cases q with
      | zero => exact ⟨rfl, List.inj_on_of_nodup_map h1 he hf hef⟩
      | succ q =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he hf
        exact absurd hef (hx e he _ (hy q (by simpa using hq) f hf))
    | succ p =>
      cases q with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he hf
        exact absurd hef.symm (hx f hf _ (hy p (by simpa using hp) e he))
      | succ q =>
        simp only [List.getElem_cons_succ] at he hf
        have := parent_unique bs h2 p (by simpa using hp) q (by simpa using hq) e he f hf hef
        exact ⟨by rw [this.1], this.2⟩

/-! ## Bodies + roots -/

theorem wfList_names : ∀ (es : List (Bytes × Tree)), Tree.WfList es → ∀ p ∈ es, Name.Ok p.1
  | [], _ => by simp
  | (n, t) :: es, h => by
    simp only [Tree.WfList] at h
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact wfList_names es h.2.2 p hp

mutual
theorem Tree.flat_ok (k : Nat) : (t : Tree) → t.Wf → ∀ b ∈ t.flat k, b.Ok
  | .file d, h => by
    simp only [Tree.Wf] at h
    intro b hb
    simp only [Tree.flat, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact ⟨List.nodup_nil, by simp [Body.ents], by simpa [Body.size] using h⟩
  | .dir es, h => by
    simp only [Tree.Wf] at h
    intro b hb
    simp only [Tree.flat, List.mem_cons] at hb
    rcases hb with rfl | hb
    · refine ⟨by simpa [Body.ents, Tree.links_names] using h.1, fun e he => ?_, ?_⟩
      · have hm : e.1 ∈ (Tree.links (k + 1) es).map (·.1) := List.mem_map.mpr ⟨e, he, rfl⟩
        rw [Tree.links_names] at hm
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
        exact hpe ▸ wfList_names es h.2 p hp
      · simp only [Body.size]
        exact Nat.two_pow_pos 64
    · exact Tree.flats_ok (k + 1) es h.2 b hb
theorem Tree.flats_ok (k : Nat) :
    (es : List (Bytes × Tree)) → Tree.WfList es → ∀ b ∈ Tree.flats k es, b.Ok
  | [], _ => by simp [Tree.flats]
  | (_, t) :: es, h => by
    simp only [Tree.WfList] at h
    intro b hb
    simp only [Tree.flats, List.mem_append] at hb
    rcases hb with hb | hb
    · exact Tree.flat_ok k t h.2.1 b hb
    · exact Tree.flats_ok (k + t.size) es h.2.2 b hb
end

theorem forest_ok (k : Nat) :
    ∀ (ds : List (Bytes × Tree)), (∀ d ∈ ds, d.2.Wf) → ∀ b ∈ Tree.flats k ds, b.Ok
  | [], _ => by simp [Tree.flats]
  | (n, t) :: ds, h => by
    intro b hb
    simp only [Tree.flats, List.mem_append] at hb
    rcases hb with hb | hb
    · exact Tree.flat_ok k t (h (n, t) (by simp)) b hb
    · exact forest_ok (k + t.size) ds (fun d hd => h d (by simp [hd])) b hb

theorem roots_dir (k : Nat) :
    ∀ (ds : List (Bytes × Tree)), (∀ d ∈ ds, ∃ es, d.2 = .dir es) →
      ∀ r ∈ Tree.links k ds, k ≤ r.2 ∧ ∃ es, (Tree.flats k ds)[r.2 - k]? = some (.dir es)
  | [], _ => by simp [Tree.links]
  | (n, t) :: ds, h => by
    intro r hr
    simp only [Tree.links, List.mem_cons] at hr
    rcases hr with rfl | hr
    · obtain ⟨es, ht⟩ := h (n, t) (by simp)
      simp only at ht
      subst ht
      exact ⟨Nat.le_refl _, Tree.links (k + 1) es, by simp [Tree.flats, Tree.flat]⟩
    · obtain ⟨hk, es, he⟩ :=
        roots_dir (k + t.size) ds (fun d hd => h d (by simp [hd])) r hr
      refine ⟨by omega, es, ?_⟩
      rw [Tree.flats, List.getElem?_append_right (by rw [Tree.flat_length]; omega),
        Tree.flat_length, show r.2 - k - t.size = r.2 - (k + t.size) by omega]
      exact he

/-! ## The state's views -/

theorem entries_of {σ : State} {B : List Body} (h : σ.nodes = B.mapIdx fun i b => ⟨i + 1, b⟩)
    {n : Nat} (hn : n < B.length) : σ.entries n = B[n].ents := by
  unfold State.entries
  rw [h, List.getElem?_mapIdx, List.getElem?_eq_getElem hn]
  generalize B[n] = b
  cases b <;> rfl

theorem isDir_of {σ : State} {B : List Body} (h : σ.nodes = B.mapIdx fun i b => ⟨i + 1, b⟩)
    {n : Nat} {es : List (Bytes × Nat)} (hb : B[n]? = some (.dir es)) : σ.isDir n = true := by
  unfold State.isDir
  rw [h, List.getElem?_mapIdx, hb]
  rfl

private theorem wf_of {σ : State} {dirs : List (Bytes × Tree)}
    (hfds : σ.fds = initFds (Tree.links 0 dirs)) (hfree : σ.free = [])
    (hnodes : σ.nodes = (Tree.flats 0 dirs).mapIdx fun i b => ⟨i + 1, b⟩)
    (hroots : σ.roots = Tree.links 0 dirs) (hw : ∀ d ∈ dirs, d.2.Wf ∧ ∃ es, d.2 = .dir es)
    (hc : σ.clocks.length = clockCount) (hct : ∀ t ∈ σ.clocks, t < 2 ^ 64)
    (hd : dirs.length + 3 < 2 ^ 31) (hn : Tree.sizes dirs < 2 ^ 64) : σ.Wf := by
  have hlen : (Tree.flats 0 dirs).length = Tree.sizes dirs := Tree.flats_length 0 dirs
  have hperm := Tree.flats_targets 0 dirs
  have hlt : ∀ x ∈ (Tree.links 0 dirs).map (·.2) ++ nodeTargets (Tree.flats 0 dirs),
      x < Tree.sizes dirs := by
    intro x hx
    have := List.mem_range'_1.mp (hperm.subset hx)
    omega
  have hnd := hperm.nodup_iff.mpr (range'_nodup _ _)
  rw [List.nodup_append] at hnd
  obtain ⟨hndR, hndT, hdisj⟩ := hnd
  have hok := forest_ok 0 dirs (fun d hd => (hw d hd).1)
  have hdirs := roots_dir 0 dirs (fun d hd => (hw d hd).2)
  have hlinks := Tree.links_length 0 dirs
  have hNl : σ.nodes.length = Tree.sizes dirs := by rw [hnodes, List.length_mapIdx, hlen]
  have hisdir : ∀ r ∈ σ.roots, σ.isDir r.2 = true := by
    intro r hr
    rw [hroots] at hr
    obtain ⟨-, es, hes⟩ := hdirs r hr
    exact isDir_of hnodes (es := es) (by simpa using hes)
  have htgt : ∀ p < σ.nodes.length, ∀ e ∈ σ.entries p, e.2 ∈ nodeTargets (Tree.flats 0 dirs) := by
    intro p hp e he
    have hb : p < (Tree.flats 0 dirs).length := by omega
    rw [entries_of hnodes hb] at he
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  refine ⟨by rw [hfds]; exact initFds_keys_nodup _, by rw [hfree]; exact List.nodup_nil, ?_,
    by simp [hfree], hisdir, ?_, ?_, by rw [hroots]; exact hndR, ?_, ?_, ?_, hc, hct⟩
  · intro e he
    rw [hfds] at he
    rcases initFds_mem he with ⟨hk, k, t, b, i, hd', hk3⟩ | ⟨i, hi, hk, hd'⟩
    · refine ⟨by omega, by simp [hfree], ?_⟩
      unfold Desc.Ok; rw [hd']; exact hk3
    · refine ⟨by omega, by simp [hfree], ?_⟩
      unfold Desc.Ok; rw [hd']
      exact hisdir _ (by rw [hroots]; exact List.getElem_mem hi)
  · intro n hn'
    have hb : n < (Tree.flats 0 dirs).length := by omega
    rw [entries_of hnodes hb]
    obtain ⟨h1, h2, -⟩ := hok _ (List.getElem_mem hb)
    refine ⟨h1, fun e he => ⟨h2 e he, ?_⟩⟩
    rw [hNl]
    exact hlt _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, List.getElem_mem hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩))
  · intro p hp q hq e he f hf hef
    have hp' : p < (Tree.flats 0 dirs).length := by omega
    have hq' : q < (Tree.flats 0 dirs).length := by omega
    rw [entries_of hnodes hp'] at he
    rw [entries_of hnodes hq'] at hf
    exact parent_unique _ hndT p hp' q hq' e he f hf hef
  · intro r hr p hp e he heq
    rw [hroots] at hr
    exact hdisj _ (List.mem_map.mpr ⟨r, hr, rfl⟩) _ (htgt p hp e he) heq.symm
  · rw [hnodes, List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [List.getElem_map, List.getElem_mapIdx] at hij
    exact Fin.ext (by omega)
  · intro x hx
    rw [hnodes, List.mem_mapIdx] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨show i + 1 < 2 ^ 64 by omega, (hok _ (List.getElem_mem hi)).2.2⟩

/-- D89: every start `InitOK` admits is well formed, given fewer than 2^31 − 3 preopens and
fewer than 2^64 nodes. -/
theorem init_wf {args env : List Bytes} {stdin : Bytes} {dirs : List (Bytes × Tree)}
    {clocks : List Nat} (h : InitOK dirs clocks) (hd : dirs.length + 3 < 2 ^ 31)
    (hn : Tree.sizes dirs < 2 ^ 64) : (State.init args env stdin dirs clocks).Wf :=
  wf_of (by simp only [State.init, initNodes_eq]) rfl (by simp only [State.init, initNodes_eq])
    (by simp only [State.init, initNodes_eq]) h.1 h.2.1 h.2.2 hd hn

/-! ## `InitOK` decided (a claim's start checks its inputs, not the built state) -/

mutual
/-- `Tree.Wf`, decided. -/
def Tree.decWf : (t : Tree) → Decidable t.Wf
  | .file d =>
    if h : d.length < 2 ^ 64 then isTrue (by simp only [Tree.Wf]; exact h)
    else isFalse (by simp only [Tree.Wf]; exact h)
  | .dir es =>
    match Tree.decWfList es with
    | isTrue hs =>
      if h : (es.map (·.1)).Nodup then isTrue (by simp only [Tree.Wf]; exact ⟨h, hs⟩)
      else isFalse (by simp only [Tree.Wf]; exact fun h' => h h'.1)
    | isFalse hs => isFalse (by simp only [Tree.Wf]; exact fun h' => hs h'.2)
/-- `Tree.WfList`, decided. -/
def Tree.decWfList : (es : List (Bytes × Tree)) → Decidable (Tree.WfList es)
  | [] => isTrue (by simp only [Tree.WfList])
  | (n, t) :: es =>
    match Tree.decWf t, Tree.decWfList es with
    | isTrue ht, isTrue hs =>
      if h : Name.Ok n then isTrue (by simp only [Tree.WfList]; exact ⟨h, ht, hs⟩)
      else isFalse (by simp only [Tree.WfList]; exact fun h' => h h'.1)
    | isFalse ht, _ => isFalse (by simp only [Tree.WfList]; exact fun h' => ht h'.2.1)
    | _, isFalse hs => isFalse (by simp only [Tree.WfList]; exact fun h' => hs h'.2.2)
end

instance (t : Tree) : Decidable t.Wf := Tree.decWf t

instance (t : Tree) : Decidable (∃ es, t = .dir es) :=
  match t with
  | .file _ => isFalse fun ⟨_, h⟩ => Tree.noConfusion h
  | .dir es => isTrue ⟨es, rfl⟩

instance (dirs : List (Bytes × Tree)) (clocks : List Nat) : Decidable (InitOK dirs clocks) := by
  unfold InitOK; infer_instance

end FVA.Wasi
