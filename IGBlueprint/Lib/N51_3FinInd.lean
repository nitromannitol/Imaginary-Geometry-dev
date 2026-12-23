import IGBlueprint.Lib.N51_3FinInc

/-!
# Node 51.3: the insertion of the blocks into the tour

`insertStep`: the loops of the cells are the images of the rooted fillings (49.2) under the charts of the cells (51.1); `Blk.insert` inserts them.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- A face of the tree is a component of the half-plane off the skeleton. -/
theorem face_eq {T : BoundaryTree} {q : ℂ} (hq : q ∈ H) (h : pt q ∉ T.skeleton) :
    T.face q = connectedComponentIn (half \ T.skeleton) (pt q) := by
  have hF : frontier half ⊆ T.skeleton := subset_union_left.trans subset_closure
  have hq' : pt q ∈ T.skeletonᶜ := h
  have h3 : connectedComponentIn T.skeletonᶜ (pt q) ⊆ half := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union N17_2Far.isOpen_half isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) ⟨pt q, mem_connectedComponentIn hq', ⟨q, hq, rfl⟩⟩
    by_cases hx' : x ∈ half
    · exact Or.inl hx'
    · refine Or.inr fun h' => connectedComponentIn_subset _ _ hx (hF ?_)
      rw [N17_2Far.isOpen_half.frontier_eq]; exact ⟨h', hx'⟩
  unfold BoundaryTree.face
  rw [inter_eq_left.2 h3]
  refine Subset.antisymm ?_ (connectedComponentIn_mono _ fun x hx => hx.2)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hq')
    fun x hx => ⟨h3 hx, connectedComponentIn_subset _ _ hx⟩

/-- What is used of the cells at one field. -/
structure Lps (K : ℝ) (w : Word) (g : HField) (e : BoundaryList) (z : SeedList) : Prop where
  dec : ∀ i, N51_1Fin.decodes (boundaryTree K w e g) (fusedAt K w g (z i))
  beq : ∀ i j, Fusion.cell (fusedAt K w g (z i)) = Fusion.cell (fusedAt K w g (z j)) → Fusion.block (fusedAt K w g (z i)) = Fusion.block (fusedAt K w g (z j))
  rfl' : ∀ i, Rfl (rootFill K (Fusion.side (fusedAt K w g (z i))) (Fusion.unsigned (fusedAt K w g (z i)))) z

theorem lps_ae (hI : Inputs) {K : ℝ} {w : Word} {e : BoundaryList} {z : SeedList} (hK : narrow K) (hw : w.twoEnded K) (he : e.good) (hz : inHalf z) :
    ∀ᵐ g ∂w.field K, Lps K w g e z := by
  have hb := two_branching hK.1 hw
  obtain ⟨-, h2, -⟩ := (hI.2.2.1 K w e hK hb he).1
  have hm := mem_dense hz.1
  have h4 := ae_all_iff.2 fun i => (h2 (z i) (hm i)).2.1
  have h5 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => (h2 (z i) (hm i)).2.2 (z j) (hm j)
  have h6 := ae_all_iff.2 fun i => N51_1Fin.cell_law hI.1 N51_1Fin.lawStep hK hb (hm i) (rfl_ae hI.2.1 hK hz)
  filter_upwards [h4, h5, h6] with g a4 a5 a6
  refine ⟨a4, fun i j h => (a5 i j ?_).2, a6⟩
  show pt (z j) ∈ Fusion.cell (fusedAt K w g (z i))
  rw [h]; exact (a4 j).1.1.2.2.1

variable {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {Z : Curve} {v : Curve → ℝ}

theorem Lps.mem (h : Lps K w g e z) (i : ℕ) : pt (z i) ∈ Fusion.cell (fusedAt K w g (z i)) := (h.dec i).1.1.2.2.1

theorem Lps.off (h : Lps K w g e z) (i : ℕ) : pt (z i) ∉ (boundaryTree K w e g).skeleton := fun h' => by
  have h1 := h.mem i
  rw [(h.dec i).2.1] at h1
  exact connectedComponentIn_subset _ _ h1.1 h'

theorem Lps.sub (h : Lps K w g e z) (i : ℕ) : Fusion.cell (fusedAt K w g (z i)) ⊆ half := by
  rw [(h.dec i).2.1]; exact inter_subset_right

theorem Lps.loop (h : Lps K w g e z) (hz : inHalf z) (i : ℕ) : let b := Fusion.block (fusedAt K w g (z i))
    b.run 0 = Fusion.chart (fusedAt K w g (z i)) pole ∧ b.run 1 = Fusion.chart (fusedAt K w g (z i)) pole ∧
    b.trace = closure (Fusion.cell (fusedAt K w g (z i))) ∧
    (∀ s s' : ℝ, 0 ≤ s → s < s' → s' ≤ 1 → ∃ r ∈ Ioo s s', b.run r ∈ Fusion.cell (fusedAt K w g (z i)) ∧ ∀ r' ∈ I, b.run r' = b.run r → r' = r) ∧
    ∃ u ∈ I, b.run u = Fusion.chart (fusedAt K w g (z i)) (pt Complex.I) ∧ ∀ u' ∈ I, b.run u' = b.run u → u' = u :=
  N51_3Fin.loop (h.rfl' i) (h.dec i).1.2.1 (h.sub i) hz

/-- The seed of a cell is visited once by its loop. -/
theorem Lps.seed (h : Lps K w g e z) (hz : inHalf z) (i : ℕ) : ∃ u ∈ I, (Fusion.block (fusedAt K w g (z i))).run u = pt (z i) ∧
    ∀ u' ∈ I, (Fusion.block (fusedAt K w g (z i))).run u' = (Fusion.block (fusedAt K w g (z i))).run u → u' = u := by
  obtain ⟨-, -, -, -, u, hu, h1, h2⟩ := h.loop hz i
  exact ⟨u, hu, h1.trans (h.dec i).1.2.2.2.1, h2⟩

/-- The blocks at their positions in the tour. -/
theorem Lps.blk (h : Lps K w g e z) (hz : inHalf z) (hT : (boundaryTree K w e g).tours e Z v)
    (h1 : ∀ i, position (boundaryTree K w e g) v (fusedAt K w g (z i)) ∈ unitInterval ∧
      Z.run (position (boundaryTree K w e g) v (fusedAt K w g (z i))) = (Fusion.past (fusedAt K w g (z i))).finish)
    (h2 : ∀ i j, position (boundaryTree K w e g) v (fusedAt K w g (z i)) = position (boundaryTree K w e g) v (fusedAt K w g (z j)) ↔
      Fusion.cell (fusedAt K w g (z i)) = Fusion.cell (fusedAt K w g (z j)))
    (h3 : closure (range (position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z)) = unitInterval) :
    Blk Z (position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z) (fun i => Fusion.cell (fusedAt K w g (z i)))
      (fun i => Fusion.block (fusedAt K w g (z i))) where
  dns := h3
  same := h2
  beq := h.beq
  tr := hT.1.2.2
  fr := hT.2.1 ▸ subset_union_left.trans subset_closure
  cell i := by
    have hi : z i ∈ H := mem_dense hz.1 i
    refine ⟨pt (z i), ⟨⟨z i, hi, rfl⟩, hT.2.1 ▸ h.off i⟩, ?_⟩
    rw [hT.2.1, ← face_eq hi (h.off i)]; exact (h.dec i).2.1
  beg i := ((h.loop hz i).1.trans (h.dec i).1.2.2.1).trans (h1 i).2.symm
  fin i := ((h.loop hz i).2.1.trans (h.dec i).1.2.2.1).trans (h1 i).2.symm
  btr i := (h.loop hz i).2.2.1
  once i := (h.loop hz i).2.2.2.1

/-- **The insertion.** -/
theorem insertStep : InsertStep := by
  intro hI K w e z hK hw he hz
  filter_upwards [lps_ae hI hK hw he hz] with g h Z v hT D t h1 h2 h3
  have hB := h.blk hz hT h1 h2 h3
  obtain ⟨T, hTc⟩ := exists_clock h3
  obtain ⟨X, T', hX⟩ := hB.insert hTc
  have hvis : ∀ i, ∃! s, s ∈ X.times (pt (z i)) := fun i => by
    obtain ⟨u, hu, a1, a2⟩ := h.seed hz i
    have := hX.once i u hu (by rw [a1]; exact h.mem i) a2
    rwa [a1] at this
  refine ⟨X, ⟨Z, v, T', hT, hX.clock, h3, h2, fun i => ?_, hX.run, hX.flat⟩, hvis, N44_1Fin.Cod.dense_of_between fun a b ha hab hb => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hX.block i
    refine ⟨h.dec i, ⟨(h.dec i).1, a1, a2, ?_, ?_⟩, (h1 i).2, a3⟩
    · exact (h.loop hz i).1.trans (h.dec i).1.2.2.1
    · exact (h.loop hz i).2.1.trans (h.dec i).1.2.2.1
  · obtain ⟨i, u, hu, hm, ho, r, hr, hr'⟩ := hX.dense a ⟨ha, hab.le.trans hb⟩ b ⟨ha.trans hab.le, hb⟩ hab
    have hK' : IsClosed (X.run '' (Icc 0 a ∪ Icc b 1)) :=
      ((isCompact_Icc.union isCompact_Icc).image (N17_2Window.continuous_run X)).isClosed
    have hrI : r ∈ I := ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
    have hn : (Fusion.block (fusedAt K w g (z i))).run u ∉ X.run '' (Icc 0 a ∪ Icc b 1) := by
      rintro ⟨s, hs, e'⟩
      have hsI : s ∈ I := by
        rcases hs with hs | hs
        · exact ⟨hs.1, hs.2.trans (hab.le.trans hb)⟩
        · exact ⟨ha.trans (hab.le.trans hs.1), hs.2⟩
      have := (hX.once i u hu hm ho).unique ⟨hsI, e'⟩ ⟨hrI, hr'⟩
      subst this
      rcases hs with hs | hs
      · linarith [hs.2, hr.1]
      · linarith [hs.1, hr.2]
    have hO : IsOpen (pt ⁻¹' (Fusion.cell (fusedAt K w g (z i)) \ X.run '' (Icc 0 a ∪ Icc b 1))) :=
      ((hB.isOpen i).sdiff hK').preimage OnePoint.continuous_coe
    obtain ⟨x, hx, e'⟩ := h.sub i hm
    rw [← e'] at hm hn
    obtain ⟨_, h5, k, rfl⟩ := mem_closure_iff.1 (hz.1.2 hx) _ hO ⟨hm, hn⟩
    refine ⟨k, ?_⟩
    obtain ⟨s, hs, -⟩ := hvis k
    have h6 : X.firstTime {pt (z k)} ∈ I := N44_1Fin.Cod.visit_mem X (z k)
    have h7 : X.run (X.firstTime {pt (z k)}) = pt (z k) := by
      obtain ⟨u', hu', h''⟩ := N2_9.exists_first (isClosed_singleton (x := pt (z k))) X ⟨⟨s, hs.1⟩, by rw [← N17_2Chart.run_coe]; exact hs.2⟩
      exact (N17_2Step.firstTime_spec (show pt (z k) ∈ X.trace from ⟨s, hs.1, hs.2⟩)).2
    by_contra hcon
    refine h5.2 ⟨_, ?_, h7⟩
    by_cases h8 : X.firstTime {pt (z k)} ≤ a
    · exact Or.inl ⟨h6.1, h8⟩
    · refine Or.inr ⟨?_, h6.2⟩
      by_contra h9
      exact hcon ⟨not_le.1 h8, not_le.1 h9⟩

end IGBlueprint.Lib.N51_3Fin
