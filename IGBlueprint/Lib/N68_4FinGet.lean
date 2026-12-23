import IGBlueprint.Lib.N68_4FinBra
import IGBlueprint.Lib.N68_4FinEnds
import IGBlueprint.Lib.N68_3FinCel

/-!
# Node 68.4: the data of the cells from the insertion of the blocks

`get`: from the record `N68_3Fin.Sit` of 68.3 at one field, with a filling which has the clauses `Shape` and with rooted fillings which have the clauses `Rtd`, the records `Cd`
and `Br` for the fused cells of the seeds and for the branches to the seeds, and the record `Flt` of the insertion into the tour of the boundary.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N67_2Fin (Rooting)
open IGBlueprint.Lib.N51_3Fin (Flt Rd mt)

variable {R : Rooting} {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {A : Curve}

/-- The cells of the seeds. -/
abbrev Ce (K : ℝ) (w : Word) (g : HField) (z : SeedList) (i : ℕ) : Region := Fusion.cell (fusedAt K w g (z i))
/-- Their charts. -/
abbrev Ch (K : ℝ) (w : Word) (g : HField) (z : SeedList) (i : ℕ) : SphereMap := Fusion.chart (fusedAt K w g (z i))
/-- The rooted fillings in the cells. -/
abbrev Rf (R : Rooting) (K : ℝ) (w : Word) (g : HField) (z : SeedList) (i : ℕ) : Curve :=
  R K (Fusion.side (fusedAt K w g (z i))) (Fusion.unsigned (fusedAt K w g (z i)))
/-- The branches to the seeds. -/
abbrev Bs (K : ℝ) (w : Word) (g : HField) (z : SeedList) (i : ℕ) : Curve := N36_2Fin.targetBranch K w (pt (z i)) g

theorem get (h : N68_3Fin.Sit R K w g e z A) (hA : N36_2Fin.Shape A) (hR : ∀ i, Rtd (Rf R K w g z i)) :
    Cd A z (Ce K w g z) (Ch K w g z) (Rf R K w g z) ∧
      (∃ a, Br A z (Ce K w g z) (Bs K w g z) a ∧ ∀ i, (Bs K w g z i).part 0 (a i) = Fusion.past (fusedAt K w g (z i))) ∧
      ∃ Z t b T S B v, Flt Z t (Ce K w g z) b A T ∧ Rd S B e Z v := by
  obtain ⟨Z, v, T, h1, h2, -, h4, h5, h6, h7⟩ := h.tour
  set t : ℕ → ℝ := N51_3Fin.position (N51_1Fin.boundaryTree K w e g) v ∘ (fusedAt K w g ∘ z) with ht
  have hF : Flt Z t (Ce K w g z) (fun i => N67_2Fin.block R (fusedAt K w g (z i))) A T :=
    ⟨h2, fun i => ⟨(h5 i).2.1.2.1, (h5 i).2.1.2.2.1, (h5 i).2.2.2⟩, h6, h7, fun i => (h5 i).2.1.2.2.2.1.trans (h5 i).2.2.1.symm, fun i => (h5 i).2.1.2.2.2.2.trans (h5 i).2.2.1.symm⟩
  have hmark := fun i => (h.good i).marked
  have hmem : ∀ i, pt (z i) ∈ Ce K w g z i := fun i => N67_2Fin.mark_mem (d := fusedAt K w g (z i)) (hmark i)
  have hin : ∀ i j, pt (z i) ∈ Ce K w g z j → tm A z i ∈ Icc (A.firstIn (Ce K w g z j)) (A.lastIn (Ce K w g z j)) := fun i j hm => by
    have h8 : tm A z i ∈ A.inRegion (Ce K w g z j) := ⟨N44_1Fin.Cod.visit_mem A _, by
      show A.run (tm A z i) ∈ _
      rw [show A.run (tm A z i) = pt (z i) from N44_1Fin.Cod.visit_run h.dense i]; exact hm⟩
    exact ⟨csInf_le ⟨0, fun _ h => h.1.1⟩ h8, le_csSup ⟨1, fun _ h => h.1.2⟩ h8⟩
  have heq : ∀ i j, pt (z i) ∈ Ce K w g z j → t i = t j := fun i j hm =>
    ((((hF.block i).2.2 _ (N44_1Fin.Cod.visit_mem A _)).2 (hin i i (hmem i))).symm).trans (((hF.block j).2.2 _ (N44_1Fin.Cod.visit_mem A _)).2 (hin i j hm))
  have hlt : ∀ i j, t i < t j → A.lastIn (Ce K w g z i) < A.firstIn (Ce K w g z j) := fun i j hij => by
    by_contra! hn
    obtain ⟨a1, a2, a3⟩ := hF.rng i
    obtain ⟨b1, b2, b3⟩ := hF.rng j
    have m1 : A.lastIn (Ce K w g z i) ∈ unitInterval := ⟨a1.trans a2, a3⟩
    have m2 : A.firstIn (Ce K w g z j) ∈ unitInterval := ⟨b1, b2.trans b3⟩
    have := h2.2.1 m2 m1 hn
    rw [((hF.block i).2.2 _ m1).2 ⟨a2, le_rfl⟩, ((hF.block j).2.2 _ m2).2 ⟨le_rfl, b2⟩] at this
    linarith
  have hsub : ∀ i, Ce K w g z i ⊆ half := fun i => (connectedComponentIn_subset _ _).trans sdiff_subset
  refine ⟨⟨hA, h.dense, fun i => (h.good i).pos, h.list.2, fun i => (hmark i).2.1, hsub, fun i => ?_, fun i => (h.good i).inj, hR, fun i => (hF.block i).1, fun i => (hF.block i).2.1,
    fun i => ?_, hmem, fun i j => ?_, fun i j hm => (h4 i j).1 (heq i j hm)⟩, ?_, ?_⟩
  · exact IsOpen.connectedComponentIn (N17_2Far.isOpen_half.sdiff (N74_1Full.isCompact_trace.isClosed))
  · show Fusion.chart _ pole ∈ half
    rw [(hmark i).2.2.1]; exact (h.good i).inner
  · rcases lt_trichotomy (t i) (t j) with h8 | h8 | h8
    · exact .inr (.inl (hlt i j h8))
    · exact .inl ((h4 i j).1 h8)
    · exact .inr (.inr (hlt j i h8))
  · obtain ⟨a, a1, a2⟩ := N51_3Fin.sits h.labels h.cel h1
    refine ⟨a, br_of hF a1 (fun i => ?_) (fun i => ?_) heq, a2⟩
    · show N51_3Fin.position _ _ _ = N51_3Fin.ps _ _ _ _
      exact (h.cel.pos h.labels h1 i).trans (congrArg _ (a2 i).symm)
    · show _ = Curve.atPoint _ _
      rw [a2 i]; rfl
  · exact ⟨Z, t, _, T, _, _, v, hF, h.cel.rd h.labels h1⟩

end IGBlueprint.Lib.N68_4Fin
