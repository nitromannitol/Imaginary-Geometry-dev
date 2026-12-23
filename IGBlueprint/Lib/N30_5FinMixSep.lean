import IGBlueprint.Lib.N30_5FinMixFib
import IGBlueprint.Lib.N30_5FinMixOut
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Node 30.5, `Dec`: the two cutoffs

`exists_bump`: a smooth function with compact support in an open set which is `1` near a compact set. `sep_near`: the window near
the seeds and the complement of a larger one are separated by two cutoffs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Manifold ContDiff

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N25_1Fin

/-- **A cutoff.** -/
theorem exists_bump {C V : Set ℂ} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∃ (β : ℂ → ℝ) (W : Set ℂ), smooth β ∧ IsCompact (tsupport β) ∧ tsupport β ⊆ V ∧ IsOpen W ∧ C ⊆ W ∧ ∀ z ∈ W, β z = 1 := by
  obtain ⟨K₁, a1, a2, a3⟩ := exists_compact_between hC hV hCV
  obtain ⟨K₂, b1, b2, b3⟩ := exists_compact_between a1 hV a3
  obtain ⟨β, c1, -, c3, c4⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_interior a1.isClosed b2
  have h1 : tsupport β ⊆ K₂ := closure_minimal (by rw [c3]; exact interior_subset) b1.isClosed
  exact ⟨β, interior K₁, c1, b1.of_isClosed_subset (isClosed_tsupport _) h1, h1.trans b3, isOpen_interior, a2,
    fun z hz => (c4 z).1 (interior_subset hz)⟩

theorem hasCompactSupport_one_sub {β : ℂ → ℝ} (h : IsCompact (tsupport β)) :
    HasCompactSupport (fderiv ℝ fun z => 1 - β z) := by
  have e : fderiv ℝ (fun z => 1 - β z) = fun z => -fderiv ℝ β z := funext fun z => by
    rw [fderiv_const_sub]
  rw [e]
  exact (HasCompactSupport.fderiv (𝕜 := ℝ) (f := β) h).neg

/-- **The two cutoffs** for nested windows. -/
theorem sep_of {U O N : Window} (hO : O ≤ U) (h : insideCompactly O N) :
    ∃ B : Window, Sep U B O (points N)ᶜ := by
  obtain ⟨β₁, W₁, a1, a2, a3, a4, a5, a6⟩ := exists_bump h.1 N.isOpen h.2
  obtain ⟨β₂, W₂, b1, b2, b3, b4, b5, b6⟩ := exists_bump a2 N.isOpen a3
  refine ⟨⟨points U \ tsupport β₁, U.isOpen.sdiff (isClosed_tsupport _)⟩, fun z hz => hz.1, hO, N.isOpen.isClosed_compl,
    ⟨fun z => 1 - β₁ z, contDiff_const.sub a1, hasCompactSupport_one_sub a2, fun z hz => ?_, fun z hz => ?_⟩,
    ⟨fun z => 1 - β₂ z, (tsupport β₂)ᶜ, contDiff_const.sub b1, hasCompactSupport_one_sub b2, (isClosed_tsupport _).isOpen_compl,
      compl_subset_compl.2 b3, fun z hz => ?_, ?_⟩⟩
  · show 1 - β₁ z = 1
    rw [image_eq_zero_of_notMem_tsupport hz.2, sub_zero]
  · show 1 - β₁ z = 0
    rw [a6 z (a5 (subset_closure hz)), sub_self]
  · show 1 - β₂ z = 1
    rw [image_eq_zero_of_notMem_tsupport hz, sub_zero]
  · rintro z ⟨hzU, hz⟩
    refine ⟨hzU, fun hz1 => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz W₂ b4 (b5 hz1)
    exact hw2 (by show 1 - β₂ w = 0; rw [b6 w hw1, sub_self])

variable {n : ℕ} {d : Survey n} {g : Fin n → Ray}

/-- **The cutoffs near the seeds.** -/
theorem sep_near (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i)) (N : ℕ) :
    ∃ B : Window, Sep d.b.U B (nearW d N) (points (nearW d (N + 1)))ᶜ :=
  sep_of (nearW_le hg N) (nearW_inside hg N)

end IGBlueprint.Lib.N30_5FinMix
