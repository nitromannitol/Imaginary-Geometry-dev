import IGBlueprint.Lib.ChartStop
import InteractingSLE.Spec.Sec5.Aux22StripExt
import InteractingSLE.Spec.Sec4.Special3Contact

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal

universe u

namespace IGBlueprint.Lib.N29_1

open IGBlueprint InteractingSLE.Sec4

/-- An admissible local chordal evolution with a positive good stop has no real
trace contacts at positive times. It is continued to an integrated evolution,
and the existing admissible-partial-sums trace theorem applies to every trace
before its local horizon. -/
theorem ae_localTrace_mem_H {κ : ℝ} {nL nR : ℕ}
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W B : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}
    (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hword : IsOrderedForceWord xL xR)
    (hadm : HasAdmissiblePartialSums κ ρL ρR xL xR)
    (hE : Sec2.IsSLEEvolutionUpTo κ xL xR ρL ρR P 𝓕 W VL VR B τ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T ω : WithTop ℝ≥0))
    (hT0 : ∀ ω, 0 < T ω) (hTτ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < τ ω)
    (hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord ρL ρR (Sec2.Assembly2.contWord W VL VR T ω)) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun s => W s ω) (τ ω) η →
      ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ τ ω → η t ∈ QuantumZipper.H := by
  obtain ⟨B', W', L', R', ζ, hG, hEq⟩ := Sec5.Aux22Strip.exists_integrated_of_stop hκ hE hT hT0 hTτ hgood
  have hH := hG.ae_mem_H_of_hasAdmissiblePartialSums hκ hκ4 hword hadm
  filter_upwards [hEq, hH] with ω he h
  intro η hη t ht htτ
  have hη' := Sec7.IsGeneratingTrace.congr_lt hη (fun u hu => (he.2.2 u hu).1.symm)
  exact h.2 (τ ω) η hη' t ht htτ

/-- The one right force is admissible when its weight is at least the avoidance threshold. -/
theorem admissible_one_right {κ ρ x : ℝ} (hρ : avoid κ ≤ ρ) :
    HasAdmissiblePartialSums κ (![] : Fin 0 → ℝ) ![ρ] ![] ![x] := by
  classical
  refine ⟨fun _ _ ⟨i, _⟩ => i.elim0, fun y _ ⟨i, hi⟩ => ?_⟩
  fin_cases i
  have hxy : x ≤ y := hi
  simpa [hxy, avoid] using hρ

/-- The one left force has the same admissible partial sum. -/
theorem admissible_one_left {κ ρ x : ℝ} (hρ : avoid κ ≤ ρ) :
    HasAdmissiblePartialSums κ ![ρ] (![] : Fin 0 → ℝ) ![x] ![] := by
  classical
  refine ⟨fun y _ ⟨i, hi⟩ => ?_, fun _ _ ⟨i, _⟩ => i.elim0⟩
  fin_cases i
  have hxy : y < x := hi
  simpa [hxy, avoid] using hρ

end IGBlueprint.Lib.N29_1
