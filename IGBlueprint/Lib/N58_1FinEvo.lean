import IGBlueprint.Lib.N35_4FinLoc
import InteractingSLE.Spec.Supplement.G12RemBridge

/-!
# Node 58.1, `MissStep`: a chordal evolution does not come to its mark

`Avoids q xL xR ρL ρR c`: the trace of every evolution with these data misses the point `c`. `avoids_right`, `avoids_left`: a mark with a
nearer mark, cumulative weight above `-2` before it and above `q/2 - 4` with it (node 2.5 for evolutions). `ae_local`: the same for an
evolution before a stop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N58_1Fin

open InteractingSLE.Sec2.Assembly2

variable {q : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}

/-- Every evolution with these data has a trace which misses `c`. -/
def Avoids (q : ℝ) {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (c : ℂ) : Prop :=
  ∀ ⦃Ω : Type⦄ ⦃mΩ : MeasurableSpace Ω⦄ ⦃P : Measure Ω⦄ [IsProbabilityMeasure P] ⦃F : Filtration ℝ≥0 mΩ⦄ ⦃W : ℝ≥0 → Ω → ℝ⦄
    ⦃VL : Fin nL → ℝ≥0 → Ω → ℝ⦄ ⦃VR : Fin nR → ℝ≥0 → Ω → ℝ⦄ ⦃B : ℝ≥0 → Ω → ℝ⦄ ⦃ζ : Ω → ℝ≥0∞⦄,
    IsIntegratedSLEEvolution q xL xR ρL ρR P F W VL VR B ζ →
      ∀ᵐ ω ∂P, ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → η t ≠ c

/-- A trace for almost every sample. -/
theorem exists_trace (hq : 0 < q) (hOrd : IsOrderedForceWord xL xR) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hE : IsIntegratedSLEEvolution q xL xR ρL ρR P F W VL VR B ζ) :
    ∃ η : Ω → ℝ≥0 → ℂ, ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω) := by
  refine ⟨fun ω => Classical.epsilon fun η => IsGeneratingTrace (fun t => W t ω) (ζ ω) η, ?_⟩
  filter_upwards [hE.ae_exists_isGeneratingTrace hq hOrd] with ω h
  obtain ⟨-, η, hη, -⟩ := h
  exact Classical.epsilon_spec (p := fun η => IsGeneratingTrace (fun t => W t ω) (ζ ω) η) ⟨η, hη⟩

/-- **A mark on the right is missed.** -/
theorem avoids_right (hq : 0 < q) (hOrd : IsOrderedForceWord xL xR) {y : ℝ} (hy : 0 < y)
    (hS : q / 2 - 4 < ∑ i ∈ univ.filter (fun i => xR i ≤ y), ρR i) (hc : ∃ i, xR i < y)
    (hl : -2 < ∑ i ∈ univ.filter (fun i => xR i < y), ρR i) : Avoids q xL xR ρL ρR (y : ℂ) := by
  intro Ω mΩ P hP F W VL VR B ζ hE
  obtain ⟨η, hη⟩ := exists_trace hq hOrd hE
  filter_upwards [hη, Supp7.G12.ae_trace_ne_of_rightCovered2 hq hOrd hE hη hy hS ⟨hc, hl⟩] with ω h1 h2
  exact ⟨η ω, h1, fun t ht => h2 t ht.le⟩

/-- **A mark on the left is missed.** -/
theorem avoids_left (hq : 0 < q) (hOrd : IsOrderedForceWord xL xR) {y : ℝ} (hy : y < 0)
    (hS : q / 2 - 4 < ∑ i ∈ univ.filter (fun i => y ≤ xL i), ρL i) (hc : ∃ i, y < xL i)
    (hl : -2 < ∑ i ∈ univ.filter (fun i => y < xL i), ρL i) : Avoids q xL xR ρL ρR (y : ℂ) := by
  intro Ω mΩ P hP F W VL VR B ζ hE
  obtain ⟨η, hη⟩ := exists_trace hq hOrd hE
  filter_upwards [hη, Supp7.G12.ae_trace_ne_of_leftCovered2 hq hOrd hE hη hy hS ⟨hc, hl⟩] with ω h1 h2
  exact ⟨η ω, h1, fun t ht => h2 t ht.le⟩

/-- **An evolution before a stop misses the point.** -/
theorem ae_local {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (hq : 0 < q)
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hE : Sec2.IsSLEEvolutionUpTo q xL xR ρL ρR P F W VL VR B ζ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation F P) (fun ω => (T ω : WithTop ℝ≥0)))
    (hT0 : ∀ ω, 0 < T ω) (hTζ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω)
    (hGood : ∀ᵐ ω ∂P, GoodWord ρL ρR (contWord W VL VR T ω)) {c : ℂ} (hc : Avoids q xL xR ρL ρR c) :
    ∀ᵐ ω ∂P, ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace (W · ω) (ζ ω) η ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → η t ≠ c := by
  obtain ⟨B', gW, gL, gR, ζG, hG, hEq⟩ :=
    Sec5.Aux22Strip.exists_integrated_of_stop hq hE hT hT0 hTζ hGood
  filter_upwards [hEq, hc hG] with ω he hm
  obtain ⟨η, hη, hm⟩ := hm
  exact ⟨η, Sec7.IsGeneratingTrace.congr_lt (hη.mono_horizon he.2.1) fun t ht => (he.2.2 t ht).1,
    fun t ht => hm t (lt_of_lt_of_le ht he.2.1)⟩

end IGBlueprint.Lib.N58_1Fin
