import IGBlueprint.External.MillerSheffieldIG1
import InteractingSLE.Spec.Supplement.CounterflowSeedGerm
import InteractingSLE.Spec.Supplement.GW0
import InteractingSLE.Spec.Wire.Thm1415Current14
import InteractingSLE.Spec.AuditFix.BoundaryContactInputs

/-!
# Node 15.1: the opening argument in the components between the walks

* `ae_noReturn_twoSeed`: for `K > 4`, an integrated `SLE_K(K/2 − 4; K/2 − 4)` evolution with its two
  seeds at the start has infinite lifetime, and its trace never returns to its start (Leo's
  two-seed no-return, from the closed Theorem 1.3 and GW0).
* `ae_component_noReturn`: from Proposition 7.30 of IG I (External `prop_7_30`): almost surely, given
  the boundaries, the relative traversal of every component between them never returns to its
  start, the entry of the component (in the chart `R` of the component chart, the start is `0`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open InteractingSLE

/-- **The relative opening argument**: for `K > 4`, the two-seed evolution with both weights
`K/2 − 4` lives forever and its trace never returns to its start. -/
theorem ae_noReturn_twoSeed {K : ℝ} (hK : 4 < K) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {ν : Measure Ω} [IsProbabilityMeasure ν] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution K (fun _ => 0) (fun _ => 0) (fun _ => K / 2 - 4)
      (fun _ => K / 2 - 4) ν 𝓕 W VL VR B ζ) :
    (∀ᵐ ω ∂ν, ζ ω = ⊤) ∧
      ∀ᵐ ω ∂ν, ∀ γ : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) ⊤ γ →
        ∀ t : ℝ≥0, 0 < t → γ t ≠ 0 := by
  have hw : -2 < K / 2 - 4 := by linarith
  have hord : IsOrderedForceWord (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) :=
    LP.isOrderedForceWord_twoSeed
  have hζ : ∀ᵐ ω ∂ν, ζ ω = ⊤ := by
    refine Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hord (fun j _ => ?_) (fun j _ => ?_) hE
    · have hj : (Finset.univ.filter fun i : Fin 1 => i ≤ j) = Finset.univ := by
        ext i; simp [Subsingleton.elim i j]
      simpa [hj] using hw
    · have hj : (Finset.univ.filter fun i : Fin 1 => i ≤ j) = Finset.univ := by
        ext i; simp [Subsingleton.elim i j]
      simpa [hj] using hw
  have hc : LP.TwoSeedComplete.{0} K := fun rL rR _ _ =>
    Wire.completeForceWord_of_theorem13 AuditFix.ContactInputs.theorem13 (by linarith) _ _
      LP.isOrderedForceWord_twoSeed
  exact ⟨hζ, CfNoReturn.ae_trace_ne_zero_of_twoSeedComplete hK hc hord hE hζ
    (k := 0) rfl (l := 0) rfl⟩

/-- **The relative traversals do not return to their entries**, given the boundaries, from IG I
Proposition 7.30 (External): in the setting of `prop_7_30` with `K = κ'`, almost surely, for every
choice of component charts there are relative drivers of the traversals of the components between
the boundaries which, under the conditional law, live forever and whose traces never return to
their start. -/
theorem ae_component_noReturn (K : ℝ) (hK : 4 < K) {nL nR : ℕ} (xL : Fin nL → ℝ)
    (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (hρL : ∀ j : ℕ, 1 ≤ j → j ≤ nL → K / 2 - 4 < ∑ i : Fin nL with i.val < j, ρL i)
    (hρR : ∀ j : ℕ, 1 ≤ j → j ≤ nR → K / 2 - 4 < ∑ i : Fin nR with i.val < j, ρR i)
    (hxL : StrictAnti xL) (hxL0 : ∀ i, xL i ≤ 0) (hxR : StrictMono xR) (hxR0 : ∀ i, 0 ≤ xR i)
    {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (hW : IsIntegratedSLEEvolution K xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hmeas : ∀ U : Set ℂ, IsOpen U →
      MeasurableSet {ω | (frontier (leftSideOf (counterflowCompletedRange (fun t => W t ω))) ∩
        counterflowCompletedRange (fun t => W t ω) ∩ U).Nonempty} ∧
      MeasurableSet {ω | (frontier (rightSideOf (counterflowCompletedRange (fun t => W t ω))) ∩
        counterflowCompletedRange (fun t => W t ω) ∩ U).Nonempty}) :
    let K' : Ω → Set ℂ := fun ω => counterflowCompletedRange (fun t => W t ω)
    let ηL : Ω → Set ℂ := fun ω => frontier (leftSideOf (K' ω)) ∩ K' ω
    let ηR : Ω → Set ℂ := fun ω => frontier (rightSideOf (K' ω)) ∩ K' ω
    ∀ᵐ ω₀ ∂P,
      let ν := condExpKernel P (MeasurableSpace.generateFrom
        {A | ∃ U : Set ℂ, IsOpen U ∧
          (A = {ω | (ηL ω ∩ U).Nonempty} ∨ A = {ω | (ηR ω ∩ U).Nonempty})}) ω₀
      ∀ cs : Set ℂ → Chart,
        (∀ C ∈ betweenComponents (ηR ω₀) (ηL ω₀), IsComponentChart (ηR ω₀) (ηL ω₀) C (cs C)) →
        ∃ WC : Set ℂ → ℝ≥0 → Ω → ℝ,
          ∀ C ∈ betweenComponents (ηR ω₀) (ηL ω₀),
            ∀ᵐ ω ∂ν, IsComponentTraversal (cs C).2.1 (fun t => W t ω) (fun t => WC C t ω) ∧
              ∀ γ : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => WC C t ω) ⊤ γ →
                ∀ t : ℝ≥0, 0 < t → γ t ≠ 0 := by
  intro K' ηL ηR
  filter_upwards [IGBlueprint.External.MillerSheffieldIG1.prop_7_30 K hK xL xR ρL ρR hρL hρR hxL hxL0
    hxR hxR0 P 𝓕 W VL VR B ζ hW hmeas] with ω₀ h ν cs hcs
  obtain ⟨𝓕C, WC, VLC, VRC, BC, ζC, hC, -⟩ := h cs hcs
  refine ⟨WC, fun C hCm => ?_⟩
  obtain ⟨hE, htr⟩ := hC C hCm
  filter_upwards [htr, (ae_noReturn_twoSeed hK hE).2] with ω h1 h2
  exact ⟨h1, h2⟩

end IGBlueprint.Lib.N15_1
