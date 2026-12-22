import IGBlueprint.Lib.N26_3_PhaseCost
import IGBlueprint.Lib.N30_2KnownMean
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N21_3Char
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! 26.3: a phase with a known conditional mean and small conditional variance is nearly a reading. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

def Cost {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (Z : Ω → X) (Y : Ω → ℂ) (d : ℝ) : Prop :=
  ∃ g : X → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
    (∫ ω, ‖Y ω - g (Z ω)‖ ∂P) ≤ d

theorem mean_cost {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} {Y : Ω → ℂ}
    {m v : Ω → ℝ} {d : ℝ} (hz : AEMeasurable Z P) (hy : AEMeasurable Y P)
    (hu : ∀ᵐ x ∂P, ‖Y x‖ = 1) (hd : 0 ≤ d) (hv : ∀ᵐ x ∂P, v x ≤ d^2)
    (hm : ∀ q : ℚ, Known P (readSigma P Z) {x | m x < (q : ℝ)})
    (hc : condExp (readSigma P Z) P Y =ᵐ[P] fun x => charGaussian (m x) (v x)) :
    Cost P Z Y d := by
  have hcuts : ∀ q : ℚ, Known P (observed Z) {x | m x < (q : ℝ)} := by
    intro q
    obtain ⟨B, hB, hAB⟩ := hm q
    obtain ⟨B', hB', hBB'⟩ := N21_3.known_of_readSigma P Z hB
    refine ⟨B', hB', ?_⟩
    filter_upwards [hAB, hBB'] with x h1 h2
    exact h1.trans h2
  obtain ⟨g', hg', he⟩ := N30_2KnownMean.exists_measurable_of_known_cuts (G := observed Z) hcuts
  have hg'' : Measurable[MeasurableSpace.comap Z inferInstance] g' := hg'
  obtain ⟨g, hg, hgg⟩ := hg''.exists_eq_measurable_comp
  have hmg : ∀ᵐ x ∂P, m x = g (Z x) := he.mono fun x hx => by rw [hx, hgg]; rfl
  have hcis : Measurable cis := by unfold cis; fun_prop
  have hnorm : ∀ y : ℝ, ‖cis y‖ = 1 := fun y => by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I y
  refine ⟨fun y => cis (g y), hcis.comp hg, fun y => (hnorm _).le, ?_⟩
  have hZ' := hz.measurable_mk
  have hmeas : Measurable[readSigma P Z] (fun x => g (hz.mk Z x)) := by
    intro s hs
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨(hg.comp hZ') hs, (fun x => g (Z x)) ⁻¹' s, ⟨g ⁻¹' s, hg hs, rfl⟩, ?_⟩
    filter_upwards [hz.ae_eq_mk] with x hx
    show g (hz.mk Z x) ∈ s ↔ g (Z x) ∈ s
    rw [hx]
  have hV : AEStronglyMeasurable[readSigma P Z] (fun x => cis (g (Z x))) P := by
    refine ⟨fun x => cis (g (hz.mk Z x)), (hcis.comp hmeas).stronglyMeasurable, ?_⟩
    filter_upwards [hz.ae_eq_mk] with x hx
    rw [hx]
  refine phase_cost (P := P) (Y := Y) (V := fun x => cis (g (Z x))) (v := v) (d := d) hy hu
    (ae_of_all _ fun x => hnorm _) hd hv (readSigma P Z) (N21_3.readSigma_le P Z) hV ?_
  refine hc.trans ?_
  filter_upwards [hmg] with x hx
  show charGaussian (m x) (v x) = Real.exp (-(v x) / 2) • cis (g (Z x))
  unfold charGaussian cis
  rw [hx, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N26_3
