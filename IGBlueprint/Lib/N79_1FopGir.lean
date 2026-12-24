import IGBlueprint.Lib.N6_1Gir
import IGBlueprint.Lib.N6_1Prog

/-!
# Node 79.1, `PathMoveStep`: the change of the noise by a progressive drift, cut at an energy level

`exists_noise`: `B + ∫ θ` is a Brownian motion under an equivalent measure, where `θ` is the given drift up to the time at which its energy is `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Fop

open IGBlueprint IGBlueprint.Lib.N6_1 InteractingSLE InteractingSLE.Girsanov

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- The noise `B + I` under the equivalent measure `Q`. -/
structure Noise (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (Q : Measure Ω) (I : ℝ≥0 → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure Q
  le : Q ≪ P
  ge : P ≪ Q
  bm : IsFilteredBrownianReal F (fun t ω => B t ω + I t ω) Q
  cont : ∀ ω, Continuous (I · ω)
  zero : ∀ ω, I 0 ω = 0
  meas : ∀ t, Measurable[F t] (I t)

theorem noise_of {θ : ℝ≥0 → Ω → ℝ} {c : ℝ} (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hth : IsStronglyProgressive F θ)
    (hreg : IsRiemannRegular P θ) (hint : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t)
    (hE : ∀ ω t, quadInt θ t ω ≤ c) : ∃ Q, Noise P F B Q (drift θ) := by
  obtain ⟨Z, hZm, -, -, -, -, -, hZp, hB'⟩ := girsanov_energy hB (ae_of_all _ hBc) hth hreg hint hE
  refine ⟨weight P Z, hB'.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure, withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' hZm.ennreal_ofReal.aemeasurable (hZp.mono fun ω hω => (ENNReal.ofReal_pos.2 hω).ne'), hB',
    continuous_drift hth hint, fun ω => by simp [drift], fun t => ?_⟩
  have h1 : drift θ t = fun ω => girsanovProcess B θ t ω - B t ω := funext fun ω => (add_sub_cancel_left (B t ω) (drift θ t ω)).symm
  rw [h1]
  exact (hB'.2.1 t).sub (hB.2.1 t)

/-- **The change of the noise by a cut drift.** -/
theorem exists_noise {θ : ℝ≥0 → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hth : IsStronglyProgressive F θ) (hm : ∀ ω, Measurable fun u : ℝ => θ u.toNNReal ω)
    (hcont : ∀ ω, ∀ᵐ u : ℝ, 0 < u → ContinuousAt (fun s => θ s ω) u.toNNReal) : ∃ Q, Noise P F B Q (drift (eCut c univ θ)) :=
  noise_of (c := c) hB hBc (isStronglyProgressive_eCut c MeasurableSet.univ hth) (isRiemannRegular_eCut (ae_of_all _ hcont))
    (intervalIntegrable_eCut hm) (quadInt_eCut_le hm hc)

end IGBlueprint.Lib.N79_1Fop
