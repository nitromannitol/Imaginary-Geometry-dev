import IGBlueprint.Lib.N75_0FinDefs
import IGBlueprint.Lib.N20_0EntranceLaw

/-! # Node 75.0, `DriftStep`: the equation of the center

The stationary ray is a measurable function of two independent Wiener paths and a uniform angle. `readNoise` recovers the two sided noise from the ray, and
its increments from a time `s` are a Brownian motion under the law of the ray. The equation for the center is then an identity for every ray. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N75_0Fin

open IGBlueprint IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

/-- The noise from time `s`, read from the ray. -/
def noise (q ρ μ s : ℝ) (t : ℝ≥0) (e : PlaneRay) : ℝ := readNoise q ρ μ e (s + t) - readNoise q ρ μ e s

/-- A Brownian motion on a factor stays Brownian for the image law of any process which agrees with it almost surely. -/
theorem brownian_transfer {Ω Ω' Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Λ] {Q : Measure Ω} {P : Measure Ω'}
    {R : Ω → Λ} (hR : Measurable R) {f : Ω → Ω'} (hf : MeasurePreserving f Q P) {B : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P)
    {W : ℝ≥0 → Λ → ℝ} (hW : ∀ t, Measurable (W t)) (h : ∀ᵐ x ∂Q, ∀ t, W t (R x) = B t (f x)) : IsPreBrownianReal W (Q.map R) where
  hasLaw I := by
    have hm : Measurable fun x : Λ => I.restrict (W · x) := Measurable.of_eval fun i => hW i
    refine ⟨hm.aemeasurable, ?_⟩
    have hb := hB.hasLaw I
    have hb' : AEMeasurable (fun ω => I.restrict (B · ω)) (Q.map f) := by rw [hf.map_eq]; exact hb.aemeasurable
    rw [Measure.map_map hm hR, ← hb.map_eq, ← hf.map_eq, AEMeasurable.map_map_of_aemeasurable hb' hf.measurable.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [h] with x hx
    funext i
    exact hx i

theorem driftStep : DriftStep := by
  intro q ρ μ hq hρ s
  have hq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hn : ρ + 2 ≠ 0 := by linarith
  have hm : ∀ t, Measurable (noise q ρ μ s t) := fun t => (measurable_readNoise q ρ μ _).sub (measurable_readNoise q ρ μ _)
  refine ⟨noise q ρ μ s, hm, ⟨?_, ?_⟩, fun e t => ?_⟩
  · obtain ⟨W, hWp, hB, hW₀⟩ := exists_wiener
    have : IsProbabilityMeasure W := hWp
    have : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
    obtain ⟨R, hRm, hc, he, -, hg⟩ := exists_entranceRay_version (μ := μ) hq hρ hB hW₀
    have hlaw : wpLaw q ρ μ = ((W.prod W).prod circleAngleLaw).map R :=
      planeLaw_unique hq hρ (N38_6Fin.wp_law' μ hq hρ) (entranceRay_planeLaw hq hρ hB hW₀ hRm hc he hg)
    rw [hlaw]
    refine brownian_transfer hRm (measurePreserving_fst (μ := W.prod W) (ν := circleAngleLaw))
      (isBrownianReal_entranceFuture (isBrownianReal_entranceIncrement hB.toIsPreBrownianReal) s).toIsPreBrownianReal hm ?_
    filter_upwards [he] with p hp t
    unfold noise entranceFuture
    rw [hp, readNoise_rawEntranceRay hq hρ, readNoise_rawEntranceRay hq hρ]
  · filter_upwards [(N38_6Fin.wp_law' μ hq hρ).2.1] with e he
    have hU := N24_5.continuous_U_of_generated he.1
    have hX := he.2.1
    unfold noise readNoise
    fun_prop
  · simp only [PlaneRay.reciprocalCenter, PlaneRay.reciprocalU, PlaneRay.reciprocalGap, noise, readNoise]
    field_simp
    ring

end IGBlueprint.Lib.N75_0Fin
