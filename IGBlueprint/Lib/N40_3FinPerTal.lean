import IGBlueprint.Lib.N28_2P3HlpTail

/-!
# Node 40.3: the opened tail of a random ray is measurable

`tail_meas`: `N28_2P3.aemeas_tail` for a random ray and random times on any probability space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N28_2P3 IGBlueprint.Lib.N22_1Fin

namespace IGBlueprint.Lib.N40_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **The opened tail is a random curve.** -/
theorem tail_meas {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} {b : Ω → PlaneRay} (hb : AEMeasurable b J)
    (hg : ∀ᵐ x ∂J, b x ∈ Good) {τ E : Ω → ℝ} (hτ : AEMeasurable τ J) (hE : AEMeasurable E J)
    (hle : ∀ᵐ x ∂J, τ x ≤ E x) (hgeo : ∀ᵐ x ∂J, (b x).geometricTo (E x)) {r : ℝ} (s : Side) (ρ : ℝ) :
    AEMeasurable (fun x => tail (opn ρ r s (b x) (τ x)) (b x) (τ x) (E x)) J := by
  classical
  have hI : AEMeasurable (fun x => (b x).inward (τ x)) J := by
    let b' : Ω → PlaneRay := fun x => N20_0.planeContinuous (hb.mk b x)
    have h1 : Measurable fun x => (b' x).inward (hτ.mk τ x) :=
      N20_0.measurable_inward_of_cont (N20_0.measurable_planeContinuous.comp hb.measurable_mk)
        (fun x => N20_0.planeContinuous_cont _) hτ.measurable_mk
    refine h1.aemeasurable.congr ?_
    filter_upwards [hb.ae_eq_mk, hτ.ae_eq_mk, hg] with x a1 a2 a3
    show (N20_0.planeContinuous (hb.mk b x)).inward _ = _
    rw [← a1, ← a2, N20_0.planeContinuous, if_pos (show b x ∈ N20_0.planeCont from ⟨⟨a3.1, a3.2.1⟩, a3.2.2⟩)]
  have hle' : ∀ᵐ x ∂J, ∀ u : unitInterval, τ x + ((((E x - τ x) * u).toNNReal : ℝ≥0) : ℝ) ≤ E x := by
    filter_upwards [hle] with x hx u
    rw [Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 hx) u.2.1)]
    nlinarith [u.2.2, sub_nonneg.2 hx]
  have h1 : ∀ u : unitInterval, AEMeasurable (fun x => ((b x).inward (τ x)).tip ((E x - τ x) * u).toNNReal) J := fun u => by
    refine aemeas_tip hI ((hE.sub hτ).mul_const _).real_toNNReal ?_
    filter_upwards [hg, hgeo, hle, hle'] with x a1 a2 hx' hl
    obtain ⟨-, -, h3, h4⟩ := a2.2.2.2 _ hx'
    have h5 : ∀ v ≤ ((E x - τ x) * u).toNNReal, τ x + ((v : ℝ≥0) : ℝ) ≤ E x := fun v hv =>
      (add_le_add_right (NNReal.coe_le_coe.2 hv) _).trans (hl u)
    exact ⟨continuous_const.sub ((a1.1.comp (continuous_const.add NNReal.continuous_coe)).sub
      continuous_const), h3.mono h5, fun v hv => (h4 v (h5 v hv)).1⟩
  refine aemeas_curve (E := fun (t : ℝ) (x : Ω) => sinv (opn ρ r s (b x) (τ x))
    (((b x).inward (τ x)).tip ((E x - τ x) * t).toNNReal)) (fun u => ?_) ?_
  · have h4 : (fun x : Ω => sinv (opn ρ r s (b x) (τ x)) (((b x).inward (τ x)).tip ((E x - τ x) * u).toNNReal)) =
        fun x => sr (seat r) (cis (((b x).inward (τ x)).W 0), ((b x).inward (τ x)).tip ((E x - τ x) * u).toNNReal) := by
      funext x
      have h5 := N24_3Fin.cis_inward (b x) (τ x) 0
      rw [NNReal.coe_zero, add_zero] at h5
      rw [h5]; rfl
    rw [h4]
    exact (meas_sr _).comp_aemeasurable ((meas_root.comp_aemeasurable hI).prodMk (h1 u))
  · filter_upwards [hgeo, hle, hle'] with x a2 hx' hl
    refine (continuous_sinv (o := opn ρ r s (b x) (τ x)) one_pos).comp
      ((a2.2.2.2 _ hx').2.2.1.comp_continuous ?_ hl)
    exact continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)

end IGBlueprint.Lib.N40_3Fin
