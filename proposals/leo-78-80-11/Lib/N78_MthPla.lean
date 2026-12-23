import IGBlueprint.Lib.N78_MthVis
import IGBlueprint.Lib.N78_MthAre
import IGBlueprint.Lib.N39_2FinPt
import Mathlib.Analysis.Complex.Schwarz

/-!
# Node 78.1, thin seed lines: from the radial to the whole-plane estimate

`planeOne_of : RadOneStep → PlaneOneStep`. The proof is that of `N39_2Fin.near_law`, with the visit lemma `visit_drop`: for `q > 8/3` the ray touches
its past and may cut the point off.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mth
open IGBlueprint IGBlueprint.Lib RadSew N23_1Fin N23_1 N28_1Fin N28_4Fin N39_2Fin
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

open N74_1Ray in
/-- The mark is not close to the circle. -/
theorem mark_le {K : Set ℂ} {s : ℝ} {f : SphereMap} (hf : reciprocalDisk K s f) (hK : (0 : ℂ) ∈ K) {y w : ℂ} (hy : ‖y‖ = 5 * Real.exp s) (hw1 : ‖w‖ < 1)
    (hwy : recip f w = y⁻¹) : ‖w‖ ≤ 4 / 5 := by
  have hy0 : 0 < ‖y‖ := by rw [hy]; positivity
  have hd : DifferentiableOn ℂ (recip f) (ball 0 1) := differentiableOn_recip hf hK
  have hi : InjOn (recip f) (ball 0 1) := injOn_recip hf hK
  have hq := KoebeAreaBound.ball_subset_image_quarter hd hi
  have he : Real.exp (-s) = 5 / ‖y‖ := by
    rw [hy, Real.exp_neg, eq_div_iff (by positivity)]
    field_simp
  rw [recip_zero hf, recip_deriv hf, he] at hq
  let k := Function.invFunOn (recip f) (ball 0 1)
  have hk : DifferentiableOn ℂ k (recip f '' ball 0 1) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hd hi fun z hz => hi.leftInvOn_invFunOn hz
  have hk0 : k 0 = 0 := by
    have := hi.leftInvOn_invFunOn (mem_ball_self (x := (0 : ℂ)) one_pos)
    rwa [recip_zero hf] at this
  have hkw : k y⁻¹ = w := by rw [← hwy]; exact hi.leftInvOn_invFunOn (mem_ball_zero_iff.2 hw1)
  have h1 : y⁻¹ ∈ ball (0 : ℂ) (5 / ‖y‖ / 4) := by
    rw [mem_ball_zero_iff, norm_inv, inv_eq_one_div, div_div, div_lt_div_iff₀ hy0 (by positivity)]
    linarith
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1) (hk.mono hq) (fun v hv => by
    rw [hk0]; exact ball_subset_closedBall (Function.invFunOn_mem (hq hv))) h1
  rw [hk0, hkw, dist_zero_right, dist_zero_right, norm_inv] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp

theorem near_law' {q C α : ℝ} (hq : flowing q)
    (hC : ∀ v x : ℝ, x ∈ Icc (0 : ℝ) (2 * π) → ∀ (w : ℂ) (ε : ℝ), 4 / 29 < ‖w‖ → ‖w‖ ≤ 4 / 5 → 0 < ε → ε ≤ 1 / 2 →
      OneRadial q (2 - q) 0 v x {r | Drop w ε r.W} ≤ ENNReal.ofReal (C * ε ^ α))
    {P : Measure PlaneRay} (hP : PlaneLaw q (2 - q) 0 P) {y : ℂ} (hy : y ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδy : δ ≤ ‖y‖ / 40) :
    P {a | ∃ t, ‖a.η t - y‖ < δ} ≤ ENNReal.ofReal (C * (20 * δ / ‖y‖) ^ α) := by
  have := hP.1
  have hρ : -2 < 2 - q := by linarith [hq.2]
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  let s : ℝ := Real.log (‖y‖ / 5)
  have hs : ‖y‖ = 5 * Real.exp s := by rw [Real.exp_log (by positivity)]; ring
  obtain ⟨F, hF, hread⟩ := exists_record_chart s
  let O : Set Sph := pt '' ball y δ
  have hO : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  let S := visit F O
  have hS : MeasurableSet S := measurableSet_visit hF hO
  let R : PlaneRay → CutRecord := fun a => a.record (2 - q) s
  have hG : Given P R (fun a => a.inward s) (fun b => radial q (-0) b.2.2) := (hP.2.2 s).2.2
  let S' : Set (CutRecord × Radial) := (fun b => (b.1, b.2.W)) ⁻¹' S
  have hS' : MeasurableSet S' := (measurable_fst.prodMk (N20_1R.measurable_W.comp measurable_snd)) hS
  -- the visit is seen by the continuation
  have h1 : P {a | ∃ t, ‖a.η t - y‖ < δ} ≤ P ((fun a => (R a, a.inward s)) ⁻¹' S') := by
    refine measure_mono_ae ?_
    filter_upwards [hP.2.1] with a ha
    rintro ⟨t, ht⟩
    have hg := ha.1
    have hA := inward_allGen hg s
    have hst : s ≤ t := by
      by_contra hn
      have h2 : pt (a.η t) ∉ a.domain s := fun hm => connectedComponentIn_subset _ _ hm
        (mem_image_of_mem pt (mem_insert_of_mem _ ⟨t, mem_Iic.2 (not_le.1 hn).le, rfl⟩))
      have h3 := (KoebeAreaBound.generated_exterior_estimates hg s).1 _ h2
      have h4 := norm_sub_norm_le y (a.η t)
      rw [norm_sub_rev] at h4
      linarith
    let f : ℝ≥0 → Sph := fun v => a.inv s (pt (radialTip (a.inward s).W v))
    have hf : ∀ v : ℝ≥0, f v = pt (a.η (s + v)) := fun v => (step_at hg s v).2.1
    have hfc : Continuous f := by
      have h2 : f = fun v : ℝ≥0 => pt (a.η (s + v)) := funext hf
      rw [h2]
      exact OnePoint.continuous_coe.comp ((N24_5Ray.continuous_eta hg).comp
        (continuous_const.add NNReal.continuous_coe))
    have h5 : (t - s).toNNReal ∈ f ⁻¹' O := by
      refine ⟨a.η t, by rwa [mem_ball, dist_eq_norm], ?_⟩
      rw [hf, Real.coe_toNNReal _ (by linarith), add_sub_cancel]
    obtain ⟨u, hu⟩ : ∃ u : ℚ, (u : ℝ).toNNReal ∈ f ⁻¹' O := by
      have h6 : IsOpen ((fun x : ℝ => x.toNNReal) ⁻¹' (f ⁻¹' O)) := (hO.preimage hfc).preimage continuous_real_toNNReal
      exact Rat.denseRange_cast.exists_mem_open h6 ⟨t - s, h5⟩
    refine mem_iUnion.2 ⟨u, ?_⟩
    show F (a.record (2 - q) s, N20_1T.tipM (u : ℝ).toNNReal (a.inward s).W) ∈ O
    rw [tip_read hA, hread a hg (2 - q) _ (tip_closure hg s _)]
    exact hu
  -- the bound for almost every past
  have h2 : ∀ᵐ a ∂P, radial q (-0) (R a).2.2 (Prod.mk (R a) ⁻¹' S') ≤ ENNReal.ofReal (C * (20 * δ / ‖y‖) ^ α) := by
    filter_upwards [hP.2.1] with a ha
    have hg := ha.1
    have hK := N74_1Ray.zero_mem_trace a s
    have hf := (N24_5Ray.atTip_of_generated hg s).1
    obtain ⟨w, hw1, hw, hwp, hwy, hR⟩ := exists_mark hf hK hs
    have hSa : MeasurableSet (Prod.mk (R a) ⁻¹' S) := measurable_prodMk_left hS
    have h3 : Prod.mk (R a) ⁻¹' S' = Radial.W ⁻¹' (Prod.mk (R a) ⁻¹' S) := rfl
    rw [h3, cond_eq hρ hg s hSa]
    have hx := gap_mem hg s
    refine le_trans (measure_mono_ae ?_) (by
      have := hC (a.w s) _ hx w (20 * δ / ‖y‖) hw (mark_le hf hK hs hw1 hwy) (by positivity) (by rw [div_le_iff₀ hy0]; linarith)
      rwa [← neg_zero] at this)
    filter_upwards [ae_allGen (μ := -0) (w := a.w s) hq.1 hρ hx] with r hA hv
    obtain ⟨u, hu⟩ := mem_iUnion.1 hv
    have h4 : F (a.record (2 - q) s, N20_1T.tipM (u : ℝ).toNNReal r.W) ∈ O := hu
    rw [tip_read hA, hread a hg (2 - q) _ (RadSew.tip_mem_closure hA.cont (hA.gen0 _))] at h4
    exact visit_drop hf hK hs hA hw1 hwy hR hδy h4
  refine h1.trans ?_
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hm : AEMeasurable (fun a => (R a, a.inward s)) P := hG.1.prodMk hG.2.1
  rw [← Measure.map_apply_of_aemeasurable hm hS', hlaw, Measure.compProd_apply hS',
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hS').aemeasurable hG.1]
  calc ∫⁻ a, κ (R a) (Prod.mk (R a) ⁻¹' S') ∂P
      ≤ ∫⁻ _, ENNReal.ofReal (C * (20 * δ / ‖y‖) ^ α) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_of_ae_map hG.1 hκK, h2] with a h3 h4
        rw [h3]
        exact h4
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **The one-point estimate in the plane from the radial one.** -/
theorem planeOne_of (h : RadOneStep) : PlaneOneStep := by
  intro q hq
  obtain ⟨C, α, hC0, hα, hC⟩ := h q hq
  have hP : PlaneLaw q (2 - q) 0 (Seed.flow q 0 0).rayLaw := by
    have h1 := N24_5.planeLaw_rayLaw (good_flow hq)
    have h2 : (Seed.flow q 0 0).ρ = 2 - q := by simp [Seed.flow]
    have h3 : (Seed.flow q 0 0).μ = 0 := by simp [Seed.flow, Seed.μ]
    rw [h2, h3] at h1
    exact h1
  refine ⟨max C 1 * 40 ^ α, α, by positivity, hα, fun y δ hy hδ => ?_⟩
  have hd : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hr : 0 < δ / ‖y‖ := div_pos hδ hd
  have h40 : (40 * (δ / ‖y‖)) ^ α = 40 ^ α * (δ / ‖y‖) ^ α := Real.mul_rpow (by norm_num) hr.le
  rw [mul_assoc, ← h40]
  rcases le_or_gt δ (‖y‖ / 40) with h1 | h1
  · refine (near_law' hq hC hP hy hδ h1).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) ?_ hα.le) (by positivity) (by positivity)
    rw [mul_div_assoc]
    linarith
  · have := hP.1
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 1 ≤ 40 * (δ / ‖y‖) := by
      rw [← mul_div_assoc, le_div_iff₀ hd]
      linarith
    nlinarith [le_max_right C 1, Real.one_le_rpow h2 hα.le]

end IGBlueprint.Lib.N78_Mth
