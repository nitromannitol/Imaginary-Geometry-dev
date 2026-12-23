import IGBlueprint.Lib.N39_2FinPtRad
import IGBlueprint.Lib.N39_2FinPtRay
import IGBlueprint.Lib.N39_2FinDefs
import IGBlueprint.Lib.N28_4FinFresh

/-!
# The one-point estimate for the whole-plane ray at two

`near_law`: the ray from `0` comes within `δ` of `y` with probability at most `C (20 δ / ‖y‖) ^ (3/4)`. The past up to the
capacity time `log (‖y‖ / 5)` stays away from `y`; the continuation is a radial ray in the reciprocal chart, where a visit
makes the conformal radius drop. `pointStep_of`: `RadStep` gives `PointStep`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N39_2Fin
open IGBlueprint IGBlueprint.Lib RadSew N23_1Fin N23_1 N28_1Fin N28_4Fin
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The Borel form of a visit of the continuation to the open set `O`. -/
def visit (F : CutRecord × ℂ → Sph) (O : Set Sph) : Set (CutRecord × Angle) :=
  ⋃ u : ℚ, {b | F (b.1, N20_1T.tipM (u : ℝ).toNNReal b.2) ∈ O}

theorem measurableSet_visit {F : CutRecord × ℂ → Sph} (hF : Measurable F) {O : Set Sph} (hO : IsOpen O) :
    MeasurableSet (visit F O) :=
  MeasurableSet.iUnion fun _ => (hF.comp (measurable_fst.prodMk ((N20_1T.measurable_tipM _).comp measurable_snd)))
    hO.measurableSet

theorem tip_read {W : Angle} (hA : AllGen W) (t : ℝ≥0) : N20_1T.tipM t W = radialTip W t :=
  N20_1T.tipM_eq hA.cont (hA.gen0 t)

/-- The radial law of a start with one mark of weight zero. -/
theorem one_zero (w x : ℝ) : ∀ i, (CircleWord.one w (w + x) 0).ρ i = 0 := fun i => by
  obtain ⟨n, hn⟩ := i
  have : n = 0 := by simpa [CircleWord.one] using hn
  subst this
  rfl

theorem near_law {C : ℝ}
    (hC : ∀ (w : ℂ) (ε : ℝ), 4 / 29 < ‖w‖ → ‖w‖ < 1 → 0 < ε → ε ≤ 1 / 2 →
      radial 2 0 ⟨0, []⟩ {r | Drop w ε r.W} ≤ ENNReal.ofReal (C * ε ^ (3 / 4 : ℝ)))
    {P : Measure PlaneRay} (hP : PlaneLaw 2 0 0 P) {y : ℂ} (hy : y ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδy : δ ≤ ‖y‖ / 40) :
    P {a | ∃ t, ‖a.η t - y‖ < δ} ≤ ENNReal.ofReal (C * (20 * δ / ‖y‖) ^ (3 / 4 : ℝ)) := by
  have := hP.1
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  let s : ℝ := Real.log (‖y‖ / 5)
  have hs : ‖y‖ = 5 * Real.exp s := by rw [Real.exp_log (by positivity)]; ring
  have hav : avoid 2 ≤ 0 := by unfold avoid; norm_num
  obtain ⟨F, hF, hread⟩ := exists_record_chart s
  let O : Set Sph := pt '' ball y δ
  have hO : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  let S := visit F O
  have hS : MeasurableSet S := measurableSet_visit hF hO
  let R : PlaneRay → CutRecord := fun a => a.record 0 s
  have hG : Given P R (fun a => a.inward s) (fun b => radial 2 (-0) b.2.2) := (hP.2.2 s).2.2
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
    show F (a.record 0 s, N20_1T.tipM (u : ℝ).toNNReal (a.inward s).W) ∈ O
    rw [tip_read hA, hread a hg 0 _ (tip_closure hg s _)]
    exact hu
  -- the bound for almost every past
  have h2 : ∀ᵐ a ∂P, radial 2 (-0) (R a).2.2 (Prod.mk (R a) ⁻¹' S') ≤
      ENNReal.ofReal (C * (20 * δ / ‖y‖) ^ (3 / 4 : ℝ)) := by
    filter_upwards [hP.2.1, ae_cond_dom (by norm_num) (by norm_num) (by norm_num) hav hP s] with a ha hdom
    have hg := ha.1
    have hK := N74_1Ray.zero_mem_trace a s
    have hf := (N24_5Ray.atTip_of_generated hg s).1
    obtain ⟨w, hw1, hw, hwp, hwy, hR⟩ := exists_mark hf hK hs
    have hSa : MeasurableSet (Prod.mk (R a) ⁻¹' S) := measurable_prodMk_left hS
    have h3 : Prod.mk (R a) ⁻¹' S' = Radial.W ⁻¹' (Prod.mk (R a) ⁻¹' S) := rfl
    rw [h3, cond_eq (by norm_num) hg s hSa]
    have hx := gap_mem hg s
    refine le_trans (measure_mono_ae ?_) (drop_bound hC (one_zero (a.w s) (a.v s + 2 * π - a.w s))
      (h := by rw [neg_zero]; exact OneUnique.radialLaw_radial (by norm_num) hx) hw hw1 (by positivity) (by
        rw [div_le_iff₀ hy0]; linarith))
    filter_upwards [hdom] with r hr hv
    obtain ⟨hA, hd⟩ := hr
    obtain ⟨u, hu⟩ := mem_iUnion.1 hv
    have h4 : F (a.record 0 s, N20_1T.tipM (u : ℝ).toNNReal r.W) ∈ O := hu
    rw [tip_read hA, hread a hg 0 _ (RadSew.tip_mem_closure hA.cont (hA.gen0 _))] at h4
    exact hit_drop hf hK hy hA.cont hA.gen0 hA.tip0 hd hw1 hwp hwy hR hδy h4
  refine h1.trans ?_
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hm : AEMeasurable (fun a => (R a, a.inward s)) P := hG.1.prodMk hG.2.1
  rw [← Measure.map_apply_of_aemeasurable hm hS', hlaw, Measure.compProd_apply hS',
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hS').aemeasurable hG.1]
  calc ∫⁻ a, κ (R a) (Prod.mk (R a) ⁻¹' S') ∂P
      ≤ ∫⁻ _, ENNReal.ofReal (C * (20 * δ / ‖y‖) ^ (3 / 4 : ℝ)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_of_ae_map hG.1 hκK, h2] with a h3 h4
        rw [h3]
        exact h4
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- The law of the ray read from the field. -/
theorem law_ray {F : WPField (sd 2).r → PlaneRay} (hF : PlaneVersion (sd 2) F) (φ : ℝ) (z : ℂ) :
    (plaw (sd 2)).map (ray F φ z) = (sd 2).rayLaw := by
  have hp : (sd 2).good := good ⟨by norm_num, by norm_num⟩
  have h1 : ray F φ z = F ∘ nf (sd 2).r z (φ * (sd 2).σ) := rfl
  rw [h1, ← Measure.map_map hF.1 (measurable_nf _ _ _), law_nf hp, ← N24_5.Closed.map_fst_entrance hp,
    ← graph_entrance hp hF,
    Measure.map_map measurable_fst (show Measurable fun y => (F y, y) from hF.1.prodMk measurable_id)]
  rfl

/-- **The one-point estimate.** -/
theorem pointStep_of (h : RadStep) : PointStep := by
  obtain ⟨C, hC0, hC⟩ := h
  have hp : (sd 2).good := good ⟨by norm_num, by norm_num⟩
  have hP : PlaneLaw 2 0 0 (sd 2).rayLaw := by
    have h1 := N24_5.planeLaw_rayLaw hp
    have h2 : (sd 2).ρ = 0 := by simp [sd, Seed.flow]
    have h3 : (sd 2).μ = 0 := by simp [sd, Seed.flow, Seed.μ]
    rw [h2, h3] at h1
    exact h1
  intro F hF φ
  let c : ℝ := max C 1 * 40 ^ (3 / 4 : ℝ)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun z y t hyz ht => ?_⟩
  have hd : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
  have hr : 0 < t / ‖y - z‖ := div_pos ht hd
  have h40 : (40 * (t / ‖y - z‖)) ^ (3 / 4 : ℝ) = 40 ^ (3 / 4 : ℝ) * (t / ‖y - z‖) ^ (3 / 4 : ℝ) :=
    Real.mul_rpow (by norm_num) hr.le
  rcases le_or_gt t (‖y - z‖ / 40) with h1 | h1
  · have hm : AEMeasurable (ray F φ z) (plaw (sd 2)) := (hF.1.comp (measurable_nf _ _ _)).aemeasurable
    have h2 : {g | ∃ s, ‖ln F φ z g s - y‖ < t} = ray F φ z ⁻¹' {a | ∃ s, ‖a.η s - (y - z)‖ < t} := by
      ext g
      simp only [mem_ofPred_eq, mem_preimage, ln, pos]
      refine exists_congr fun s => ?_
      rw [show (ray F φ z g).η s + z - y = (ray F φ z g).η s - (y - z) by ring]
    rw [h2]
    refine (Measure.le_map_apply hm _).trans ?_
    rw [law_ray hF]
    refine (near_law hC hP (sub_ne_zero.2 hyz) ht h1).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [c]
    rw [mul_assoc, ← h40]
    refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) (by positivity) (by positivity)
    rw [mul_div_assoc]
    linarith
  · have := isProb_plaw hp
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [c]
    rw [mul_assoc, ← h40]
    have h2 : 1 ≤ 40 * (t / ‖y - z‖) := by
      rw [← mul_div_assoc, le_div_iff₀ hd]
      linarith
    have h3 := Real.one_le_rpow h2 (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    nlinarith [le_max_right C 1]

end IGBlueprint.Lib.N39_2Fin
