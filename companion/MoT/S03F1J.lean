import MoT.S03F1E
import MoT.S03F1H
import MoT.S03F1I

/-!
# F1, part J: the bridge to `LQGMetric`, existence
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (IsWholePlaneGFF IsNormalizedWPGFF circleAvg)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem pair_logCov (φ ψ : ℂ → ℝ) : pair kerC φ ψ = LQGMetric.logCov φ ψ := by
  unfold pair LQGMetric.logCov kerC
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)

theorem char_of_law {X : Ω → ℝ} (hX : AEMeasurable X P) {V : ℝ} (hV : 0 ≤ V)
    (h : P.map X = gaussianReal 0 V.toNNReal) : ∫ ω, cis (X ω) ∂P = charGaussian 0 V := by
  have h1 := charFun_gaussianReal (μ := 0) (v := V.toNNReal) 1
  rw [← h, charFun_apply_real, integral_map hX (by fun_prop)] at h1
  have e : (fun ω => cis (X ω)) = fun ω => Complex.exp (((1 : ℝ) : ℂ) * (X ω : ℂ) * Complex.I) := by
    funext ω; rw [cis_eq]; simp
  rw [e, h1, charGaussian_zero, Real.coe_toNNReal _ hV]
  congr 1; push_cast; ring

theorem free_plane_iff_aux {h : Ω → PlaneField} (hm : Measurable h) :
    IsFree ⊤ kerC P h ↔ IsWholePlaneGFF h P := by
  constructor
  · intro hh
    have H := isFree_iff_gau.1 hh
    have hK := ker_kerC ⊤
    exact ⟨hm, H.gaussian hK, fun φ => H.mean hK φ.2, fun φ ψ => by
      rw [← pair_logCov]; exact H.cov hK φ.2 ψ.2⟩
  · intro hh
    refine ⟨hh.gaussian.isProbabilityMeasure, hm.aemeasurable, fun φ hφ => ?_⟩
    have hG := hh.gaussian.hasGaussianLaw_eval ⟨φ, hφ⟩
    have h1 := hG.map_eq_gaussianReal
    have hv := hh.covariance_eq ⟨φ, hφ⟩ ⟨φ, hφ⟩
    rw [covariance_self hG.aemeasurable] at hv
    rw [hh.centered ⟨φ, hφ⟩, hv, ← pair_logCov] at h1
    refine char_of_law hG.aemeasurable ?_ h1
    rw [pair_logCov]
    exact hv ▸ variance_nonneg _ _

/-! ## Laws and existence -/

theorem IsFree.to_law {U : Window} {K : ℂ → ℂ → ℝ} {h : Ω → Fld U} (hh : IsFree U K P h) :
    IsFree U K (P.map h) id := by
  have := hh.prob
  refine ⟨inferInstance, aemeasurable_id, fun φ hφ => ?_⟩
  rw [← hh.char φ hφ]
  exact integral_map hh.meas (continuous_cis.measurable.comp (measurable_eval φ)).aestronglyMeasurable

theorem exists_free_aux {U : Window} {K : ℂ → ℂ → ℝ} (hM : Model U K) :
    ∃ P : Measure (Fld U), IsFree U K P id := by
  obtain ⟨Ω, _, P, h, _, hh⟩ := LQGMetric.GFFExist.exists_wholePlaneGFF
  have h1 := (free_plane_iff_aux hh.measurable).2 hh
  have h2 := free_even_aux h1
  cases hM
  · exact ⟨_, h1.to_law⟩
  · exact ⟨_, h2.to_law⟩
  · exact ⟨_, (free_half_disk_aux (a := Complex.I) (by simp) h2).to_law⟩

theorem free_pin_aux {U : Window} {K : ℂ → ℂ → ℝ} (hM : Flat U K) {σ : Measure ℂ} (hσ : IsPin U σ)
    {h : Ω → Fld U} (hh : IsFree U K P h) :
    (∃ ρ : ℕ → Test U, Averages K σ ρ) ∧
    ∃ X : Ω → ℝ, IsMean K P h σ X ∧ IsGauss U (pinKer K σ) P fun ω => shift (h ω) (-X ω) := by
  obtain ⟨ρ, hρ⟩ := exists_averages hM hσ
  exact ⟨⟨ρ, hρ⟩, pin_aux hM.model.ker (good_of_pin hM hσ) hh hρ⟩

theorem isGaussField_pin_aux {U : Window} {K : ℂ → ℂ → ℝ} (hM : Flat U K) {σ : Measure ℂ}
    (hσ : IsPin U σ) : IsGaussField U (pinKer K σ) (gaussField U (pinKer K σ)) := by
  obtain ⟨P, hP⟩ := exists_free_aux hM.model
  obtain ⟨-, X, -, hX⟩ := free_pin_aux hM hσ hP
  exact isGaussField_of_exists hX

/-! ## The unit circle -/

theorem averages_circBump : Averages kerC circ fun n => LQGMetric.CircleAvg.circBump n 0 1 := by
  refine ⟨fun n z => LQGMetric.CircleAvg.circBump_nonneg _ _ _ _,
    fun n => LQGMetric.CircleAvg.integral_circBump _ _ _, ⟨3, fun n z hz => ?_⟩, fun R => ?_⟩
  · refine LQGMetric.MarkovGerm.circBump_eq_zero fun h => ?_
    have h1 := Metric.cthickening_subset_of_subset _
      (Metric.sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1)) h
    rw [cthickening_closedBall (by positivity) zero_le_one, mem_closedBall_zero_iff] at h1
    have h2 := scale_le n
    linarith
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).eventually (gt_mem_nhds hε)] with n hn z _
    have h1 := LQGMetric.CircleAvg.abs_integral_bump_circLog_sub_le one_pos n 0 z
    have h2 : potT kerC (LQGMetric.CircleAvg.circBump n 0 1) z = _ :=
      LQGMetric.CircleAvg.logPot_circBump n 0 1 z
    have h3 : LQGMetric.CircleAvg.circLog 0 1 z = Real.posLog ‖z‖ := by
      rw [LQGMetric.CircleAvg.circLog_eq_log_max one_pos, zero_sub, norm_neg, posLog_eq]
    rw [Real.dist_eq, h2, pot_circ, ← h3]
    rw [div_one] at h1
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h1) hn
    congr 1; ring

/-- The average over the unit circle is `LQGMetric.circleAvg`. -/
theorem mean_circ_aux {h : Ω → PlaneField} (hm : Measurable h) (hh : IsFree ⊤ kerC P h) :
    IsMean kerC P h circ fun ω => circleAvg (h ω) 1 0 := by
  obtain ⟨-, X, hX, -⟩ := free_pin_aux .plane circ_isPin hh
  have hW := (free_plane_iff_aux hm).1 hh
  have hma : Measurable fun ω => circleAvg (h ω) 1 0 :=
    (LQGMetric.measurable_circleAvg_left 1 0).comp hm
  have h1 := hX.lim _ averages_circBump
  have hs : ∀ n, AEStronglyMeasurable
      (fun ω => h ω (LQGMetric.CircleAvg.circBump n 0 1) - X ω) P := fun n =>
    ((measurable_eval _).comp_aemeasurable hh.meas |>.sub hX.meas).aestronglyMeasurable
  have h2 : TendstoInMeasure P (fun n ω => h ω (LQGMetric.CircleAvg.circBump n 0 1) - X ω) atTop
      fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hs aestronglyMeasurable_const ?_
    refine h1.congr fun n => ?_
    congr 1; funext ω; simp
  obtain ⟨ns, hns, h3⟩ := h2.exists_seq_tendsto_ae
  have hae : X =ᵐ[P] fun ω => circleAvg (h ω) 1 0 := by
    filter_upwards [h3, LQGMetric.CircleAvg.ae_tendsto_mollAvg hW 0 one_pos] with ω a b
    obtain ⟨c, hc⟩ := b
    rw [LQGMetric.CircleAvg.circleAvg_eq_of_tendsto hc]
    have h4 := hc.comp hns.tendsto_atTop
    have h5 := h4.sub a
    simp only [Function.comp_def, LQGMetric.CircleAvg.mollAvg_eq, sub_sub_cancel, sub_zero] at h5
    exact tendsto_nhds_unique tendsto_const_nhds h5
  refine ⟨hma.aemeasurable, fun ρ hρ => (hX.lim ρ hρ).congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [hae] with ω a
  rw [a]

theorem shift_eq_addConst (g : PlaneField) (c : ℝ) : shift g c = LQGMetric.addConst g c := by
  refine Lib.N25_2Pin.fld_ext fun φ => ?_
  rw [shift_eval, LQGMetric.GFFInv.addConst_apply, mul_comm]

theorem IsGauss.congr {U : Window} {K : ℂ → ℂ → ℝ} {h h' : Ω → Fld U} (hh : IsGauss U K P h)
    (he : h =ᵐ[P] h') : IsGauss U K P h' := by
  refine ⟨hh.prob, hh.meas.congr he, fun φ => ?_⟩
  rw [← hh.char φ]
  refine integral_congr_ae ?_
  filter_upwards [he] with ω h
  rw [h]

theorem gauss_circ_iff_aux {h : Ω → PlaneField} (hm : Measurable h) :
    IsGauss ⊤ (pinKer kerC circ) P h ↔ IsNormalizedWPGFF h P := by
  have hK := ker_kerC (⊤ : Window)
  have hG : Good ⊤ kerC circ := good_of_pin .plane circ_isPin
  -- the field pinned by its circle average
  have key : IsFree ⊤ kerC P h →
      IsGauss ⊤ (pinKer kerC circ) P fun ω => shift (h ω) (-circleAvg (h ω) 1 0) := by
    intro hh
    obtain ⟨-, X, hX, hg⟩ := free_pin_aux .plane circ_isPin hh
    refine hg.congr ?_
    filter_upwards [hX.unique hh.meas (mean_circ_aux hm hh) averages_circBump] with ω a
    rw [a]
  constructor
  · intro hh
    have hf := hh.free hK hG
    have hW := (free_plane_iff_aux hm).1 hf
    refine ⟨hW, ?_⟩
    have hk := key hf
    have hS : MeasurableSet {g : PlaneField | circleAvg g 1 0 = 0} :=
      measurableSet_eq_fun (LQGMetric.measurable_circleAvg_left 1 0) measurable_const
    have h1 : ∀ᵐ g ∂(P.map h), circleAvg g 1 0 = 0 := by
      rw [hh.map_eq, ← hk.map_eq]
      refine (ae_map_iff hk.meas hS).2 ?_
      filter_upwards [LQGMetric.CircleAvg.ae_circleAvg_addConst_one_zero hW] with ω a
      rw [shift_eq_addConst, a]; ring
    exact (ae_map_iff hm.aemeasurable hS).1 h1
  · rintro ⟨hW, h0⟩
    refine (key ((free_plane_iff_aux hm).2 hW)).congr ?_
    filter_upwards [h0] with ω a
    rw [a, neg_zero]
    exact Lib.N25_2Pin.shift_zero _

end MoT.S03F1
