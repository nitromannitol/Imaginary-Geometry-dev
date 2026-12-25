import MoT.S03F1G

/-!
# F1, part I: the unit circle and the unit semicircle are pins

Continuity of the potential of the semicircle: cut the logarithm at `δ`; the error is at most twice the
error for the full circle, which is at most `δ` by the mean value property in both variables.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open QuantumZipper (circleUnif foldedCircle foldH measurable_foldH)
open LQGMetric.CircleAvg (circLog circLog_eq_log_max circCov circCov_comm abs_circLog_sub_le continuous_circLog)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

instance : IsProbabilityMeasure circ := by unfold circ; infer_instance
instance : IsProbabilityMeasure semi := by unfold semi; infer_instance

theorem ae_circ : ∀ᵐ w ∂circ, ‖w‖ = 1 := by
  have := QuantumZipper.CircleMV.ae_circleUnif 0 1
  simpa [circ] using this

theorem int_circ (z : ℂ) : Integrable (kerC z) circ := by
  have := (QuantumZipper.CircleMV.integrable_log_norm_sub_circleUnif 0 z 1).neg
  refine this.congr (Eventually.of_forall fun w => ?_)
  simp [kerC, norm_sub_rev]

theorem posLog_eq (z : ℂ) : Real.posLog ‖z‖ = Real.log (max 1 ‖z‖) :=
  Real.posLog_eq_log_max_one (norm_nonneg z)

theorem pot_circ (z : ℂ) : pot kerC circ z = -Real.posLog ‖z‖ := by
  have := QuantumZipper.integral_log_norm_sub_circleUnif 0 z one_pos
  rw [zero_sub, norm_neg, ← posLog_eq] at this
  rw [← this, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp [kerC, norm_sub_rev]

theorem posLog_circ : ∀ᵐ w ∂circ, Real.posLog ‖w‖ = 0 := by
  filter_upwards [ae_circ] with w hw
  rw [hw]; simp

theorem circ_isPin : IsPin ⊤ circ := by
  refine ⟨inferInstance, ⟨1, ae_circ.mono fun w hw => hw.le⟩,
    Eventually.of_forall fun w => subset_closure (mem_univ w), int_circ, ?_⟩
  rw [show pot kerC circ = fun z => -Real.posLog ‖z‖ from funext pot_circ]
  exact (Real.continuous_posLog.comp continuous_norm).neg

theorem pinKer_circ (z w : ℂ) :
    pinKer kerC circ z w = kerC z w + (Real.posLog ‖z‖ + Real.posLog ‖w‖) := by
  have h0 : ∫ u, pot kerC circ u ∂circ = 0 := by
    rw [integral_congr_ae (g := fun _ => 0)
      (by filter_upwards [posLog_circ] with u hu; rw [pot_circ, hu, neg_zero])]
    simp
  unfold pinKer
  rw [h0, pot_circ, pot_circ]; ring

/-! ## The semicircle -/

theorem foldH_cases (w : ℂ) : foldH w = w ∨ foldH w = star w := by
  unfold QuantumZipper.foldH; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem norm_foldH (w : ℂ) : ‖foldH w‖ = ‖w‖ := by
  rcases foldH_cases w with h | h <;> simp [h]

theorem foldH_im (w : ℂ) : 0 ≤ (foldH w).im := by
  unfold QuantumZipper.foldH; split_ifs with h
  · exact h
  · simp only [Complex.conj_im]; linarith

theorem integral_semi {g : ℂ → ℝ} (hg : Measurable g) : ∫ w, g w ∂semi = ∫ w, g (foldH w) ∂circ :=
  integral_map measurable_foldH.aemeasurable hg.aestronglyMeasurable

theorem meas_kerC (z : ℂ) : Measurable (kerC z) := by
  unfold kerC
  exact (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).neg

theorem int_circ_star (z : ℂ) : Integrable (fun w => kerC z (star w)) circ :=
  (int_circ (star z)).congr (Eventually.of_forall fun w => kerC_star z w)

theorem int_fold (z : ℂ) : Integrable (fun w => kerC z (foldH w)) circ := by
  refine ((int_circ z).abs.add (int_circ_star z).abs).mono'
    ((meas_kerC z).comp measurable_foldH).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Pi.add_apply, Real.norm_eq_abs]
  rcases foldH_cases w with h | h <;> rw [h]
  · linarith [abs_nonneg (kerC z (star w))]
  · linarith [abs_nonneg (kerC z w)]

theorem int_semi (z : ℂ) : Integrable (kerC z) semi :=
  (integrable_map_measure (meas_kerC z).aestronglyMeasurable measurable_foldH.aemeasurable).2 (int_fold z)

theorem pot_semi (z : ℂ) : pot kerC semi z = ∫ w, kerC z (foldH w) ∂circ := integral_semi (meas_kerC z)

/-- The logarithm cut at `δ`. -/
def cut (δ : ℝ) (x : ℂ) : ℝ := Real.log (max δ ‖x‖)

theorem continuous_cut {δ : ℝ} (hδ : 0 < δ) : Continuous (cut δ) := by
  unfold cut
  exact (continuous_const.max continuous_norm).log fun x => (lt_max_of_lt_left hδ).ne'

theorem cut_ge {δ : ℝ} {x : ℂ} (hx : x ≠ 0) : Real.log ‖x‖ ≤ cut δ x :=
  Real.log_le_log (norm_pos_iff.2 hx) (le_max_right _ _)

theorem abs_cut_le {δ : ℝ} (hδ : 0 < δ) (x : ℂ) : |cut δ x| ≤ |Real.log δ| + ‖x‖ := by
  unfold cut
  rcases le_total ‖x‖ δ with h | h
  · rw [max_eq_left h]; linarith [norm_nonneg x]
  · rw [max_eq_right h]
    have hx : 0 < ‖x‖ := hδ.trans_le h
    have h1 := Real.log_le_log hδ h
    have h2 := Real.log_le_sub_one_of_pos hx
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log δ), abs_nonneg (Real.log δ)]

theorem int_cut {δ : ℝ} (hδ : 0 < δ) (z : ℂ) {f : ℂ → ℂ} (hf : Measurable f) (hn : ∀ w, ‖f w‖ = ‖w‖) :
    Integrable (fun w => cut δ (z - f w)) circ := by
  refine Integrable.of_bound
    ((continuous_cut hδ).measurable.comp (measurable_const.sub hf)).aestronglyMeasurable
    (|Real.log δ| + (‖z‖ + 1)) ?_
  filter_upwards [ae_circ] with w hw
  refine (abs_cut_le hδ _).trans ?_
  have := norm_sub_le z (f w)
  rw [hn, hw] at this
  linarith

/-- The error for the full circle. -/
theorem cut_circ {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ∫ w, (cut δ (z - w) + kerC z w) ∂circ ≤ δ := by
  have h1 : ∫ w, cut δ (z - w) ∂circ = circCov 0 1 z δ := by
    unfold LQGMetric.CircleAvg.circCov
    rw [show circLog z δ = fun w => cut δ (z - w) from funext fun w => circLog_eq_log_max hδ z w]
    exact QuantumZipper.CoordReg.integral_circleUnif_eq_circleAverage
      ((continuous_cut hδ).comp (continuous_const.sub continuous_id)).measurable 0 1
  have h2 : circCov z δ 0 1 ≤ circLog 0 1 z + δ := by
    unfold LQGMetric.CircleAvg.circCov
    have hc : Continuous (circLog 0 1) := continuous_circLog one_ne_zero 0
    rw [← QuantumZipper.CoordReg.integral_circleUnif_eq_circleAverage hc.measurable]
    have hae : ∀ᵐ x ∂circleUnif z δ, |circLog 0 1 x - circLog 0 1 z| ≤ δ := by
      filter_upwards [QuantumZipper.CircleMV.ae_circleUnif z δ] with x hx
      have := abs_circLog_sub_le one_pos 0 x z
      rwa [hx, abs_of_pos hδ, div_one] at this
    have hi : Integrable (circLog 0 1) (circleUnif z δ) := by
      refine Integrable.of_bound hc.aestronglyMeasurable (δ + |circLog 0 1 z|) ?_
      filter_upwards [hae] with x hx
      have := abs_sub_abs_le_abs_sub (circLog 0 1 x) (circLog 0 1 z)
      rw [Real.norm_eq_abs]; linarith
    calc ∫ x, circLog 0 1 x ∂circleUnif z δ ≤ ∫ _, (circLog 0 1 z + δ) ∂circleUnif z δ :=
          integral_mono_ae hi (integrable_const _) (by
            filter_upwards [hae] with x hx
            linarith [le_abs_self (circLog 0 1 x - circLog 0 1 z)])
      _ = _ := by simp
  have h3 : circLog 0 1 z = Real.posLog ‖z‖ := by
    rw [circLog_eq_log_max one_pos, zero_sub, norm_neg, posLog_eq]
  have i0 : Integrable (fun w => cut δ (z - w)) circ := int_cut hδ z measurable_id fun _ => rfl
  rw [integral_add i0 (int_circ z), h1,
    circCov_comm one_pos hδ]
  have h4 : ∫ w, kerC z w ∂circ = -Real.posLog ‖z‖ := pot_circ z
  linarith

theorem ae_ne (z : ℂ) : ∀ᵐ w ∂circ, z - w ≠ 0 := by
  have h : circ {z} = 0 := QuantumZipper.K3.circleUnif_singleton 0 z one_pos
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with w hw h0
  exact hw (sub_eq_zero.1 h0).symm

theorem cut_nonneg {δ : ℝ} {z w : ℂ} (h : z - w ≠ 0) : 0 ≤ cut δ (z - w) + kerC z w := by
  have := cut_ge (δ := δ) h
  unfold kerC; linarith

theorem cut_star {δ : ℝ} (z w : ℂ) :
    cut δ (z - star w) + kerC z (star w) = cut δ (star z - w) + kerC (star z) w := by
  rw [kerC_star]
  unfold cut
  rw [← norm_star_sub z (star w), star_star]

theorem pot_semi_close {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    |pot kerC semi z - -∫ w, cut δ (z - foldH w) ∂circ| ≤ 2 * δ := by
  have i1 := int_cut hδ z measurable_foldH norm_foldH
  have i2 := int_fold z
  have hs : Integrable (fun w => cut δ (star z - w) + kerC (star z) w) circ :=
    (int_cut hδ (star z) measurable_id fun _ => rfl).add (int_circ _)
  have hz : Integrable (fun w => cut δ (z - w) + kerC z w) circ :=
    (int_cut hδ z measurable_id fun _ => rfl).add (int_circ _)
  have e : pot kerC semi z - -∫ w, cut δ (z - foldH w) ∂circ =
      ∫ w, (cut δ (z - foldH w) + kerC z (foldH w)) ∂circ := by
    rw [pot_semi, integral_add i1 i2]; ring
  have hb : ∀ᵐ w ∂circ, 0 ≤ cut δ (z - foldH w) + kerC z (foldH w) ∧
      cut δ (z - foldH w) + kerC z (foldH w) ≤
        (cut δ (z - w) + kerC z w) + (cut δ (star z - w) + kerC (star z) w) := by
    filter_upwards [ae_ne z, ae_ne (star z)] with w h1 h2
    have n1 := cut_nonneg (δ := δ) h1
    have n2 := cut_nonneg (δ := δ) h2
    rcases foldH_cases w with h | h
    · rw [h]; exact ⟨n1, by linarith⟩
    · rw [h, cut_star]; exact ⟨n2, by linarith⟩
  rw [e, abs_of_nonneg (integral_nonneg_of_ae (hb.mono fun w hw => hw.1))]
  calc _ ≤ ∫ w, ((cut δ (z - w) + kerC z w) + (cut δ (star z - w) + kerC (star z) w)) ∂circ :=
        integral_mono_ae (i1.add i2) (hz.add hs) (hb.mono fun w hw => hw.2)
    _ ≤ δ + δ := by
        rw [integral_add hz hs]; exact add_le_add (cut_circ hδ z) (cut_circ hδ (star z))
    _ = 2 * δ := by ring

theorem continuous_pot_cut {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun z => -∫ w, cut δ (z - foldH w) ∂circ := by
  refine Continuous.neg (continuous_iff_continuousAt.2 fun z₀ => ?_)
  refine continuousAt_of_dominated (bound := fun _ => |Real.log δ| + (‖z₀‖ + 1 + 1)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun z => ((continuous_cut hδ).measurable.comp
      (measurable_const.sub measurable_foldH)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds z₀ one_pos] with z hz
    filter_upwards [ae_circ] with w hw
    refine (abs_cut_le hδ _).trans ?_
    have h1 := norm_sub_le z (foldH w)
    rw [norm_foldH, hw] at h1
    have h2 : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_sub_norm_le z z₀
      have := mem_ball_iff_norm.1 hz
      linarith
    linarith
  · exact Eventually.of_forall fun w =>
      ((continuous_cut hδ).comp (continuous_id.sub continuous_const)).continuousAt

theorem continuous_pot_semi : Continuous (pot kerC semi) := by
  have h : TendstoUniformly (fun (n : ℕ) z => -∫ w, cut (1 / ((n : ℝ) + 1)) (z - foldH w) ∂circ)
      (pot kerC semi) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at h0
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn z
    rw [Real.dist_eq]
    exact (pot_semi_close (by positivity) z).trans_lt hn
  exact h.continuous (Frequently.of_forall fun n => continuous_pot_cut (by positivity))

theorem semi_mem : ∀ᵐ w ∂semi, w ∈ closure (points hWin) := by
  have hcl : closure (points hWin) = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOfPred_lt_im 0
  rw [hcl]
  refine (ae_map_iff measurable_foldH.aemeasurable
    (measurableSet_le measurable_const Complex.measurable_im)).2 (Eventually.of_forall fun w => ?_)
  exact foldH_im w

theorem semi_norm : ∀ᵐ w ∂semi, ‖w‖ = 1 := by
  refine (ae_map_iff measurable_foldH.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)).2 ?_
  have := ae_circ
  filter_upwards [this] with w hw
  rw [norm_foldH, hw]

theorem semi_isPin : IsPin hWin semi :=
  ⟨inferInstance, ⟨1, semi_norm.mono fun _ h => h.le⟩, semi_mem, int_semi, continuous_pot_semi⟩

theorem pot_kerH_semi (z : ℂ) : pot kerH semi z = -(2 * Real.posLog ‖z‖) := by
  rw [pot_kerH int_semi, pot_semi, pot_semi, ← integral_add (int_fold _) (int_fold _)]
  have e : (fun w => kerC z (foldH w) + kerC (star z) (foldH w)) =
      fun w => kerC z w + kerC (star z) w := by
    funext w
    rcases foldH_cases w with h | h
    · rw [h]
    · rw [h, kerC_star z (star w), star_star, ← kerC_star z w, add_comm]
  rw [e, integral_add (int_circ _) (int_circ _)]
  have h1 := pot_circ z
  have h2 := pot_circ (star z)
  rw [norm_star] at h2
  unfold pot at h1 h2
  rw [h1, h2]; ring

theorem pinKer_semi (z w : ℂ) :
    pinKer kerH semi z w = kerH z w + 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖) := by
  have h0 : ∫ u, pot kerH semi u ∂semi = 0 := by
    rw [integral_congr_ae (g := fun _ => 0)
      (by filter_upwards [semi_norm] with u hu; rw [pot_kerH_semi, hu]; simp)]
    simp
  unfold pinKer
  rw [h0, pot_kerH_semi, pot_kerH_semi]; ring

end MoT.S03F1
