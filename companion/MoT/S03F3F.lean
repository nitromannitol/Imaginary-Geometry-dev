import MoT.S03F3E
import MoT.S03F3C

/-!
# F3, part F: the covariance of the series, and its characters

`Sys.ser_int`: `∬ f K f` is the sum of the variances of the modes. `Sys.char_series`: the characters of the
series on bounded measurable functions. `ae_fine`: the integrals of the modes over disks are summable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S03F3
open S03F1

/-- Bounded measurable functions of bounded support in `U`. -/
structure Bdf (U : Window) (M R : ℝ) (f : ℂ → ℝ) : Prop where
  meas : Measurable f
  pos : 0 < R
  bd : ∀ z, |f z| ≤ M
  off : ∀ z, R ≤ ‖z‖ → f z = 0
  supp : ∀ z, z ∉ points U → f z = 0

namespace Bdf
variable {U : Window} {M R : ℝ} {f : ℂ → ℝ}

theorem nonneg (h : Bdf U M R f) : 0 ≤ M := (abs_nonneg _).trans (h.bd 0)

theorem eq_ind (h : Bdf U M R f) (g : ℂ → ℝ) :
    (fun z => g z * f z) = fun z => (Metric.ball (0 : ℂ) R).indicator g z * f z := by
  funext z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R
  · rw [indicator_of_mem hz]
  · rw [h.off z (by simpa using hz), mul_zero, mul_zero]

theorem integrable_mul (h : Bdf U M R f) {g : ℂ → ℝ} (hg : IntegrableOn g (Metric.ball 0 R)) :
    Integrable fun z => g z * f z := by
  rw [h.eq_ind]
  exact ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 hg).mul_bdd (c := M)
    h.meas.aestronglyMeasurable (Eventually.of_forall h.bd)

theorem integrable (h : Bdf U M R f) : Integrable f := by
  have := h.integrable_mul (g := fun _ => 1) (integrableOn_const (measure_ball_lt_top).ne)
  simpa using this

theorem abs (h : Bdf U M R f) : Bdf U M R fun z => |f z| :=
  ⟨h.meas.abs, h.pos, fun z => by rw [abs_abs]; exact h.bd z, fun z hz => by rw [h.off z hz, abs_zero],
    fun z hz => by rw [h.supp z hz, abs_zero]⟩

theorem ang (h : Bdf U M R f) (i : ℕ × Bool) : Bdf U M R fun z => MoT.S03F3.ang i z.arg * f z := by
  refine ⟨((measurable_ang i).comp Complex.measurable_arg).mul h.meas, h.pos, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (abs_ang_le i _) (h.bd z) (abs_nonneg _) zero_le_one).trans (one_mul M).le
  · rw [h.off z hz, mul_zero]
  · rw [h.supp z hz, mul_zero]

theorem log_int (h : Bdf U M R f) : Integrable fun z => (1 + |Real.log ‖z‖|) * |f z| := by
  refine h.abs.integrable_mul (g := fun z => 1 + |Real.log ‖z‖|) ?_
  have h1 : IntegrableOn (fun z : ℂ => Real.log ‖z‖) (Metric.closedBall 0 R) :=
    QuantumZipper.K3.locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall _ _)
  exact (integrableOn_const (measure_ball_lt_top).ne).add (h1.mono_set Metric.ball_subset_closedBall).abs

end Bdf

theorem ae_off : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ‖p.1‖ ≠ ‖p.2‖ := by
  have m : MeasurableSet {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ‖p.1‖ ≠ ‖p.2‖} := by
    refine (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        (measurableSet_eq_fun measurable_fst.norm measurable_snd.norm).compl)
  refine (Measure.ae_prod_iff_ae_ae m).2 ?_
  filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
  have h1 : ∀ᵐ w : ℂ, w ∉ Metric.sphere (0 : ℂ) ‖z‖ :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere _ _ _)
  filter_upwards [Measure.ae_ne volume (0 : ℂ), h1] with w hw hw1
  exact ⟨hz, hw, fun h => hw1 (by simp [h])⟩

section Series
variable {ι : Type} [Countable ι] {e : ι → ℕ × Bool} {v : ℝ} {U : Window} {K : ℂ → ℂ → ℝ}

omit [Countable ι] in
theorem Sys.sum_fr (S : Sys e v U K) : Summable fun i => 1 / (((e i).1 : ℝ) + 1) ^ 2 := by
  have h1 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  have h2 : Summable fun i : ℕ × Bool => 1 / ((i.1 : ℝ) + 1) ^ 2 :=
    (hasSum_bool (f := fun i : ℕ × Bool => 1 / ((i.1 : ℝ) + 1) ^ 2) h1.hasSum h1.hasSum).summable
  exact h2.comp_injective S.inj

/-- The sum of `n^{-2}` over the system. -/
def cst (e : ι → ℕ × Bool) : ℝ := ∑' i, 1 / (((e i).1 : ℝ) + 1) ^ 2

/-- The covariance density of the mode `i`. -/
def den (e : ι → ℕ × Bool) (v : ℝ) (f : ℂ → ℝ) (i : ι) (p : ℂ × ℂ) : ℝ :=
  covO v ((e i).1 + 1) (Real.log ‖p.1‖) (Real.log ‖p.2‖) * (ang (e i) p.1.arg * f p.1) * (ang (e i) p.2.arg * f p.2)

omit [Countable ι] in
theorem Sys.den_int (S : Sys e v U K) {M R : ℝ} {f : ℂ → ℝ} (hf : Bdf U M R f) (i : ι) :
    Integrable (den e v f i) (volume.prod volume) := by
  have H := gpath_mode S.pos.le (Nat.succ_pos (e i).1)
  have h := H.int_cov (ν := (volume : Measure ℂ)) (τ := fun z : ℂ => Real.log ‖z‖)
    (q := fun z => ang (e i) z.arg * f z) measurable_logn (hf.ang (e i)).meas (hf.ang (e i)).log_int
  exact h

omit [Countable ι] in
theorem Sys.den_norm (S : Sys e v U K) {M R : ℝ} {f : ℂ → ℝ} (hf : Bdf U M R f) (i : ι) :
    ∫ p, ‖den e v f i p‖ ∂(volume.prod volume) ≤
      v * (4 * π * R ^ 2) * M * (∫ z, |f z|) * (1 / (((e i).1 : ℝ) + 1) ^ 2) := by
  have hv := S.pos
  set m : ℝ := ((e i).1 : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  have hd := fun x => decay hf.pos hm0 x
  have cle : ∀ s t, |covO v ((e i).1 + 1) s t| = v / m * Real.exp (-(m * |s - t|)) := fun s t => by
    unfold covO; rw [abs_of_nonneg (by positivity)]; push_cast; rfl
  rw [integral_prod _ (S.den_int hf i).norm]
  have hin : ∀ z, ∫ w, ‖den e v f i (z, w)‖ ≤ v * (4 * π * R ^ 2) * M * (1 / m ^ 2) * |f z| := by
    intro z
    have i1 := hf.abs.integrable_mul (hd (Real.log ‖z‖)).1
    have h1 : ∀ w, ‖den e v f i (z, w)‖ ≤ v / m * |f z| *
        (Metric.ball (0 : ℂ) R).indicator (fun w => M * Real.exp (-(m * |Real.log ‖w‖ - Real.log ‖z‖|))) w := by
      intro w
      unfold den
      rw [Real.norm_eq_abs, abs_mul, abs_mul, cle, abs_mul (ang _ _) (f z), abs_mul (ang _ _) (f w)]
      have a1 : |ang (e i) z.arg| * |f z| ≤ |f z| :=
        (mul_le_mul_of_nonneg_right (abs_ang_le _ _) (abs_nonneg _)).trans (one_mul _).le
      by_cases hw : w ∈ Metric.ball (0 : ℂ) R
      · rw [indicator_of_mem hw, abs_sub_comm (Real.log ‖w‖)]
        have a2 : |ang (e i) w.arg| * |f w| ≤ M :=
          (mul_le_mul (abs_ang_le _ _) (hf.bd w) (abs_nonneg _) zero_le_one).trans (one_mul _).le
        have := Real.exp_pos (-(m * |Real.log ‖z‖ - Real.log ‖w‖|))
        calc _ ≤ v / m * Real.exp (-(m * |Real.log ‖z‖ - Real.log ‖w‖|)) * |f z| * M := by gcongr
          _ = _ := by ring
      · rw [hf.off w (by simpa using hw), indicator_of_notMem hw]; simp
    have i2 : Integrable fun w => v / m * |f z| * (Metric.ball (0 : ℂ) R).indicator
        (fun w => M * Real.exp (-(m * |Real.log ‖w‖ - Real.log ‖z‖|))) w :=
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 ((hd _).1.const_mul M)).const_mul _
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) i2
      (Eventually.of_forall h1)).trans ?_
    rw [integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
    have hM := hf.nonneg
    calc _ ≤ v / m * |f z| * (M * (4 * π * R ^ 2 / m)) := by
          have := (hd (Real.log ‖z‖)).2; gcongr
      _ = _ := by field_simp
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    (hf.integrable.abs.const_mul _) (Eventually.of_forall hin)).trans (le_of_eq ?_)
  rw [integral_const_mul]; ring

theorem Sys.ser_int (S : Sys e v U K) {M R : ℝ} {f : ℂ → ℝ} (hf : Bdf U M R f) :
    HasSum (fun i => ∫ z, ∫ w, covO v ((e i).1 + 1) (Real.log ‖z‖) (Real.log ‖w‖) *
      (ang (e i) z.arg * f z) * (ang (e i) w.arg * f w)) (∫ z, ∫ w, K z w * f z * f w) ∧
    |∫ z, ∫ w, K z w * f z * f w| ≤ cst e * (v * (4 * π * R ^ 2) * M * ∫ z, |f z|) ∧
    Integrable (fun p : ℂ × ℂ => K p.1 p.2 * f p.1 * f p.2) (volume.prod volume) := by
  have hsum : Summable fun i => ∫ p, ‖den e v f i p‖ ∂(volume.prod volume) :=
    (S.sum_fr.mul_left (v * (4 * π * R ^ 2) * M * ∫ z, |f z|)).of_nonneg_of_le
      (fun i => integral_nonneg fun _ => norm_nonneg _) fun i => S.den_norm hf i
  have hK : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume),
      HasSum (fun i => den e v f i p) (K p.1 p.2 * f p.1 * f p.2) := by
    filter_upwards [ae_off] with p hp
    by_cases h1 : p.1 ∈ points U
    · by_cases h2 : p.2 ∈ points U
      · refine (((S.ser p.1 h1 p.2 h2 hp.1 hp.2.1 hp.2.2).mul_right (f p.1)).mul_right (f p.2)).congr_fun fun i => ?_
        unfold den; ring
      · simp only [den, hf.supp _ h2, mul_zero]; exact hasSum_zero
    · simp only [den, hf.supp _ h1, mul_zero, zero_mul]; exact hasSum_zero
  have h := hasSum_integral_of_summable_integral_norm (S.den_int hf) hsum
  have mK : Measurable fun p : ℂ × ℂ => K p.1 p.2 * f p.1 * f p.2 :=
    (S.meas.mul (hf.meas.comp measurable_fst)).mul (hf.meas.comp measurable_snd)
  have iK : Integrable (fun p : ℂ × ℂ => K p.1 p.2 * f p.1 * f p.2) (volume.prod volume) := by
    refine ⟨mK.aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ p, ‖K p.1 p.2 * f p.1 * f p.2‖ₑ ∂(volume.prod volume) ≤
        ∫⁻ p, ∑' i, ‖den e v f i p‖ₑ ∂(volume.prod volume) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hK] with p hp
      rw [← hp.tsum_eq]; exact enorm_tsum_le_tsum_enorm
    refine lt_of_le_of_lt h1 ?_
    rw [lintegral_tsum fun i => (S.den_int hf i).1.enorm]
    have e1 : ∀ i, ∫⁻ p, ‖den e v f i p‖ₑ ∂(volume.prod volume) =
        ENNReal.ofReal (∫ p, ‖den e v f i p‖ ∂(volume.prod volume)) := fun i =>
      (ofReal_integral_norm_eq_lintegral_enorm (S.den_int hf i)).symm
    simp only [e1]
    exact lt_top_iff_ne_top.2 hsum.tsum_ofReal_ne_top
  have e2 : ∫ p, ∑' i, den e v f i p ∂(volume.prod volume) = ∫ z, ∫ w, K z w * f z * f w := by
    rw [integral_congr_ae (hK.mono fun p hp => hp.tsum_eq), integral_prod _ iK]
  rw [e2] at h
  refine ⟨h.congr_fun fun i => (integral_prod _ (S.den_int hf i)).symm, ?_, iK⟩
  rw [← h.tsum_eq]
  have s1 := S.sum_fr.mul_left (v * (4 * π * R ^ 2) * M * ∫ z, |f z|)
  calc |∑' i, ∫ p, den e v f i p ∂(volume.prod volume)| ≤
      ∑' i, ∫ p, ‖den e v f i p‖ ∂(volume.prod volume) :=
        (norm_tsum_le_tsum_norm (f := fun i => ∫ p, den e v f i p ∂(volume.prod volume)) (hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
          fun i => norm_integral_le_integral_norm _)).trans
        (Summable.tsum_le_tsum (fun i => norm_integral_le_integral_norm _)
          (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => norm_integral_le_integral_norm _) hsum)
    _ ≤ ∑' i, v * (4 * π * R ^ 2) * M * (∫ z, |f z|) * (1 / (((e i).1 : ℝ) + 1) ^ 2) :=
        Summable.tsum_le_tsum (fun i => S.den_norm hf i) hsum s1
    _ = _ := by rw [tsum_mul_left, mul_comm]; rfl

/-! ## Characters -/

/-- The pairing of the mode `i` with `f`. -/
def cf (e : ι → ℕ × Bool) (f : ℂ → ℝ) (i : ι) (X : C(ℝ, ℝ)) : ℝ :=
  ∫ z, X (Real.log ‖z‖) * (ang (e i) z.arg * f z)

/-- The law of the modes. -/
abbrev mlaw (e : ι → ℕ × Bool) (v : ℝ) : Measure (ι → C(ℝ, ℝ)) := famLaw v fun i => (e i).1

omit [Countable ι] in
theorem measurable_cf {M R : ℝ} {f : ℂ → ℝ} (hf : Bdf U M R f) (i : ι) : Measurable (cf e f i) :=
  GPath.meas_int measurable_logn (hf.ang (e i)).meas

theorem Sys.char_series (S : Sys e v U K) {M R : ℝ} {f : ℂ → ℝ} (hf : Bdf U M R f) {T : (ι → C(ℝ, ℝ)) → ℝ}
    (hT : ∀ᵐ a ∂mlaw e v, HasSum (fun i => cf e f i (a i)) (T a)) :
    ∫ a, cis (T a) ∂mlaw e v = charGaussian 0 (∫ z, ∫ w, K z w * f z * f w) := by
  have hc : ∀ i, ∫ X, cis (cf e f i X) ∂modeLaw v ((e i).1 + 1) = charGaussian 0
      (∫ z, ∫ w, covO v ((e i).1 + 1) (Real.log ‖z‖) (Real.log ‖w‖) *
        (ang (e i) z.arg * f z) * (ang (e i) w.arg * f w)) := fun i =>
    (gpath_mode S.pos.le (Nat.succ_pos _)).char_int measurable_logn (hf.ang (e i)).meas (hf.ang (e i)).log_int
  set V : ι → ℝ := fun i => ∫ z, ∫ w, covO v ((e i).1 + 1) (Real.log ‖z‖) (Real.log ‖w‖) *
        (ang (e i) z.arg * f z) * (ang (e i) w.arg * f w) with hV
  have mc : ∀ i, Measurable fun X : C(ℝ, ℝ) => cis (cf e f i X) := fun i =>
    continuous_cis.measurable.comp (measurable_cf hf i)
  have hfin : ∀ s : Finset ι, ∫ a, cis (∑ i ∈ s, cf e f i (a i)) ∂mlaw e v = charGaussian 0 (∑ i ∈ s, V i) := by
    intro s
    have hind : iIndepFun (fun (i : ι) (a : ι → C(ℝ, ℝ)) => cis (cf e f i (a i))) (mlaw e v) :=
      iIndepFun_infinitePi (P := fun i => modeLaw v ((e i).1 + 1)) (X := fun i X => cis (cf e f i X)) mc
    have h1 := (hind.precomp (g := ((↑) : s → ι)) Subtype.val_injective).integral_fun_prod_eq_prod_integral
      (fun i => ((mc i).comp (measurable_pi_apply (i : ι))).aestronglyMeasurable)
    have e1 : ∀ a : ι → C(ℝ, ℝ), cis (∑ i ∈ s, cf e f i (a i)) = ∏ i : s, cis (cf e f i (a i)) := fun a => by
      rw [Finset.prod_coe_sort s (fun i => cis (cf e f i (a i))), cis_eq]
      simp only [cis_eq]
      rw [← Complex.exp_sum]; push_cast; rw [Finset.sum_mul]
    simp only [e1]
    rw [h1]
    have e2 : ∀ i : ι, ∫ a, cis (cf e f i (a i)) ∂mlaw e v = charGaussian 0 (V i) := fun i => by
      rw [← hc i, ← (fam_eval (v := v) (fr := fun i => (e i).1) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (mc i).aestronglyMeasurable]
    simp only [e2]
    rw [Finset.prod_coe_sort s (fun i => charGaussian 0 (V i))]
    simp only [charGaussian_zero]
    rw [← Complex.exp_sum]; push_cast; rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have l1 : Tendsto (fun s : Finset ι => ∫ a, cis (∑ i ∈ s, cf e f i (a i)) ∂mlaw e v) atTop
      (𝓝 (∫ a, cis (T a) ∂mlaw e v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => Eventually.of_forall fun a => (norm_cis _).le) (integrable_const _) ?_
    · exact (continuous_cis.measurable.comp (Finset.measurable_sum s fun i _ =>
        (measurable_cf hf i).comp (measurable_pi_apply i))).aestronglyMeasurable
    · filter_upwards [hT] with a ha
      exact (continuous_cis.tendsto _).comp ha
  have l2 : Tendsto (fun s : Finset ι => charGaussian 0 (∑ i ∈ s, V i)) atTop
      (𝓝 (charGaussian 0 (∫ z, ∫ w, K z w * f z * f w))) := by
    have hcg : Continuous fun x : ℝ => charGaussian 0 x := by
      simp only [charGaussian_zero]; fun_prop
    exact (hcg.tendsto _).comp (S.ser_int hf).1
  simp only [hfin] at l1
  exact tendsto_nhds_unique l1 l2

end Series

end MoT.S03F3
