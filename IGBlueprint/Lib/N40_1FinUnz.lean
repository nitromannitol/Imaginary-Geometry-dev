import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N40_1FinPush
import QuantumZipper.Proofs.Loewner.ReverseFlow

/-!
# Node 40.1: the unzipping maps depend continuously on the driver and on the time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology QuantumZipper QuantumZipper.ReverseFlow

namespace IGBlueprint.Lib.N40_1Fin

/-- The driver run back from time `t`. -/
def bk (W : ℝ → ℝ) (t : ℝ) (s : ℝ) : ℝ := W (t - s) - W t

variable {W : ℝ → ℝ} {t : ℝ}

theorem continuous_bk (hW : Continuous W) (t : ℝ) : Continuous (bk W t) :=
  (hW.comp (continuous_const.sub continuous_id)).sub continuous_const

theorem bk_zero (W : ℝ → ℝ) (t : ℝ) : bk W t 0 = 0 := by simp [bk]

theorem inv_eq (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    fwdMapInv W t z = revMap (bk W t) t z :=
  UnzipInvariance.fwdMapInv_eq_revMap_timeRev W hW hW0 ht hz

theorem revMap_nil (hW : Continuous W) (hW0 : W 0 = 0) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    revMap W 0 z = z := by
  obtain ⟨u, hu⟩ := exists_isReverseSol W hW z hz 0 le_rfl
  rw [revMap_eq W hW z le_rfl le_rfl hu, (hu.2 0 ⟨le_rfl, le_rfl⟩).2, hW0]
  simp

/-- The flow at an intermediate time. -/
theorem fwd_inv (hW : Continuous W) (hW0 : W 0 = 0) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) : fwdMap W s (fwdMapInv W t z) = revMap (bk W t) (t - s) z := by
  have hVc := continuous_bk hW t
  rw [inv_eq hW hW0 (hs.trans hst) hz]
  have h1 := revMap_add (bk W t) hVc z hz (sub_nonneg.2 hst) hs
  rw [sub_add_cancel] at h1
  have h2 : (fun r => bk W t (t - s + r) - bk W t (t - s)) = bk W s := by
    funext r
    unfold bk
    rw [show t - (t - s + r) = s - r by ring, show t - (t - s) = s by ring]
    ring
  rw [h2] at h1
  set y := revMap (bk W t) (t - s) z with hy
  have hyH : y ∈ QuantumZipper.H :=
    lt_of_lt_of_le hz (im_le_im_revMap _ hVc z hz (sub_nonneg.2 hst))
  rw [h1, ← inv_eq hW hW0 hs hyH]
  exact (N37_3.isConformal_lchart hW hW0 hs).2.2 y hyH

/-- The logarithm of the derivative along the reverse flow. -/
def lg (V : ℝ → ℝ) (a b : ℝ) (z : ℂ) : ℂ := ∫ r in a..b, 2 / (revMap V r z) ^ 2

theorem cont_int {V : ℝ → ℝ} (hV : Continuous V) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    ContinuousOn (fun r => 2 / (revMap V r z) ^ 2) (Ici 0) := by
  refine continuousOn_const.div ((continuousOn_revMap_time V hV z hz).pow 2) fun r hr => pow_ne_zero _ ?_
  intro h
  have h1 := lt_of_lt_of_le hz (im_le_im_revMap V hV z hz hr)
  rw [h] at h1
  simp at h1

theorem lg_ii {V : ℝ → ℝ} (hV : Continuous V) {z : ℂ} (hz : z ∈ QuantumZipper.H) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (fun r => 2 / (revMap V r z) ^ 2) volume a b :=
  ((cont_int hV hz).mono fun _ hx => (le_min ha hb).trans hx.1).intervalIntegrable

theorem logTerm_eq (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) : N37_3.logTerm W t z = -(lg (bk W t) 0 t z).im := by
  unfold N37_3.logTerm logDerivFwd lg
  rw [Complex.neg_im, neg_inj]
  congr 1
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun r => 2 / (revMap (bk W t) r z) ^ 2) t
  rw [sub_self, sub_zero] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [fwd_inv hW hW0 hs.1 hs.2 hz]

/-! ### Estimates -/

theorem two_div_sq_sub_le {a b : ℂ} {δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a.im) (hb : δ ≤ b.im) :
    ‖2 / a ^ 2 - 2 / b ^ 2‖ ≤ 4 / δ ^ 3 * ‖a - b‖ := by
  have ha' : δ ≤ ‖a‖ := ha.trans (Complex.im_le_norm a)
  have hb' : δ ≤ ‖b‖ := hb.trans (Complex.im_le_norm b)
  have ha0 : a ≠ 0 := norm_pos_iff.1 (hδ.trans_le ha')
  have hb0 : b ≠ 0 := norm_pos_iff.1 (hδ.trans_le hb')
  have e : 2 / a ^ 2 - 2 / b ^ 2 = -(2 * (a - b) * (1 / (a * b ^ 2) + 1 / (a ^ 2 * b))) := by
    field_simp; ring
  have h1 : ‖1 / (a * b ^ 2)‖ ≤ 1 / δ ^ 3 := by
    rw [norm_div, norm_one, norm_mul, norm_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc δ ^ 3 = δ * δ ^ 2 := by ring
      _ ≤ _ := mul_le_mul ha' (pow_le_pow_left₀ hδ.le hb' 2) (by positivity) (norm_nonneg _)
  have h2 : ‖1 / (a ^ 2 * b)‖ ≤ 1 / δ ^ 3 := by
    rw [norm_div, norm_one, norm_mul, norm_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc δ ^ 3 = δ ^ 2 * δ := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hδ.le ha' 2) hb' hδ.le (by positivity)
  rw [e, norm_neg, norm_mul, norm_mul, Complex.norm_two]
  calc 2 * ‖a - b‖ * ‖1 / (a * b ^ 2) + 1 / (a ^ 2 * b)‖ ≤ 2 * ‖a - b‖ * (1 / δ ^ 3 + 1 / δ ^ 3) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
    _ = _ := by ring

theorem norm_two_div_sq_le {a : ℂ} {δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a.im) : ‖2 / a ^ 2‖ ≤ 2 / δ ^ 2 := by
  have ha' : δ ≤ ‖a‖ := ha.trans (Complex.im_le_norm a)
  rw [norm_div, norm_pow, Complex.norm_two]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hδ.le ha' 2)

variable {V V' : ℝ → ℝ} {z z' : ℂ} {δ ε T : ℝ}

theorem rev_near (hV : Continuous V) (hV' : Continuous V') (hδ : 0 < δ) (hz : δ ≤ z.im) (hz' : δ ≤ z'.im)
    {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) (h : ∀ s ∈ Icc 0 T, |V s - V' s| ≤ ε) :
    ‖revMap V r z - revMap V' r z'‖ ≤ (‖z - z'‖ + ε) * Real.exp (2 * T / δ ^ 2) := by
  obtain ⟨u, hu⟩ := exists_isReverseSol V hV z (hδ.trans_le hz) r hr
  obtain ⟨u', hu'⟩ := exists_isReverseSol V' hV' z' (hδ.trans_le hz') r hr
  rw [revMap_eq V hV z hr le_rfl hu, revMap_eq V' hV' z' hr le_rfl hu']
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 0 ⟨le_rfl, hr.trans hrT⟩)
  refine (norm_isReverseSol_sub_le hδ hr hu hu' hz hz' fun s hs => h s ⟨hs.1, hs.2.trans hrT⟩).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (add_nonneg (norm_nonneg _) hε)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem lg_near (hV : Continuous V) (hV' : Continuous V') (hδ : 0 < δ) (hz : δ ≤ z.im) (hz' : δ ≤ z'.im)
    (hT : 0 ≤ T) (h : ∀ s ∈ Icc 0 T, |V s - V' s| ≤ ε) :
    ‖lg V 0 T z - lg V' 0 T z'‖ ≤
      4 / δ ^ 3 * ((‖z - z'‖ + ε) * Real.exp (2 * T / δ ^ 2)) * T := by
  have hzH : z ∈ QuantumZipper.H := hδ.trans_le hz
  have hzH' : z' ∈ QuantumZipper.H := hδ.trans_le hz'
  unfold lg
  rw [← intervalIntegral.integral_sub (lg_ii hV hzH le_rfl hT) (lg_ii hV' hzH' le_rfl hT)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 / δ ^ 3 *
    ((‖z - z'‖ + ε) * Real.exp (2 * T / δ ^ 2))) fun s hs => ?_).trans (by rw [sub_zero, abs_of_nonneg hT])
  rw [uIoc_of_le hT] at hs
  refine (two_div_sq_sub_le hδ (hz.trans (im_le_im_revMap V hV z hzH hs.1.le))
    (hz'.trans (im_le_im_revMap V' hV' z' hzH' hs.1.le))).trans ?_
  exact mul_le_mul_of_nonneg_left (rev_near hV hV' hδ hz hz' hs.1.le hs.2 h) (by positivity)

theorem lg_small (hV : Continuous V) (hδ : 0 < δ) (hz : δ ≤ z.im) (hT : 0 ≤ T) :
    ‖lg V 0 T z‖ ≤ 2 / δ ^ 2 * T := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / δ ^ 2) fun s hs => ?_).trans
    (by rw [sub_zero, abs_of_nonneg hT])
  rw [uIoc_of_le hT] at hs
  exact norm_two_div_sq_le hδ (hz.trans (im_le_im_revMap V hV z (hδ.trans_le hz) hs.1.le))

/-- For short times the reverse flow is close to the identity. -/
theorem rev_small (hV : Continuous V) (hδ : 0 < δ) (hz : δ ≤ z.im) (hT : 0 ≤ T) (h : |V T| ≤ ε) :
    ‖revMap V T z - z‖ ≤ ε + 2 / δ * T := by
  obtain ⟨u, hu⟩ := exists_isReverseSol V hV z (hδ.trans_le hz) T hT
  rw [revMap_eq V hV z hT le_rfl hu, (hu.2 T ⟨hT, le_rfl⟩).2]
  have h1 : ‖∫ s in (0 : ℝ)..T, 2 / u s‖ ≤ 2 / δ * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / δ) fun s hs => ?_).trans
      (by rw [sub_zero, abs_of_nonneg hT])
    rw [uIoc_of_le hT] at hs
    have h2 := (hz.trans (isReverseSol_im_ge hu ⟨hs.1.le, hs.2⟩)).trans (Complex.im_le_norm _)
    rw [norm_div, Complex.norm_two]
    exact div_le_div_of_nonneg_left (by norm_num) hδ h2
  rw [show z - (V T : ℂ) - (∫ s in (0 : ℝ)..T, 2 / u s) - z = -(V T : ℂ) - ∫ s in (0 : ℝ)..T, 2 / u s by ring]
  refine (norm_sub_le _ _).trans (add_le_add ?_ h1)
  rw [norm_neg, Complex.norm_real]
  exact h

/-! ### Convergence -/

/-- An estimate for the values gives continuous convergence. -/
theorem cv_of_bound {E : Type} [NormedAddCommGroup E] {fn : ℕ → ℂ → E} {f : ℂ → E} (C : ℝ → ℝ)
    (hC : ∀ δ > 0, 0 ≤ C δ)
    (h : ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z z' : ℂ, δ ≤ z.im → δ ≤ z'.im →
      ‖fn n z' - f z‖ ≤ C δ * (‖z' - z‖ + ε)) : CV IGBlueprint.H fn f := by
  intro z hz
  have hz2 : 0 < z.im := hz
  set d := z.im / 2 with hd
  have hd0 : 0 < d := half_pos hz2
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hCd := hC d hd0
  set e := η / (2 * (C d + 1)) with he
  have he0 : 0 < e := by positivity
  have h2 : ∀ᶠ y in 𝓝 z, d < y.im :=
    (Complex.continuous_im.tendsto z).eventually (lt_mem_nhds (half_lt_self hz2))
  filter_upwards [prod_mem_prod (h d hd0 e he0) (inter_mem h2 (Metric.ball_mem_nhds z he0))] with p hp
  rw [dist_eq_norm]
  have h3 : ‖p.2 - z‖ < e := by rw [← dist_eq_norm]; exact hp.2.2
  have h4 : C d * (‖p.2 - z‖ + e) ≤ C d * (2 * e) := mul_le_mul_of_nonneg_left (by linarith) hCd
  have h5 : 2 * (C d + 1) * e = η := by rw [he]; field_simp
  refine lt_of_le_of_lt ((hp.1 z p.2 (half_le_self hz2.le) hp.2.1.le).trans h4) ?_
  nlinarith

variable {Wn : ℕ → ℝ → ℝ}

/-- **Converging drivers.** -/
theorem unz_drivers (hW : Continuous W) (hW0 : W 0 = 0) (hWn : ∀ n, Continuous (Wn n))
    (hWn0 : ∀ n, Wn n 0 = 0) (ht : 0 ≤ t)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc 0 t, |Wn n s - W s| ≤ ε) :
    CV IGBlueprint.H (fun n => fwdMapInv (Wn n) t) (fwdMapInv W t) ∧
      CV IGBlueprint.H (fun n => N37_3.logTerm (Wn n) t) (N37_3.logTerm W t) := by
  have key : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc 0 t, |bk (Wn n) t s - bk W t s| ≤ ε := fun ε hε => by
    filter_upwards [h (ε / 2) (half_pos hε)] with n hn s hs
    have h1 := hn (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 := hn t ⟨ht, le_rfl⟩
    unfold bk
    rw [show Wn n (t - s) - Wn n t - (W (t - s) - W t) = (Wn n (t - s) - W (t - s)) - (Wn n t - W t) by ring]
    exact (abs_sub _ _).trans (by linarith)
  constructor
  · refine cv_of_bound (fun δ => Real.exp (2 * t / δ ^ 2)) (fun _ _ => (Real.exp_pos _).le)
      fun δ hδ ε hε => ?_
    filter_upwards [key ε hε] with n hn z z' hz hz'
    rw [inv_eq hW hW0 ht (hδ.trans_le hz), inv_eq (hWn n) (hWn0 n) ht (hδ.trans_le hz'), mul_comm]
    exact rev_near (continuous_bk (hWn n) t) (continuous_bk hW t) hδ hz' hz ht le_rfl hn
  · refine cv_of_bound (fun δ => 4 / δ ^ 3 * Real.exp (2 * t / δ ^ 2) * t) (fun _ _ => by positivity)
      fun δ hδ ε hε => ?_
    filter_upwards [key ε hε] with n hn z z' hz hz'
    rw [logTerm_eq hW hW0 ht (hδ.trans_le hz), logTerm_eq (hWn n) (hWn0 n) ht (hδ.trans_le hz')]
    have h1 := lg_near (continuous_bk (hWn n) t) (continuous_bk hW t) hδ hz' hz ht hn
    rw [← neg_sub', norm_neg, ← Complex.sub_im]
    refine ((Complex.abs_im_le_norm _).trans h1).trans (le_of_eq ?_)
    ring

/-- The flow over a longer time. -/
theorem unz_split (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {t' : ℝ} (htt : t ≤ t') {z : ℂ}
    (hz : z ∈ QuantumZipper.H) :
    fwdMapInv W t' z = fwdMapInv W t (revMap (bk W t') (t' - t) z) ∧
      N37_3.logTerm W t' z = N37_3.logTerm W t (revMap (bk W t') (t' - t) z) -
        (lg (bk W t') 0 (t' - t) z).im := by
  have hV := continuous_bk hW t'
  have h0 : 0 ≤ t' - t := sub_nonneg.2 htt
  set y := revMap (bk W t') (t' - t) z with hy
  have hyH : y ∈ QuantumZipper.H := lt_of_lt_of_le hz (im_le_im_revMap _ hV z hz h0)
  have h2 : (fun r => bk W t' (t' - t + r) - bk W t' (t' - t)) = bk W t := by
    funext r
    unfold bk
    rw [show t' - (t' - t + r) = t - r by ring, show t' - (t' - t) = t by ring]
    ring
  have h3 : ∀ r, 0 ≤ r → revMap (bk W t') (t' - t + r) z = revMap (bk W t) r y := fun r hr => by
    rw [revMap_add (bk W t') hV z hz h0 hr, h2]
  constructor
  · rw [inv_eq hW hW0 (ht.trans htt) hz, inv_eq hW hW0 ht hyH, ← h3 t ht, sub_add_cancel]
  · rw [logTerm_eq hW hW0 (ht.trans htt) hz, logTerm_eq hW hW0 ht hyH]
    have h4 : lg (bk W t') 0 t' z = lg (bk W t') 0 (t' - t) z + lg (bk W t) 0 t y := by
      unfold lg
      rw [← intervalIntegral.integral_add_adjacent_intervals (lg_ii hV hz le_rfl h0)
        (lg_ii hV hz h0 (ht.trans htt))]
      congr 1
      have h5 := intervalIntegral.integral_comp_add_left (a := 0) (b := t)
        (fun r => 2 / (revMap (bk W t') r z) ^ 2) (t' - t)
      rw [add_zero, sub_add_cancel] at h5
      rw [← h5]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      simp only [h3 s hs.1]
    rw [h4, Complex.add_im]
    ring

/-- **Converging times.** -/
theorem unz_times (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {tn : ℕ → ℝ} (htn : ∀ n, t ≤ tn n)
    (h : Tendsto tn atTop (𝓝 t)) :
    CV IGBlueprint.H (fun n => fwdMapInv W (tn n)) (fwdMapInv W t) ∧
      CV IGBlueprint.H (fun n => N37_3.logTerm W (tn n)) (N37_3.logTerm W t) := by
  have h1 : Tendsto (fun n => tn n - t) atTop (𝓝 0) := by simpa using h.sub_const t
  have h2 : Tendsto (fun n => |bk W (tn n) (tn n - t)|) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => |W t - W (tn n)|) atTop (𝓝 |W t - W t|) :=
      (tendsto_const_nhds.sub ((hW.tendsto t).comp h)).abs
    rw [sub_self, abs_zero] at h3
    refine h3.congr fun n => ?_
    unfold bk
    rw [sub_sub_cancel]
  have hV := fun n => continuous_bk hW (tn n)
  have hy : CV IGBlueprint.H (fun n => revMap (bk W (tn n)) (tn n - t)) id := by
    refine cv_of_bound (fun _ => 1) (fun _ _ => zero_le_one) fun δ hδ ε hε => ?_
    have h4 : Tendsto (fun n => |bk W (tn n) (tn n - t)| + 2 / δ * (tn n - t)) atTop (𝓝 0) := by
      simpa using h2.add (h1.const_mul (2 / δ))
    filter_upwards [h4.eventually (gt_mem_nhds hε)] with n hn z z' hz hz'
    have h5 := rev_small (hV n) hδ hz' (sub_nonneg.2 (htn n)) le_rfl
    rw [one_mul, show revMap (bk W (tn n)) (tn n - t) z' - id z =
      (revMap (bk W (tn n)) (tn n - t) z' - z') + (z' - z) by simp]
    exact (norm_add_le _ _).trans (by linarith)
  have hl : CV IGBlueprint.H (fun n z => (lg (bk W (tn n)) 0 (tn n - t) z).im) fun _ => (0 : ℝ) := by
    refine cv_of_bound (fun δ => 2 / δ ^ 2) (fun _ _ => by positivity) fun δ hδ ε hε => ?_
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn z z' hz hz'
    rw [sub_zero]
    refine ((Complex.abs_im_le_norm _).trans (lg_small (hV n) hδ hz' (sub_nonneg.2 (htn n)))).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (z' - z)]) (by positivity)
  have c1 : ContinuousOn (fwdMapInv W t) IGBlueprint.H :=
    (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).continuousOn
  have c2 : ContinuousOn (N37_3.logTerm W t) IGBlueprint.H := N37_3.continuousOn_logTerm hW hW0 ht
  have hc : ∀ {E : Type} [TopologicalSpace E] {f : ℂ → E}, ContinuousOn f IGBlueprint.H →
      CV IGBlueprint.H (fun _ : ℕ => f) f := fun hf z hz =>
    (hf.continuousAt (isOpen_H.mem_nhds hz)).tendsto.comp tendsto_snd
  constructor
  · exact ((hc c1).comp_cv hy (mapsTo_id _)).congr isOpen_H
      (fun n z hz => ((unz_split hW hW0 ht (htn n) hz).1).symm) fun _ _ => rfl
  · have h6 := (((hc c2).comp_cv hy (mapsTo_id _)).prod hl).comp (Φ := fun p : ℝ × ℝ => p.1 - p.2)
      (by fun_prop)
    exact h6.congr isOpen_H (fun n z hz => ((unz_split hW hW0 ht (htn n) hz).2).symm) fun z _ => by simp

end IGBlueprint.Lib.N40_1Fin
