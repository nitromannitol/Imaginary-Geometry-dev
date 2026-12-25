import MoT.S06O2E
import MoT.S03F1E
import MoT.S06O1

/-!
# O2, part R: a free field in the strip chart is a rough Gaussian field plus a logarithmic function
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## The kernels -/

/-- `K(F z, F w)` on the strip, zero elsewhere. -/
def pk (F : ℂ → ℂ) (K : ℂ → ℂ → ℝ) (z w : ℂ) : ℝ :=
  (stripArea ×ˢ stripArea).indicator (fun p : ℂ × ℂ => K (F p.1) (F p.2)) (z, w)

theorem pk_eq {F : ℂ → ℂ} {K : ℂ → ℂ → ℝ} {z w : ℂ} (hz : z ∈ stripArea) (hw : w ∈ stripArea) :
    pk F K z w = K (F z) (F w) := indicator_of_mem (mk_mem_prod hz hw) _

theorem measurable_pk {F : ℂ → ℂ} {K : ℂ → ℂ → ℝ} (hF : ContinuousOn F stripArea) (hK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry (pk F K)) := by
  have hs := S06O1.isOpen_strip.measurableSet
  set F' : ℂ → ℂ := stripArea.piecewise F fun _ => (0 : ℂ)
  have hF' : Measurable F' := hF.measurable_piecewise continuousOn_const hs
  have e : Function.uncurry (pk F K) = (stripArea ×ˢ stripArea).indicator fun p : ℂ × ℂ => K (F' p.1) (F' p.2) := by
    funext p
    obtain ⟨z, w⟩ := p
    show pk F K z w = _
    unfold pk
    by_cases h : (z, w) ∈ stripArea ×ˢ stripArea
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [F', piecewise_eq_of_mem _ _ _ h.1, piecewise_eq_of_mem _ _ _ h.2]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  rw [e]
  exact (hK.comp ((hF'.comp measurable_fst).prodMk (hF'.comp measurable_snd))).indicator (hs.prod hs)

theorem measurable_kerC : Measurable (Function.uncurry S03F1.kerC) := by
  unfold S03F1.kerC Function.uncurry; fun_prop

theorem measurable_kerH : Measurable (Function.uncurry S03F1.kerH) := by
  have h1 : Measurable fun p : ℂ × ℂ => Real.log ‖p.1 - star p.2‖ :=
    Real.measurable_log.comp (continuous_fst.sub (continuous_star.comp continuous_snd)).norm.measurable
  unfold S03F1.kerH Function.uncurry; fun_prop

theorem measurable_kerD : Measurable (Function.uncurry S03F1.kerD) := by
  have h1 : Measurable fun p : ℂ × ℂ => Real.log ‖1 - p.1 * star p.2‖ :=
    Real.measurable_log.comp (continuous_const.sub (continuous_fst.mul (continuous_star.comp continuous_snd))).norm.measurable
  unfold S03F1.kerD Function.uncurry; fun_prop

theorem measurable_latH : Measurable (Function.uncurry latH) := by
  have h1 : Measurable fun p : ℂ × ℂ => Real.log ‖p.1 - star p.2‖ :=
    Real.measurable_log.comp (continuous_fst.sub (continuous_star.comp continuous_snd)).norm.measurable
  unfold latH Function.uncurry; fun_prop

theorem rough_pk {U : Window} {K : ℂ → ℂ → ℝ} (hM : S03F1.Model U K) {F : ℂ → ℂ} (hF : Conf F quantumStrip U)
    (hC : F '' stripArea ≠ univ) : ∃ C θ, Rough (pk F K) C θ := by
  have hd : DifferentiableOn ℂ F stripArea := by have := hF.diff; rwa [points_strip] at this
  have hi : InjOn F stripArea := by have := hF.inj; rwa [points_strip] at this
  have hm : ∀ z ∈ stripArea, F z ∈ points U := fun z hz => hF.maps (by rwa [points_strip])
  obtain ⟨k, hD⟩ := S06O1.distortion_strip hd hi hC
  have h1 := (logG_sub hD hd).logKer
  cases hM with
  | plane =>
    exact (h1.congr fun t t' p hp => pk_eq (pt2_strip hp.1) (pt2_strip hp.2)).rough (measurable_pk hd.continuousOn measurable_kerC)
  | half =>
    have h2 := (logG_conj hD hd fun z hz => S03F1.mem_half.1 (hm z hz)).logKer
    exact ((h1.add h2).congr fun t t' p hp => by
      rw [pk_eq (pt2_strip hp.1) (pt2_strip hp.2)]; unfold S03F1.kerH; ring).rough (measurable_pk hd.continuousOn measurable_kerH)
  | disk =>
    have h2 := (logG_disk hD hd fun z hz => S03F1.mem_disk.1 (hm z hz)).logKer
    exact ((h1.add h2).congr fun t t' p hp => by
      rw [pk_eq (pt2_strip hp.1) (pt2_strip hp.2)]; unfold S03F1.kerD; ring).rough (measurable_pk hd.continuousOn measurable_kerD)

theorem conf_exp : Conf Complex.exp quantumStrip hWin := by
  refine ⟨Complex.differentiable_exp.differentiableOn, fun z hz w hw h => ?_, fun z hz => ?_⟩
  · have h1 := mem_strip.1 hz
    have h2 := mem_strip.1 hw
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [Real.pi_pos]) h1.2.le (by linarith [Real.pi_pos]) h2.2.le h
  · have h1 := mem_strip.1 hz
    rw [S03F1.mem_half, Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2)

theorem exp_strip_ne : Complex.exp '' stripArea ≠ univ := fun h => by
  obtain ⟨z, -, hz⟩ := (h.symm ▸ mem_univ (0 : ℂ) : (0 : ℂ) ∈ Complex.exp '' stripArea)
  exact Complex.exp_ne_zero z hz

theorem logKer_max : LogKer (fun z w => 2 * max z.re w.re) 2 := by
  refine ⟨by norm_num, fun R hR t t' ht ht' p hp hne => ?_, fun R hR a a' b ha ha' hb p hp hne => ?_⟩
  · have hL := lu_nonneg hp
    show |2 * max t t'| ≤ _
    rw [abs_mul, abs_two]
    have : |max t t'| ≤ R := by
      rw [abs_le] at ht ht' ⊢
      exact ⟨ht.1.trans (le_max_left _ _), max_le ht.2 ht'.2⟩
    linarith
  · have hL := lu_nonneg hp
    show |2 * max a b - 2 * max a' b| ≤ _
    rw [← mul_sub, abs_mul, abs_two, mul_comm]
    refine mul_le_mul (abs_max_sub_max_le_abs a a' b) ?_ (by norm_num) (abs_nonneg _)
    linarith [Real.add_one_le_exp (2 * (R + lu p))]

theorem rough_lat : ∃ C θ, Rough (pk Complex.exp latH) C θ := by
  have hd : DifferentiableOn ℂ Complex.exp stripArea := Complex.differentiable_exp.differentiableOn
  have hi : InjOn Complex.exp stripArea := by have := conf_exp.inj; rwa [points_strip] at this
  have hm : ∀ z ∈ stripArea, 0 < (Complex.exp z).im := fun z hz => S03F1.mem_half.1 (conf_exp.maps (by rwa [points_strip]))
  obtain ⟨k, hD⟩ := S06O1.distortion_strip hd hi exp_strip_ne
  have h := ((logG_sub hD hd).logKer.add (logG_conj hD hd hm).logKer).add logKer_max
  refine (h.congr fun t t' p hp => ?_).rough (measurable_pk hd.continuousOn measurable_latH)
  rw [pk_eq (pt2_strip hp.1) (pt2_strip hp.2)]
  unfold latH
  have e : Real.log (max ‖Complex.exp (pt2 t p.1)‖ ‖Complex.exp (pt2 t' p.2)‖) = max (pt2 t p.1).re (pt2 t' p.2).re := by
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_monotone.map_max, Real.log_exp]
  rw [e]; ring

/-! ## The pin -/

theorem Rough.pin {K : ℂ → ℂ → ℝ} {C θ : ℝ} (hK : Rough K C θ) {a : ℂ → ℝ} (ha : Measurable a) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ t, ∀ y ∈ Ioo 0 π, |a (pt2 t y)| ≤ A * (1 + |t|) * dep y ^ (-(1 / 8) : ℝ)) (c₀ : ℝ) :
    Rough (fun z w => K z w - a z - a w + c₀) (C + 4 * A + |c₀|) θ := by
  have h0 := abs_nonneg c₀
  have hC := hK.one_le
  refine ⟨?_, by linarith, hK.pos, hK.le_one, fun R hR t t' ht ht' p hp hne => ?_,
    fun R hR x x' b b' hx hx' hb1 hb2 τ hτ hτ1 h1 h2 p hp hne => ?_⟩
  · exact ((hK.meas.sub (ha.comp measurable_fst)).sub (ha.comp measurable_snd)).add_const c₀
  · have hu := uu_pos hp.1 hp.2 hne
    set u := uu p.1 p.2 ^ (-(1 / 8) : ℝ)
    have hu1 : 1 ≤ u := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu (uu_le_one hp) (by norm_num)
    have key : ∀ s, |s| ≤ R → ∀ y ∈ Ioo 0 π, uu p.1 p.2 ≤ dep y → |a (pt2 s y)| ≤ 2 * A * R * u := fun s hs y hy huy => by
      refine (hb s y hy).trans ?_
      have : dep y ^ (-(1 / 8) : ℝ) ≤ u := Real.rpow_le_rpow_of_nonpos hu huy (by norm_num)
      have h9 : 0 ≤ dep y ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg (dep_pos hy).le _
      calc A * (1 + |s|) * dep y ^ (-(1 / 8) : ℝ) ≤ A * (2 * R) * u := by gcongr; linarith
        _ = _ := by ring
    have e1 := hK.size R hR t t' ht ht' p hp hne
    have e2 := key t ht p.1 hp.1 (uu_le_dep hp.1 hp.2)
    have e3 := key t' ht' p.2 hp.2 (uu_le_dep' hp)
    have e4 : |c₀| ≤ |c₀| * R * u := by
      have : 1 ≤ R * u := by nlinarith
      rw [mul_assoc]; exact le_mul_of_one_le_right h0 this
    calc |K (pt2 t p.1) (pt2 t' p.2) - a (pt2 t p.1) - a (pt2 t' p.2) + c₀|
        ≤ |K (pt2 t p.1) (pt2 t' p.2)| + |a (pt2 t p.1)| + |a (pt2 t' p.2)| + |c₀| :=
          (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)) _)
      _ ≤ C * R * u + 2 * A * R * u + 2 * A * R * u + |c₀| * R * u := by linarith
      _ = _ := by ring
  · have e := hK.incr R hR x x' b b' hx hx' hb1 hb2 τ hτ hτ1 h1 h2 p hp hne
    have hu := uu_pos hp.1 hp.2 hne
    have : C * Real.exp (C * R) ≤ (C + 4 * A + |c₀|) * Real.exp ((C + 4 * A + |c₀|) * R) := by
      gcongr <;> linarith
    calc _ = |K (pt2 x p.1) (pt2 b p.2) - K (pt2 x' p.1) (pt2 b p.2) - (K (pt2 x p.1) (pt2 b' p.2) - K (pt2 x' p.1) (pt2 b' p.2))| := by
          congr 1; ring
      _ ≤ _ := e.trans (by gcongr)

/-- The integrable function of the difference of the heights. -/
def wv (u : ℝ) : ℝ := (Ioo (-π) π).indicator (fun u => 1 + |u| ^ (-(1 / 8) : ℝ)) u

theorem integrable_wv : Integrable wv := by
  refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
  have h1 : IntervalIntegrable (fun y : ℝ => |y| ^ (-(1 / 8) : ℝ)) volume (-π) π := by
    have h0 : IntervalIntegrable (fun y : ℝ => |y| ^ (-(1 / 8) : ℝ)) volume 0 π :=
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 8)) (by norm_num)).congr
        fun y hy => by rw [uIoc_of_le Real.pi_pos.le] at hy; simp only [abs_of_pos hy.1]
    have h2 : IntervalIntegrable (fun y : ℝ => |y| ^ (-(1 / 8) : ℝ)) volume (-π) 0 := by
      have := (h0.comp_sub_left 0).symm
      simpa using this
    exact h2.trans h0
  exact (integrableOn_const (by simp)).add
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).1 h1)

theorem wv_nonneg (u : ℝ) : 0 ≤ wv u := indicator_nonneg (fun _ _ => by positivity) _

/-- The potential of a product test. -/
theorem Rough.pot {K : ℂ → ℂ → ℝ} {C θ : ℝ} (hK : Rough K C θ) {f q : ℝ → ℝ} (hf : Hor f) (hq : Ver q) {M : ℝ}
    (hM : ∀ y, |q y| ≤ M) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t, ∀ y ∈ Ioo 0 π,
      |S03F1.potT K (prodTest f q) (pt2 t y)| ≤ A * (1 + |t|) * dep y ^ (-(1 / 8) : ℝ) := by
  obtain ⟨R₀, hR₀, hfR⟩ := hf.exists_bound
  obtain ⟨a, ha, hqa⟩ := hq.edge
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hC := hK.one_le
  have hfi : Integrable f := hf.smooth.continuous.integrable_of_hasCompactSupport hf.cpt
  set a' := min 1 a
  have ha' : 0 < a' := lt_min one_pos ha
  set A₁ := M * a' ^ (-(1 / 8) : ℝ)
  have hA₁ : 0 ≤ A₁ := by positivity
  set N := ∫ t, |f t|
  have hN : 0 ≤ N := integral_nonneg fun _ => abs_nonneg _
  set W := ∫ u, wv u
  have hW : 0 ≤ W := integral_nonneg wv_nonneg
  refine ⟨N * (C * (1 + R₀) * A₁ * W), by positivity, fun t y hy => ?_⟩
  have hdy : 0 < dep y ^ (-(1 / 8) : ℝ) := Real.rpow_pos_of_pos (dep_pos hy) _
  set B := C * (1 + R₀) * (1 + |t|) * dep y ^ (-(1 / 8) : ℝ) * A₁
  have hB : 0 ≤ B := by positivity
  unfold S03F1.potT
  rw [integral_complex, ← Real.norm_eq_abs]
  have hI : Integrable (fun p : ℝ × ℝ => |f p.1| * (B * wv (y - p.2))) :=
    hfi.abs.mul_prod ((integrable_wv.comp_sub_left y).const_mul B)
  have hval : ∫ p : ℝ × ℝ, |f p.1| * (B * wv (y - p.2)) = N * (B * W) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod_mul (fun t => |f t|) (fun s => B * wv (y - s)), integral_const_mul,
      integral_sub_left_eq_self (fun u => wv u) volume y]
  refine (norm_integral_le_of_norm_le hI ?_).trans (le_of_eq (by rw [hval]; simp only [B]; ring))
  have hne : ∀ᵐ p : ℝ × ℝ, p.2 ≠ y := by
    have h1 : ∀ᵐ s : ℝ, s ≠ y := by rw [ae_iff]; simp
    exact Measure.quasiMeasurePreserving_snd.ae h1
  filter_upwards [hne] with p hp
  rw [prodTest_apply hf hq]
  show ‖K (pt2 t y) (pt2 p.1 p.2) * (f p.1 * q p.2)‖ ≤ _
  have hr : 0 ≤ |f p.1| * (B * wv (y - p.2)) := mul_nonneg (abs_nonneg _) (mul_nonneg hB (wv_nonneg _))
  by_cases h1 : f p.1 = 0
  · rw [h1, zero_mul, mul_zero, norm_zero, abs_zero, zero_mul]
  by_cases h2 : q p.2 = 0
  · rw [h2, mul_zero, mul_zero, norm_zero]; exact hr
  have ht' : |p.1| ≤ R₀ := by by_contra h; exact h1 (hfR _ (not_le.1 h))
  have hya : a ≤ p.2 ∧ p.2 ≤ π - a := by
    constructor
    · by_contra h; exact h2 (hqa _ (Or.inl (not_le.1 h)))
    · by_contra h; exact h2 (hqa _ (Or.inr (not_le.1 h)))
  have hy' : p.2 ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
  have hdd : a' ≤ dep p.2 := min_le_min_left _ (le_min hya.1 (by linarith))
  have hs := hK.size (1 + |t| + R₀) (by linarith [abs_nonneg t]) t p.1 (by linarith) (by linarith [abs_nonneg t]) (y, p.2)
    ⟨hy, hy'⟩ (Ne.symm hp)
  have hd : 0 < |y - p.2| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hp))
  have hmem : y - p.2 ∈ Ioo (-π) π := ⟨by linarith [hy.1, hy'.2], by linarith [hy.2, hy'.1]⟩
  have hu : uu y p.2 ^ (-(1 / 8) : ℝ) ≤ dep y ^ (-(1 / 8) : ℝ) * a' ^ (-(1 / 8) : ℝ) * wv (y - p.2) := by
    have h3 : 0 < min 1 |y - p.2| := lt_min one_pos hd
    unfold uu
    rw [Real.mul_rpow (mul_pos (dep_pos hy) (dep_pos hy')).le h3.le, Real.mul_rpow (dep_pos hy).le (dep_pos hy').le,
      wv, indicator_of_mem hmem]
    have h4 : (min 1 |y - p.2|) ^ (-(1 / 8) : ℝ) ≤ 1 + |y - p.2| ^ (-(1 / 8) : ℝ) := by
      have := min_rpow_le (p := 1 / 8) one_pos hd
      rwa [Real.one_rpow] at this
    have h5 : dep p.2 ^ (-(1 / 8) : ℝ) ≤ a' ^ (-(1 / 8) : ℝ) := Real.rpow_le_rpow_of_nonpos ha' hdd (by norm_num)
    gcongr
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hRR : 1 + |t| + R₀ ≤ (1 + R₀) * (1 + |t|) := by nlinarith [abs_nonneg t]
  have hwv := wv_nonneg (y - p.2)
  have h6 : |K (pt2 t y) (pt2 p.1 p.2)| ≤ C * ((1 + R₀) * (1 + |t|)) * (dep y ^ (-(1 / 8) : ℝ) * a' ^ (-(1 / 8) : ℝ) * wv (y - p.2)) :=
    hs.trans (by
      have h9 : 0 ≤ uu y p.2 ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg (uu_nonneg hy hy') _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hRR (by linarith)) hu h9 (by positivity))
  calc |K (pt2 t y) (pt2 p.1 p.2)| * (|f p.1| * |q p.2|)
      ≤ C * ((1 + R₀) * (1 + |t|)) * (dep y ^ (-(1 / 8) : ℝ) * a' ^ (-(1 / 8) : ℝ) * wv (y - p.2)) * (|f p.1| * M) := by
        gcongr; exact hM _
    _ = _ := by simp only [B, A₁]; ring

end MoT.S06O2
