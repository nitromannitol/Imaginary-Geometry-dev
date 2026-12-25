import MoT.S15A1F

/-!
# 15.A1, part G: the density, and the mean number of labels before a point

`dens`: `∫_{x_v}^q C f_v'(x) f_v(x)^{-p} dx = f_v(q)^{1-p} mm 1` for `C = Cst = (1-p) mm 1`. `labels`: the labels `s > v` with `x_s < q` are those of the driver after `T_v` for the image
of `q`. `past_mean`: hence their mean, given the past of `T_v`, is `f_v(q)^{1-p} mm 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A1

open MoT.S15A22 MoT.Sk15 MoT.S08A MoT.Anc
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {w : Dr} {γ W : ℝ} {T t s v r c : ℝ≥0} {a : Stage} {ℓ : Stage → ℝ≥0 → ℝ≥0} {q β : ℝ}

theorem two_bet (γ W : ℝ) : 2 * bet γ W = 1 - 2 * W / γ ^ 2 := by unfold bet; ring

/-- The constant of 15.A1. -/
def Cst (γ W : ℝ) : ℝ := 2 * bet γ W * (mm γ W 1).toReal

/-- The density of 15.A1. -/
def den (γ W : ℝ) (ℓ : Stage → ℝ≥0 → ℝ≥0) (a : Stage) (v : ℝ≥0) (x : ℝ) : ℝ :=
  Cst γ W * deriv (contactChart ℓ a v) x * contactChart ℓ a v x ^ (-(2 * W / γ ^ 2))

theorem gp_x (h : Gd β ℓ a) (v : ℝ≥0) : gp (cX ℓ a v) (drv a) (cT ℓ a v) = 0 := by
  rcases (cX_nonneg h v).eq_or_lt with h0 | h0
  · rw [← h0]; exact sub_self _
  · exact gp_cT_dead h h0 le_rfl

theorem gp_contact (h : Gd β ℓ a) (v : ℝ≥0) (x : ℝ) : gp x (drv a) (cT ℓ a v) = im x (drv a) (cT ℓ a v) - drv a (cT ℓ a v) := by
  rw [gp_apply, im_contact h.chord (cT_mem h v)]

theorem gp_deriv (h : Gd β ℓ a) {x : ℝ} (hx : cX ℓ a v < x) :
    HasDerivAt (fun y => gp y (drv a) (cT ℓ a v)) (Lib.N6_1.dflow (rl (drv a)) x (cT ℓ a v)) x := by
  have hx0 := (cX_nonneg h v).trans_lt hx
  simp only [gp_contact h]
  exact (hasDerivAt_im hx0 (alive_of_gp hx0 (gp_cT_live h hx))).sub_const _

theorem gp_live_pos (h : Gd β ℓ a) {x : ℝ} (hx : cX ℓ a v < x) : 0 < gp x (drv a) (cT ℓ a v) :=
  lt_of_le_of_ne (gp_nonneg ((cX_nonneg h v).trans hx.le) _ _) (gp_cT_live h hx).symm

theorem gp_cont (h : Gd β ℓ a) (q : ℝ) : ContinuousOn (fun y => gp y (drv a) (cT ℓ a v)) (Icc (cX ℓ a v) q) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | h1
  · refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    have h2 : Tendsto (fun n => gp (up n (cX ℓ a v)) (drv a) (cT ℓ a v)) atTop (𝓝 0) := by
      have h3 := (tendsto_im_up (cX ℓ a v) (drv a) (cT ℓ a v)).sub_const (drv a (cT ℓ a v))
      rw [← gp_contact h, gp_x h] at h3
      simpa only [gp_contact h] using h3
    obtain ⟨n, hn⟩ := (h2.eventually_lt_const hε).exists
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_up n (cX ℓ a v)))] with y hy hy'
    rw [gp_x h, Real.dist_eq, sub_zero, abs_of_nonneg (gp_nonneg ((cX_nonneg h v).trans hy.1) _ _)]
    exact (gp_mono (le_of_lt hy') _ _).trans_lt hn
  · exact (gp_deriv h h1).continuousAt.continuousWithinAt

theorem den_eq (h : Gd β ℓ a) {x : ℝ} (hx : cX ℓ a v < x) : den γ W ℓ a v x =
    Cst γ W * Lib.N6_1.dflow (rl (drv a)) x (cT ℓ a v) * gp x (drv a) (cT ℓ a v) ^ (-(2 * W / γ ^ 2)) := by
  have hd : deriv (contactChart ℓ a v) x = Lib.N6_1.dflow (rl (drv a)) x (cT ℓ a v) := by
    refine ((gp_deriv h hx).congr_of_eventuallyEq ?_).deriv
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [chart_eq h hy, gp_contact h]
  rw [den, hd, chart_eq h hx, gp_contact h]

/-- **The integral of the density up to `q`.** -/
theorem dens (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (h : Gd β ℓ a) (hq : 0 < q) :
    ∫⁻ x in Ioi (cX ℓ a v) ∩ Iio q, ENNReal.ofReal (den γ W ℓ a v x) = mm γ W (gp q (drv a) (cT ℓ a v)) := by
  have hb := (bet_mem hγ.1 hW hW').1
  have hM : ENNReal.ofReal (mm γ W 1).toReal = mm γ W 1 := ENNReal.ofReal_toReal (mm_lt hγ hW hW').ne
  rw [mm_pow hγ.1 hW hW' (gp_nonneg hq.le _ _)]
  rcases le_or_gt q (cX ℓ a v) with h1 | h1
  · rw [show Ioi (cX ℓ a v) ∩ Iio q = ∅ from eq_empty_of_forall_notMem fun x hx => (hx.1.trans hx.2).not_ge h1, Measure.restrict_empty,
      lintegral_zero_measure, gp_cT_dead h hq h1, Real.zero_rpow (by positivity), ENNReal.ofReal_zero, zero_mul]
  · set M := (mm γ W 1).toReal with hMd
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    set g : ℝ → ℝ := fun x => M * gp x (drv a) (cT ℓ a v) ^ (2 * bet γ W) with hg
    have hc : ContinuousOn g (Icc (cX ℓ a v) q) := continuousOn_const.mul ((gp_cont h q).rpow_const fun _ _ => Or.inr (by positivity))
    have hd : ∀ x ∈ Ioo (cX ℓ a v) q, HasDerivAt g (den γ W ℓ a v x) x := fun x hx => by
      have h2 := ((gp_deriv h hx.1).rpow_const (p := 2 * bet γ W) (Or.inl (gp_live_pos h hx.1).ne')).const_mul M
      refine h2.congr_deriv ?_
      rw [den_eq h hx.1, Cst, show 2 * bet γ W - 1 = -(2 * W / γ ^ 2) by rw [two_bet]; ring]; ring
    have h0 : ∀ x ∈ Ioo (cX ℓ a v) q, 0 ≤ den γ W ℓ a v x := fun x hx => by
      rw [den_eq h hx.1, Cst]
      have := (Lib.N6_1.dflow_pos (w := rl (drv a)) x (cT ℓ a v)).le
      have := Real.rpow_nonneg (gp_live_pos h hx.1).le (-(2 * W / γ ^ 2))
      positivity
    have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd h0
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1.le hc hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).2 hi)
    rw [intervalIntegral.integral_of_le h1.le, integral_Ioc_eq_integral_Ioo] at hI
    rw [show Ioi (cX ℓ a v) ∩ Iio q = Ioo (cX ℓ a v) q from rfl, ← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Ioc_self)
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ h0)), hI]
    simp only [hg]
    rw [gp_x h, Real.zero_rpow (by positivity), mul_zero, sub_zero, ENNReal.ofReal_mul hM0, hM, mul_comm]

/-! ## The labels after `v` -/

theorem Gd.ck (h : Gd β ℓ a) : Ck β (drv a) (ℓ a) := by
  have hz := zeros_gap0 h.chord
  exact ⟨hz ▸ h.clock, hz ▸ h.gap⟩

/-- The labels `s > v` with `x_s < q`. -/
theorem labels (h : Gd β ℓ a) (hq : 0 < q) (v : ℝ≥0) :
    ∫⁻ s in Ioi v, (Iio q).indicator 1 (cX ℓ a s) ∂Lev.leb = SS β (gp q (drv a) (cT ℓ a v)) (aft (cT ℓ a v) (drv a)) := by
  set f : ℝ≥0 → ℝ≥0∞ := {s | gp q (drv a) (Tv β s (drv a)) ≠ 0}.indicator 1 with hf
  have hE : MeasurableSet {s | gp q (drv a) (Tv β s (drv a)) ≠ 0} :=
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)) (measurableSet_live β)
  have e : ∀ s, (Iio q).indicator 1 (cX ℓ a s) = f s := fun s => by
    have := lt_iff h hq s
    by_cases h1 : gp q (drv a) (Tv β s (drv a)) = 0
    · have h2 : ¬ cX ℓ a s < q := fun h => this.1 h h1
      simp [hf, indicator, h1, h2]
    · have h2 := this.2 h1
      simp [hf, indicator, h1, h2]
  rw [lintegral_congr e, leb_shift (measurable_one.indicator hE)]
  have hE' : MeasurableSet {r | gp (gp q (drv a) (cT ℓ a v)) (aft (cT ℓ a v) (drv a)) (Tv β r (aft (cT ℓ a v) (drv a))) ≠ 0} :=
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)) (measurableSet_live β)
  rw [SS, ← lintegral_indicator_one hE']
  refine lintegral_congr fun r => ?_
  have h2 := live_add (Gd.ck h) q v r
  rw [Tv_cT h v] at h2
  simp only [indicator, mem_ofPred_eq, h2, Pi.one_apply]

/-! ## The mean given the past -/

theorem measurable_SS1 (β q : ℝ) : Measurable (SS β q) :=
  Measurable.comp (g := fun p : ℝ × Dr => SS β p.1 p.2) (f := fun w : Dr => (q, w)) (measurable_SS β) (measurable_const.prodMk measurable_id)

theorem measurable_FF {E : Type*} [MeasurableSpace E] (β : ℝ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : (E × ℝ) × Dr => f p.1.1 * SS β p.1.2 p.2 := by
  have p2 : Measurable fun p : (E × ℝ) × Dr => (p.1.2, p.2) := measurable_fst.snd.prodMk measurable_snd
  have h := Measurable.comp (g := fun p : ℝ × Dr => SS β p.1 p.2) (f := fun p : (E × ℝ) × Dr => (p.1.2, p.2)) (measurable_SS β) p2
  exact (hf.comp measurable_fst.fst).mul h

/-- **The mean of the labels after `v` before `q`, given the past of `T_v`.** `Q` is the past, read from the driver. -/
theorem past_mean (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (hℓ : ContactClock γ W ℓ) (v : ℝ≥0) :
    ∃ Q : Dr → ℝ≥0 × Stage, Measurable Q ∧ (∀ᵐ a ∂fwdLaw γ W, Q (drv a) = (cT ℓ a v, stopStage a (cT ℓ a v))) ∧
      ∀ A, MeasurableSet A → ∀ q : ℝ, 0 < q →
        ∫⁻ a, A.indicator 1 (Q (drv a)) * SS (bet γ W) (gp q (drv a) (cT ℓ a v)) (aft (cT ℓ a v) (drv a)) ∂fwdLaw γ W =
          ∫⁻ a, A.indicator 1 (Q (drv a)) * mm γ W (gp q (drv a) (cT ℓ a v)) ∂fwdLaw γ W := by
  have := prob_mu hγ.1 W
  obtain ⟨S, hS, hST, hM⟩ := markov hγ.1 hW hW' v
  have hle := hS.measurableSpace_le
  set Q : Dr → ℝ≥0 × Stage := fun w => (S w, pst (S w) w) with hQ
  have hQm : Measurable[hS.measurableSpace] Q := (measurable_stop hS).prodMk (measurable_pst hγ hW hS)
  have hSm : Measurable S := (measurable_stop hS).mono hle le_rfl
  have hTS : ∀ᵐ a ∂fwdLaw γ W, S (drv a) = cT ℓ a v := by
    filter_upwards [ae_drv hST, ae_gd hγ hW hℓ] with a h1 h2
    rw [h1, Tv_cT h2]
  refine ⟨Q, hQm.mono hle le_rfl, ?_, fun A hA q hq => ?_⟩
  · filter_upwards [hTS, ae_gd hγ hW hℓ, ae_frozen hγ hW] with a h1 h2 h3
    rw [hQ]
    show (S (drv a), pst (S (drv a)) (drv a)) = _
    rw [h1, pst_drv h2.chord h3]
  · have hg : Measurable[hS.measurableSpace] fun w => gp q w (S w) :=
      at_stop (Y := fun t w => gp q w t) (gp_adapted hγ.1 hW q) (fun w => (gp q w).continuous) hS
    have hAm : Measurable (A.indicator (1 : ℝ≥0 × Stage → ℝ≥0∞)) := measurable_one.indicator hA
    set F : ((ℝ≥0 × Stage) × ℝ) × Dr → ℝ≥0∞ := fun p => A.indicator 1 p.1.1 * SS (bet γ W) p.1.2 p.2 with hF
    have hFm : Measurable F := measurable_FF (bet γ W) hAm
    have hQg : Measurable[hS.measurableSpace] fun w => (Q w, gp q w (S w)) := hQm.prodMk hg
    have h1 := strong (E := (ℝ≥0 × Stage) × ℝ) (Q := fun w => (Q w, gp q w (S w))) (F := F) hγ.1 hS hM hQg hFm
    have h2 : ∀ w, ∫⁻ w', F ((Q w, gp q w (S w)), w') ∂mu γ W = A.indicator 1 (Q w) * mm γ W (gp q w (S w)) := fun w =>
      lintegral_const_mul (A.indicator 1 (Q w)) (measurable_SS1 (bet γ W) (gp q w (S w)))
    rw [lintegral_congr h2] at h1
    have hQ' : Measurable Q := hQm.mono hle le_rfl
    have hg' : Measurable fun w => gp q w (S w) := hg.mono hle le_rfl
    have m1 : Measurable fun w => F ((Q w, gp q w (S w)), aft (S w) w) := hFm.comp ((hQ'.prodMk hg').prodMk (measurable_aft hSm))
    have m2 : Measurable fun w => A.indicator 1 (Q w) * mm γ W (gp q w (S w)) := by
      rw [← funext h2]
      exact (hFm.comp ((((hQ'.prodMk hg').comp measurable_fst)).prodMk measurable_snd)).lintegral_prod_right'
    rw [mu, lintegral_map m1 measurable_drv, lintegral_map m2 measurable_drv] at h1
    refine Eq.trans (lintegral_congr_ae ?_) (h1.trans (lintegral_congr_ae ?_))
    · filter_upwards [hTS] with a h3
      simp only [hF, h3]
    · filter_upwards [hTS] with a h3
      simp only [h3]

end MoT.S15A1
