import IGBlueprint.Lib.N25_6CompactReader
import IGBlueprint.Lib.N21_3Uniq
import IGBlueprint.Lib.N74_1Scale
import IGBlueprint.Lib.N27_5BankResid

/-!
# The exterior chart of a stopped path as a measurable function of the path

A pair of a time `s` and a path `a` with continuous driver and continuous trace which starts at `0`
determines the normalized exterior map of the trace at time `s`. It is read measurably from `s`
and from the trace up to `s`. The charts of the upper half disc by arcs of the unit circle are the
countable family used on it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex

namespace IGBlueprint.PrintedIV.Same

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3
open scoped Classical

attribute [local instance] IGBlueprint.Lib.N21_3.ncSigma IGBlueprint.Lib.N21_3.ncBorel

/-- Paths with continuous driver and trace which start at `0`. -/
def goodPaths : Set PlaneRay :=
  {a | (Continuous a.U ∧ Continuous a.η) ∧ Tendsto a.η atBot (𝓝 0)}

theorem measurableSet_contPaths : MeasurableSet {a : PlaneRay | Continuous a.U ∧ Continuous a.η} := by
  have h : Measurable (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
      IGBlueprint.Lib.N20_0.measurable_planeTuple
  have e : {a : PlaneRay | Continuous a.U ∧ Continuous a.η} =
      (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) ⁻¹' {true} := by
    ext a
    simp
  rw [e]
  exact h (measurableSet_singleton _)

theorem measurable_path_apply (u : ℝ) : Measurable fun a : PlaneRay => a.η u :=
  (measurable_pi_apply u).comp IGBlueprint.Lib.N20_0.measurable_planeη

theorem measurableSet_goodPaths : MeasurableSet goodPaths := by
  classical
  have hC := measurableSet_contPaths
  let η : PlaneRay → ℝ → ℂ := fun a t =>
    if a ∈ {a : PlaneRay | Continuous a.U ∧ Continuous a.η} then a.η t else 0
  have hη : ∀ a, Continuous (η a) := by
    intro a
    by_cases h : a ∈ {a : PlaneRay | Continuous a.U ∧ Continuous a.η}
    · have : η a = a.η := funext fun t => if_pos h
      rw [this]
      exact h.2
    · have : η a = fun _ => (0 : ℂ) := funext fun t => if_neg h
      rw [this]
      exact continuous_const
  have hm : ∀ t, Measurable fun a => η a t := fun t =>
    Measurable.ite hC (measurable_path_apply t) measurable_const
  have e : goodPaths = {a : PlaneRay | Continuous a.U ∧ Continuous a.η} ∩
      {a | Tendsto (η a) atBot (𝓝 0)} := by
    ext a
    refine and_congr_right fun h => ?_
    have : η a = a.η := funext fun t => if_pos h
    change _ ↔ Tendsto (η a) atBot (𝓝 0)
    rw [this]
  rw [e]
  exact hC.inter (IGBlueprint.Lib.N27_5.measurableSet_tendsto_atBot_zero hη hm)

/-- The trace up to time `y.1`, shifted to time `0` and scaled by `exp (-y.1)`. -/
def etaHat (y : ℝ × PlaneRay) : ℝ → ℂ := by
  classical
  exact fun t => if y.2 ∈ goodPaths then
    (Real.exp (-y.1) : ℂ) * y.2.η (y.1 + min t 0) else 0

theorem etaHat_good {y : ℝ × PlaneRay} (h : y.2 ∈ goodPaths) :
    etaHat y = fun t => (Real.exp (-y.1) : ℂ) * y.2.η (y.1 + min t 0) := by
  funext t
  simp only [etaHat, if_pos h]

theorem measurable_etaHat : Measurable etaHat := by
  classical
  refine measurable_pi_iff.2 fun t => ?_
  let G : ℝ → PlaneRay → ℂ := fun u a => if a ∈ goodPaths then a.η u else 0
  have hG : Measurable (Function.uncurry G) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := G) (fun a => ?_)
      (fun u => Measurable.ite measurableSet_goodPaths (measurable_path_apply u)
        measurable_const)
    by_cases h : a ∈ goodPaths
    · have : (fun u => G u a) = a.η := funext fun u => if_pos h
      rw [this]
      exact h.1.2
    · have : (fun u => G u a) = fun _ => (0 : ℂ) := funext fun u => if_neg h
      rw [this]
      exact continuous_const
  have h1 : Measurable fun y : ℝ × PlaneRay => G (y.1 + min t 0) y.2 :=
    hG.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  have h2 : Measurable fun y : ℝ × PlaneRay => (Real.exp (-y.1) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_fst.neg)
  have e : (fun y => etaHat y t) = fun y : ℝ × PlaneRay =>
      (Real.exp (-y.1) : ℂ) * G (y.1 + min t 0) y.2 := by
    funext y
    by_cases h : y.2 ∈ goodPaths
    · simp only [etaHat, G, if_pos h]
    · simp only [etaHat, G, if_neg h, mul_zero]
  rw [e]
  exact h2.mul h1

/-- **The exterior map of the stopped trace, read measurably.** -/
theorem exists_chart_family :
    ∃ Φ : ℝ × PlaneRay → ℂ → ℂ, (∀ z, Measurable fun y => Φ y z) ∧
      (∀ y y' : ℝ × PlaneRay, y.1 = y'.1 → EqOn y.2.η y'.2.η (Iic y.1) → y.2 ∈ goodPaths →
        y'.2 ∈ goodPaths → Φ y = Φ y') ∧
      ∀ y : ℝ × PlaneRay, y.2 ∈ goodPaths →
        reciprocalDisk (y.2.trace y.1) y.1 (y.2.inv y.1) →
        ∀ z ∈ (puncDisc : Set ℂ), Φ y z = chart (y.2.inv y.1) z := by
  classical
  obtain ⟨R, hR, hcausal, hr⟩ := IGBlueprint.Lib.N25_6.exists_measurable_recip_from_compact_trace 0
  refine ⟨fun y z => (Real.exp y.1 : ℂ) / R (etaHat y) z, fun z => ?_, ?_, ?_⟩
  · exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_fst)).div
      ((measurable_pi_apply z).comp (hR.comp measurable_etaHat))
  · intro y y' h1 h2 hg hg'
    have : R (etaHat y) = R (etaHat y') := by
      refine hcausal _ _ fun t ht => ?_
      rw [etaHat_good hg, etaHat_good hg']
      have ht' : t ≤ 0 := ht
      have hm : y.1 + min t 0 ∈ Iic y.1 := by
        have := min_le_right t 0
        show y.1 + min t 0 ≤ y.1
        linarith
      simp only [← h1]
      rw [h2 hm]
    funext z
    show (Real.exp y.1 : ℂ) / R (etaHat y) z = (Real.exp y'.1 : ℂ) / R (etaHat y') z
    rw [this, h1]
  · intro y hg hf z hz
    set c : ℂ := (Real.exp (-y.1) : ℂ) with hc
    have hc0 : c ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
    let e : PlaneRay := ⟨y.2.U, y.2.X, etaHat y⟩
    have heη : e.η = fun t => c * y.2.η (y.1 + min t 0) := etaHat_good hg
    have hgr : GoodRay e := by
      refine ⟨?_, ?_⟩
      · rw [heη]
        exact continuous_const.mul (hg.1.2.comp (continuous_const.add
          (continuous_id.min continuous_const)))
      · rw [heη]
        have h1 : Tendsto (fun t : ℝ => y.1 + min t 0) atBot atBot := by
          have : Tendsto (fun t : ℝ => y.1 + t) atBot atBot :=
            tendsto_atBot_add_const_left _ _ tendsto_id
          refine this.congr' ?_
          filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
          rw [min_eq_left ht]
        simpa using (hg.2.comp h1).const_mul c
    have htr : e.trace 0 = (fun w => c * w) '' y.2.trace y.1 := by
      have h1 : e.η '' Iic (0 : ℝ) = (fun w => c * w) '' (y.2.η '' Iic y.1) := by
        rw [heη, image_image]
        ext w
        constructor
        · rintro ⟨t, ht, rfl⟩
          have ht' : t ≤ 0 := ht
          refine ⟨y.1 + t, show y.1 + t ≤ y.1 by linarith, ?_⟩
          simp only [min_eq_left ht']
        · rintro ⟨u, hu, rfl⟩
          have hu' : u ≤ y.1 := hu
          have hu0 : u - y.1 ≤ 0 := by linarith
          refine ⟨u - y.1, hu0, ?_⟩
          simp only [min_eq_left hu0, add_sub_cancel]
      show insert 0 (e.η '' Iic (0 : ℝ)) = (fun w => c * w) '' insert 0 (y.2.η '' Iic y.1)
      rw [h1, image_insert_eq, mul_zero]
    set g : SphereMap := dilation (Real.exp (-y.1)) ∘ y.2.inv y.1 with hgdef
    have hrg : reciprocalDisk (e.trace 0) 0 g := by
      rw [htr]
      have h0 : reciprocalDisk (y.2.trace y.1) (0 + y.1) (y.2.inv y.1) := by
        rw [zero_add]
        exact hf
      exact IGBlueprint.Lib.N74_1Scale.reciprocalDisk_scale h0
    have hinv : reciprocalDisk (e.trace 0) 0 (e.inv 0) := by
      have hex : ∃ f : SphereMap, reciprocalDisk (e.trace 0) 0 f ∧
          ∀ w ∉ closure disc, f w = pole := by
        refine ⟨fun w => if w ∈ closure disc then g w else pole, ?_, fun w hw => if_neg hw⟩
        exact IGBlueprint.Lib.N74_1Scale.reciprocalDisk_congr hrg fun w hw => (if_pos hw).symm
      exact (Classical.epsilon_spec hex).1
    have hzD : z ∈ D := hz.1
    have hz' : pt z ∈ disc := ⟨z, hzD, rfl⟩
    have heq : e.inv 0 (pt z) = g (pt z) := eqOn_disc_of_reciprocalDisk hinv hrg (mem_insert _ _) hz'
    have hR0 := hr e hgr hinv z hzD
    have hF : y.2.inv y.1 (pt z) = pt (chart (y.2.inv y.1) z) := chart_spec hf hz
    set F := chart (y.2.inv y.1) z with hFdef
    have hFmem : pt F ∈ unboundedComp (y.2.trace y.1) :=
      (isConformalBijection_chart hf).2.mapsTo hz
    have hF0 : F ≠ 0 := by
      intro h
      have h1 : pt F ∈ (pt '' y.2.trace y.1)ᶜ := connectedComponentIn_subset _ _ hFmem
      exact h1 ⟨0, mem_insert _ _, by rw [h]⟩
    have hrec : recipChart (e.inv 0) z = (c * F)⁻¹ := by
      show value (invert (e.inv 0 (pt z))) = (c * F)⁻¹
      have h1 : g (pt z) = pt (c * F) := by
        rw [hgdef, Function.comp_apply, hF]
        rfl
      rw [heq, h1, invert_pt, if_neg (mul_ne_zero hc0 hF0)]
      rfl
    have hRz : R (etaHat y) z = (c * F)⁻¹ := hR0.trans hrec
    show (Real.exp y.1 : ℂ) / R (etaHat y) z = F
    rw [hRz, div_inv_eq_mul, ← mul_assoc, hc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ofReal_one, one_mul]

/-- The chart of the upper half disc onto the part of the disc at the arc given by `i`. -/
def cay (i : ℚ × ℚ) (w : ℂ) : ℂ :=
  Complex.exp (((i.1 : ℝ) : ℂ) * I) *
    ((((i.2 : ℝ) : ℂ) * w - I) / (((i.2 : ℝ) : ℂ) * w + I))

theorem cay_den {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ((q : ℂ) * w + I) ≠ 0 := by
  intro h
  have h1 : (q : ℂ) * w = -I := eq_neg_of_add_eq_zero_left h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_neg, norm_I, norm_real, Real.norm_eq_abs, abs_of_pos hq] at h2
  have : q * ‖w‖ ≤ q * 1 := mul_le_mul_of_nonneg_left hw hq.le
  linarith

theorem norm_cay_factor (i : ℚ × ℚ) (w : ℂ) :
    ‖cay i w‖ = ‖((i.2 : ℝ) : ℂ) * w - I‖ / ‖((i.2 : ℝ) : ℂ) * w + I‖ := by
  rw [cay, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div]

theorem cay_ne_zero {i : ℚ × ℚ} (hq : (0 : ℝ) < i.2) (hq1 : (i.2 : ℝ) < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : cay i w ≠ 0 := by
  refine mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero ?_ (cay_den hq hq1 hw))
  intro h
  have h1 : (((i.2 : ℝ)) : ℂ) * w = I := sub_eq_zero.1 h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_of_pos hq] at h2
  have : (i.2 : ℝ) * ‖w‖ ≤ (i.2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hw hq.le
  linarith

theorem sq_norm_sub_add (v : ℂ) : ‖v + I‖ ^ 2 - ‖v - I‖ ^ 2 = 4 * v.im := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im, Complex.I_re, Complex.I_im]
  ring

theorem cay_mem_punc {i : ℚ × ℚ} (hq : (0 : ℝ) < i.2) (hq1 : (i.2 : ℝ) < 1) {w : ℂ}
    (hw : w ∈ halfDisk 1) : cay i w ∈ (puncDisc : Set ℂ) := by
  have hn : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
  refine ⟨mem_ball_zero_iff.2 ?_, cay_ne_zero hq hq1 hn.le⟩
  have him : 0 < w.im := hw.1
  have h0 : 0 < ((((i.2 : ℝ)) : ℂ) * w).im := by
    rw [Complex.im_ofReal_mul]
    exact mul_pos hq him
  have h1 := sq_norm_sub_add ((((i.2 : ℝ)) : ℂ) * w)
  have h2 : ‖(((i.2 : ℝ)) : ℂ) * w - I‖ < ‖(((i.2 : ℝ)) : ℂ) * w + I‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith)
  rw [norm_cay_factor, div_lt_one ((norm_nonneg _).trans_lt h2)]
  exact h2

theorem norm_cay_real {i : ℚ × ℚ} (hq : (0 : ℝ) < i.2) (hq1 : (i.2 : ℝ) < 1) {x : ℝ}
    (hx : |x| ≤ 1) : ‖cay i x‖ = 1 := by
  have hn : ‖(x : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_eq_abs]
  have h0 : ((((i.2 : ℝ)) : ℂ) * (x : ℂ)).im = 0 := by
    rw [Complex.im_ofReal_mul, ofReal_im, mul_zero]
  have h1 := sq_norm_sub_add ((((i.2 : ℝ)) : ℂ) * (x : ℂ))
  rw [h0, mul_zero] at h1
  have h2 : ‖(((i.2 : ℝ)) : ℂ) * (x : ℂ) - I‖ = ‖(((i.2 : ℝ)) : ℂ) * (x : ℂ) + I‖ := by
    have := (sub_eq_zero.1 h1).symm
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  rw [norm_cay_factor, h2, div_self (norm_ne_zero_iff.2 (cay_den hq hq1 hn))]

theorem differentiableAt_cay {i : ℚ × ℚ} (hq : (0 : ℝ) < i.2) (hq1 : (i.2 : ℝ) < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : DifferentiableAt ℂ (cay i) w := by
  have hd := cay_den hq hq1 hw
  unfold cay
  fun_prop (disch := exact hd)

theorem injOn_cay {i : ℚ × ℚ} (hq : (0 : ℝ) < i.2) (hq1 : (i.2 : ℝ) < 1) :
    InjOn (cay i) (halfDisk 1) := by
  intro a ha b hb h
  have hda := cay_den hq hq1 (mem_ball_zero_iff.1 ha.2).le
  have hdb := cay_den hq hq1 (mem_ball_zero_iff.1 hb.2).le
  have h1 := mul_left_cancel₀ (Complex.exp_ne_zero _) h
  rw [div_eq_div_iff hda hdb] at h1
  have h2 : (2 * I * (((i.2 : ℝ)) : ℂ)) * (a - b) = 0 := by linear_combination h1
  have hq0 : (((i.2 : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have h3 : (2 * I * (((i.2 : ℝ)) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hq0
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3)

/-- The whole closed half disc lands near the point `-exp(i r)` when the arc is short. -/
theorem norm_cay_add {i : ℚ × ℚ} (hq : (0 : ℝ) < i.2) (hq2 : (i.2 : ℝ) ≤ 1 / 2) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : ‖cay i w + Complex.exp (((i.1 : ℝ) : ℂ) * I)‖ ≤ 4 * (i.2 : ℝ) := by
  have hq1 : (i.2 : ℝ) < 1 := by linarith
  have hd := cay_den hq hq1 hw
  set v : ℂ := (((i.2 : ℝ)) : ℂ) * w with hv
  have hvn : ‖v‖ ≤ (i.2 : ℝ) := by
    rw [hv, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact mul_le_of_le_one_right hq.le hw
  have h1 : cay i w + Complex.exp (((i.1 : ℝ) : ℂ) * I) =
      Complex.exp (((i.1 : ℝ) : ℂ) * I) * (2 * v / (v + I)) := by
    rw [cay, ← hv]
    field_simp
    ring
  have h2 : 1 / 2 ≤ ‖v + I‖ := by
    have := norm_sub_norm_le I (-v)
    rw [norm_I, norm_neg, sub_neg_eq_add, add_comm I v] at this
    linarith
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, norm_mul,
    Complex.norm_two, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h2)]
  nlinarith

end IGBlueprint.PrintedIV.Same
