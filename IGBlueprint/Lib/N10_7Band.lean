import QuantumZipper.Proofs.Analysis.Pushforward
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped ENNReal Real

/-! A chart of the strip into itself whose ends are on opposite sides of a
physical band, with one bank above the band on a half line, has a whole cross
section far to the left which lands in the middle of the band. This is the
length–area step used in node 10.7. -/

namespace IGBlueprint.Lib.N10_7Band

/-- The open strip of width `π`. -/
def S : Set ℂ := {z | 0 < z.im ∧ z.im < π}

/-- The closed strip of width `π`. -/
def T : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ π}

/-- The point with abscissa `x` and height `y`. -/
def at_ (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] theorem at_re (x y : ℝ) : (at_ x y).re = x := by simp [at_]
@[simp] theorem at_im (x y : ℝ) : (at_ x y).im = y := by simp [at_]

theorem isOpen_S : IsOpen S :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

theorem S_subset_T : S ⊆ T := fun _ h => ⟨h.1.le, h.2.le⟩

theorem at_mem_S {x y : ℝ} (hy : y ∈ Ioo (0 : ℝ) π) : at_ x y ∈ S := by
  simpa [S] using hy

theorem at_mem_T {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) π) : at_ x y ∈ T := by
  simpa [T] using hy

@[fun_prop] theorem continuous_at_ : Continuous fun p : ℝ × ℝ => at_ p.1 p.2 := by
  unfold at_; fun_prop

/-- The derivative of the cutoff. -/
def sd (t : ℝ) : ℝ := max 0 (6 * t * (1 - t))

/-- A `C¹` step from `0` to `1`. -/
def smooth (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, sd s

theorem continuous_sd : Continuous sd := by unfold sd; fun_prop

theorem sd_nonneg (t : ℝ) : 0 ≤ sd t := le_max_left _ _

theorem sd_le (t : ℝ) : sd t ≤ 3 / 2 :=
  max_le (by norm_num) (by nlinarith [sq_nonneg (t - 1 / 2)])

theorem sd_eq_zero {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : sd t = 0 := by
  refine max_eq_left ?_
  rcases ht with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem hasDerivAt_smooth (t : ℝ) : HasDerivAt smooth (sd t) t :=
  (continuous_sd.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_smooth : Continuous smooth :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_smooth t).continuousAt

theorem monotone_smooth : Monotone smooth :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_smooth sd_nonneg

theorem smooth_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : smooth t = 3 * t ^ 2 - 2 * t ^ 3 := by
  have h : EqOn sd (fun s => 6 * s - 6 * s ^ 2) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have h1 : 0 ≤ 6 * s * (1 - s) :=
      mul_nonneg (by linarith [hs.1]) (by linarith [hs.2, ht.2])
    change max 0 (6 * s * (1 - s)) = _
    rw [max_eq_right h1]; ring
  have hF : ∀ s : ℝ, HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * s - 6 * s ^ 2) s := by
    intro s
    have h := ((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2)
    exact h.congr_deriv (by push_cast; ring)
  rw [smooth, integral_congr h,
    integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem smooth_of_nonpos {t : ℝ} (ht : t ≤ 0) : smooth t = 0 := by
  have h : EqOn sd (fun _ => (0 : ℝ)) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_ge ht] at hs
    exact sd_eq_zero (Or.inl hs.2)
  rw [smooth, integral_congr h]; simp

theorem smooth_of_one_le {t : ℝ} (ht : 1 ≤ t) : smooth t = 1 := by
  have h1 : smooth 1 = 1 := by
    rw [smooth_of_mem (right_mem_Icc.2 zero_le_one)]; norm_num
  have h : EqOn sd (fun _ => (0 : ℝ)) (uIcc 1 t) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact sd_eq_zero (Or.inr hs.1)
  have hadd := integral_add_adjacent_intervals (μ := volume) (f := sd) (a := 0) (b := 1) (c := t)
    (continuous_sd.intervalIntegrable _ _) (continuous_sd.intervalIntegrable _ _)
  have h0 : (∫ s in (1 : ℝ)..t, sd s) = 0 := by rw [integral_congr h]; simp
  change (∫ s in (0 : ℝ)..t, sd s) = 1
  rw [← hadd, h0, add_zero]; exact h1

/-- Iterated integration over a rectangle of the plane. -/
theorem lintegral_rect {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in {z : ℂ | z.re ∈ A ∧ z.im ∈ B}, f z = ∫⁻ x in A, ∫⁻ y in B, f (at_ x y) := by
  have he := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hset : Complex.measurableEquivRealProd.symm ⁻¹' {z : ℂ | z.re ∈ A ∧ z.im ∈ B} = A ×ˢ B := by
    ext p; rfl
  have hfun : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = at_ p.1 p.2 := fun p => by
    apply Complex.ext
    · rw [at_re]; rfl
    · rw [at_im]; rfl
  rw [← he.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding,
    hset]
  simp only [hfun]
  rw [Measure.volume_eq_prod, setLIntegral_prod]
  exact (hf.comp continuous_at_.measurable).aemeasurable

theorem volume_rect {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume {z : ℂ | z.re ∈ A ∧ z.im ∈ B} = volume A * volume B := by
  have h := lintegral_rect hA hB (f := fun _ => 1) measurable_const
  simpa [mul_comm] using h

/-- The elementary form of the Cauchy–Schwarz inequality used twice below. -/
theorem lintegral_le_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : α → ℝ}
    (ha0 : ∀ x, 0 ≤ a x) {V E l : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E) (hl : 0 < l)
    (hμ : μ univ ≤ ENNReal.ofReal V) (hsq : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂μ ≤ ENNReal.ofReal E) :
    ∫⁻ x, ENNReal.ofReal (a x) ∂μ ≤ ENNReal.ofReal ((l * V + E / l) / 2) := by
  have hpt : ∀ x, ENNReal.ofReal (a x) ≤
      ENNReal.ofReal (l / 2) + ENNReal.ofReal (1 / (2 * l)) * ENNReal.ofReal (a x ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : 0 ≤ (a x - l) ^ 2 / (2 * l) := div_nonneg (sq_nonneg _) (by positivity)
    have e : (a x - l) ^ 2 / (2 * l) = l / 2 + 1 / (2 * l) * a x ^ 2 - a x := by
      field_simp
      ring
    linarith
  calc ∫⁻ x, ENNReal.ofReal (a x) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (l / 2) +
          ENNReal.ofReal (1 / (2 * l)) * ENNReal.ofReal (a x ^ 2) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (l / 2) * μ univ +
          ENNReal.ofReal (1 / (2 * l)) * ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (l / 2) * ENNReal.ofReal V +
          ENNReal.ofReal (1 / (2 * l)) * ENNReal.ofReal E := by gcongr
    _ = ENNReal.ofReal ((l * V + E / l) / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- An increment is controlled by the integral of a bound for the derivative. -/
theorem abs_sub_le_of_deriv {f f' a : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc x y))
    (ha : ContinuousOn a (Icc x y)) (hle : ∀ t ∈ Icc x y, |f' t| ≤ a t) :
    ENNReal.ofReal |f y - f x| ≤ ∫⁻ t in Ioo x y, ENNReal.ofReal (a t) := by
  have hint : IntervalIntegrable f' volume x y := hf'.intervalIntegrable_of_Icc hxy
  have haint : IntervalIntegrable a volume x y := ha.intervalIntegrable_of_Icc hxy
  have h1 : f y - f x = ∫ t in x..y, f' t :=
    (integral_eq_sub_of_hasDerivAt (fun t ht => hf t (by rwa [uIcc_of_le hxy] at ht)) hint).symm
  have h2 : |f y - f x| ≤ ∫ t in x..y, a t := by
    rw [h1, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hxy (Eventually.of_forall fun t ht => ?_) haint
    exact hle t (Ioc_subset_Icc_self ht)
  refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
  rw [integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (ha.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
    (abs_nonneg _).trans (hle t (Ioo_subset_Icc_self ht))

set_option maxHeartbeats 1600000 in
/-- **The band section.** `F` is the chart written in the two strips: the real
part of `F z` is the physical log height of the point with chart coordinate `z`.
The ends of the chart lie below `h` and above `h + D`, and the bank at height
`y₀` stays above the band for nonnegative abscissae. Then some cross section
with abscissa below `-D/16` lies in the middle fifth of the band. -/
theorem band_section {F : ℂ → ℂ} {D h : ℝ} (hD : 10000 ≤ D)
    (hF : DifferentiableOn ℂ F S) (hinj : InjOn F S) (hmaps : MapsTo F S S)
    (hcont : ContinuousOn F T)
    (hlow : ∃ X : ℝ, ∀ z ∈ T, z.re ≤ -X → (F z).re ≤ h)
    (hhigh : ∃ X : ℝ, ∀ z ∈ T, X ≤ z.re → h + D ≤ (F z).re)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (0 : ℝ) π) (hbank : ∀ x : ℝ, 0 ≤ x → h + D ≤ (F (at_ x y₀)).re) :
    ∃ s < -D / 16, ∀ y ∈ Icc (0 : ℝ) π,
      (F (at_ s y)).re ∈ Ioo (h + 2 * D / 5) (h + 3 * D / 5) := by
  classical
  have hD0 : 0 < D := by linarith
  have hπ := Real.pi_pos
  have hπ3 : π < 3.15 := Real.pi_lt_d2
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt D := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hD0
  have hr2 : r ^ 2 = D := by rw [hr]; exact Real.sq_sqrt hD0.le
  have hr100 : 100 ≤ r := by
    rw [hr, show (100 : ℝ) = Real.sqrt (100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  obtain ⟨t, ht⟩ : ∃ t : ℂ → ℝ, t = fun z => (h + D - (F z).re) / D := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℝ, u = fun z => smooth (t z) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℂ → ℝ, a = fun z => sd (t z) * ‖deriv F z‖ / D := ⟨_, rfl⟩
  have ha0 : ∀ z, 0 ≤ a z := fun z => by
    rw [ha]; exact div_nonneg (mul_nonneg (sd_nonneg _) (norm_nonneg _)) hD0.le
  have htcont : ContinuousOn t T := by
    rw [ht]; exact (continuousOn_const.sub (continuous_re.comp_continuousOn hcont)).div_const _
  have hucont : ContinuousOn u T := by rw [hu]; exact continuous_smooth.comp_continuousOn htcont
  have hdcont : ContinuousOn (deriv F) S := (hF.deriv isOpen_S).continuousOn
  have hacont : ContinuousOn a S := by
    rw [ha]; exact ((continuous_sd.comp_continuousOn (htcont.mono S_subset_T)).mul hdcont.norm).div_const _
  -- the derivatives of `u` along the two coordinate directions
  have hder : ∀ x y : ℝ, y ∈ Ioo (0 : ℝ) π →
      HasDerivAt (fun x' => u (at_ x' y))
        (sd (t (at_ x y)) * (-(deriv F (at_ x y)).re / D)) x ∧
      HasDerivAt (fun y' => u (at_ x y'))
        (sd (t (at_ x y)) * ((deriv F (at_ x y)).im / D)) y := by
    intro x y hy
    have hFz : HasDerivAt F (deriv F (at_ x y)) (at_ x y) :=
      (hF.differentiableAt (isOpen_S.mem_nhds (at_mem_S hy))).hasDerivAt
    have hx : HasDerivAt (fun x' : ℝ => F (at_ x' y)) (deriv F (at_ x y)) x := by
      have hin : HasDerivAt (fun x' : ℝ => at_ x' y) 1 x := by
        unfold at_
        simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I)
      refine ((hFz.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hin).congr_deriv ?_
      simp
    have hy' : HasDerivAt (fun y' : ℝ => F (at_ x y')) (deriv F (at_ x y) * I) y := by
      have hin : HasDerivAt (fun y' : ℝ => at_ x y') I y := by
        unfold at_
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
      refine ((hFz.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hin).congr_deriv ?_
      simp [mul_comm]
    simp only [hu, ht]
    constructor
    · have h1 := (reCLM.hasFDerivAt.comp_hasDerivAt x hx)
      have h2 := ((h1.const_sub (h + D)).div_const D)
      exact (hasDerivAt_smooth _).comp x h2
    · have h1 := (reCLM.hasFDerivAt.comp_hasDerivAt y hy')
      have h2 := ((h1.const_sub (h + D)).div_const D)
      have h3 := (hasDerivAt_smooth _).comp y h2
      refine h3.congr_deriv ?_
      simp [mul_re]
  -- the energy
  have henergy : ∫⁻ z in S, ENNReal.ofReal (a z ^ 2) ≤ ENNReal.ofReal (9 * π / (4 * D)) := by
    set g : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ((sd ((h + D - w.re) / D) / D) ^ 2) with hg
    have hfd : ∀ z ∈ S, HasFDerivWithinAt F (fderiv ℝ F z) S z := fun z hz =>
      ((hF.differentiableAt (isOpen_S.mem_nhds hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
    have hJ := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume isOpen_S.measurableSet hfd
      hinj g
    have hL : ∫⁻ z in S, ENNReal.ofReal (a z ^ 2)
        = ∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ F z).det| * g (F z) := by
      refine setLIntegral_congr_fun isOpen_S.measurableSet fun z hz => ?_
      rw [QuantumZipper.abs_det_fderiv_eq_normSq (hF.differentiableAt (isOpen_S.mem_nhds hz)),
        hg, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      simp only [ha, ht]; ring
    rw [hL, ← hJ]
    set R : Set ℂ := {z | z.re ∈ Icc h (h + D) ∧ z.im ∈ Ioo (0 : ℝ) π} with hR
    have hRm : MeasurableSet R :=
      (measurable_re measurableSet_Icc).inter (measurable_im measurableSet_Ioo)
    have hbound : ∀ w ∈ S, g w ≤ R.indicator (fun _ => ENNReal.ofReal (9 / (4 * D ^ 2))) w := by
      intro w hw
      by_cases hwR : w ∈ R
      · rw [indicator_of_mem hwR]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 := pow_le_pow_left₀ (sd_nonneg _) (sd_le ((h + D - w.re) / D)) 2
        nlinarith [sq_nonneg D]
      · have h0 : sd ((h + D - w.re) / D) = 0 := by
          have : w.re < h ∨ h + D < w.re := by
            by_contra hc
            push_neg at hc
            exact hwR ⟨⟨hc.1, hc.2⟩, hw.1, hw.2⟩
          apply sd_eq_zero
          rcases this with h1 | h1
          · right; rw [le_div_iff₀ hD0]; linarith
          · left; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le
        simp [hg, h0]
    calc ∫⁻ w in F '' S, g w ≤ ∫⁻ w in S, g w := lintegral_mono_set hmaps.image_subset
      _ ≤ ∫⁻ w in S, R.indicator (fun _ => ENNReal.ofReal (9 / (4 * D ^ 2))) w :=
          setLIntegral_mono' isOpen_S.measurableSet hbound
      _ ≤ ∫⁻ w, R.indicator (fun _ => ENNReal.ofReal (9 / (4 * D ^ 2))) w :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (9 / (4 * D ^ 2)) * volume R := lintegral_indicator_const hRm _
      _ = ENNReal.ofReal (9 * π / (4 * D)) := by
          rw [hR, volume_rect measurableSet_Icc measurableSet_Ioo, Real.volume_Icc,
            Real.volume_Ioo, add_sub_cancel_left, sub_zero, ← ENNReal.ofReal_mul hD0.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  -- a measurable version of the derivative bound
  obtain ⟨b, hb⟩ : ∃ b : ℂ → ℝ, b = S.piecewise a 0 := ⟨_, rfl⟩
  have hbm : Measurable b := by
    rw [hb]
    exact hacont.measurable_piecewise continuousOn_const isOpen_S.measurableSet
  have hbS : ∀ z ∈ S, b z = a z := fun z hz => by rw [hb]; exact piecewise_eq_of_mem _ _ _ hz
  have hb0 : ∀ z, 0 ≤ b z := fun z => by
    by_cases hz : z ∈ S
    · rw [hbS z hz]; exact ha0 z
    · rw [hb, piecewise_eq_of_notMem _ _ _ hz]; exact le_rfl
  have hbenergy : ∫⁻ z in S, ENNReal.ofReal (b z ^ 2) ≤ ENNReal.ofReal (9 * π / (4 * D)) := by
    refine le_of_eq_of_le (setLIntegral_congr_fun isOpen_S.measurableSet fun z hz => ?_) henergy
    change ENNReal.ofReal (b z ^ 2) = _
    rw [hbS z hz]
  have hline : ∀ {x x' y : ℝ}, y ∈ Ioo (0 : ℝ) π → x ≤ x' →
      ENNReal.ofReal |u (at_ x' y) - u (at_ x y)| ≤ ∫⁻ s in Ioo x x', ENNReal.ofReal (b (at_ s y)) := by
    intro x x' y hy hxx
    have hz : ∀ s : ℝ, at_ s y ∈ S := fun s => at_mem_S hy
    have hc : Continuous fun s : ℝ => at_ s y := by unfold at_; fun_prop
    refine abs_sub_le_of_deriv (f := fun s => u (at_ s y))
      (f' := fun s => sd (t (at_ s y)) * (-(deriv F (at_ s y)).re / D)) hxx
      (fun s _ => (hder s y hy).1) ?_ ?_ fun s _ => ?_
    · exact ((continuous_sd.comp_continuousOn (htcont.comp hc.continuousOn
        fun s _ => S_subset_T (hz s))).mul (((continuous_re.comp_continuousOn
          (hdcont.comp hc.continuousOn fun s _ => hz s)).neg).div_const _))
    · exact (hacont.comp hc.continuousOn fun s _ => hz s).congr fun s _ => hbS _ (hz s)
    · rw [hbS _ (hz s), abs_mul, abs_of_nonneg (sd_nonneg _), abs_div, abs_neg, abs_of_pos hD0]
      simp only [ha]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (abs_re_le_norm _) hD0.le) (sd_nonneg _)
  have hvert : ∀ {x y y' : ℝ}, y ∈ Ioo (0 : ℝ) π → y' ∈ Ioo (0 : ℝ) π → y ≤ y' →
      ENNReal.ofReal |u (at_ x y') - u (at_ x y)| ≤
        ∫⁻ s in Ioo (0 : ℝ) π, ENNReal.ofReal (b (at_ x s)) := by
    intro x y y' hy hy' hyy
    have hz : ∀ s ∈ Icc y y', at_ x s ∈ S := fun s hs =>
      at_mem_S ⟨hy.1.trans_le hs.1, hs.2.trans_lt hy'.2⟩
    have hc : Continuous fun s : ℝ => at_ x s := by unfold at_; fun_prop
    refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo hy.1.le hy'.2.le))
    refine abs_sub_le_of_deriv (f := fun s => u (at_ x s))
      (f' := fun s => sd (t (at_ x s)) * ((deriv F (at_ x s)).im / D)) hyy
      (fun s hs => (hder x s ⟨hy.1.trans_le hs.1, hs.2.trans_lt hy'.2⟩).2) ?_ ?_ fun s hs => ?_
    · exact ((continuous_sd.comp_continuousOn (htcont.comp hc.continuousOn
        fun s hs => S_subset_T (hz s hs))).mul ((continuous_im.comp_continuousOn
          (hdcont.comp hc.continuousOn hz)).div_const _))
    · exact (hacont.comp hc.continuousOn hz).congr fun s hs => hbS _ (hz s hs)
    · rw [hbS _ (hz s hs), abs_mul, abs_of_nonneg (sd_nonneg _), abs_div, abs_of_pos hD0]
      simp only [ha]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (abs_im_le_norm _) hD0.le) (sd_nonneg _)
  -- the mean over a cross section
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun x => π⁻¹ * ∫ y in (0 : ℝ)..π, u (at_ x y) := ⟨_, rfl⟩
  have hucl : Continuous fun p : ℝ × ℝ => u (at_ p.1 (max 0 (min p.2 π))) := by
    refine hucont.comp_continuous ?_ fun p => at_mem_T ?_
    · unfold at_; fun_prop
    · exact ⟨le_max_left _ _, max_le hπ.le (min_le_right _ _)⟩
  have hclamp : ∀ y ∈ Icc (0 : ℝ) π, max 0 (min y π) = y := fun y hy => by
    rw [min_eq_left hy.2, max_eq_right hy.1]
  have hcsec : ∀ x : ℝ, ContinuousOn (fun y => u (at_ x y)) (Icc 0 π) := fun x => by
    refine (hucl.comp (Continuous.prodMk_right x)).continuousOn.congr fun y hy => ?_
    simp only [Function.comp_apply, hclamp y hy]
  have hmeq : m = fun x => π⁻¹ * ∫ y in (0 : ℝ)..π, u (at_ x (max 0 (min y π))) := by
    rw [hm]
    funext x
    refine congrArg _ (integral_congr fun y hy => ?_)
    rw [uIcc_of_le hπ.le] at hy
    simp only [hclamp y hy]
  have hmcont : Continuous m := by
    rw [hmeq]
    exact continuous_const.mul (continuous_parametric_intervalIntegral_of_continuous'
      (by exact hucl) 0 π)
  have hmlip : ∀ x x' : ℝ, x ≤ x' → |m x' - m x| ≤ 3 / 2 * Real.sqrt (x' - x) / r := by
    intro x x' hxx
    rcases eq_or_lt_of_le hxx with rfl | hlt
    · simp
    set w := Real.sqrt (x' - x) with hw
    have hw0 : 0 < w := Real.sqrt_pos.2 (by linarith)
    have hw2 : w ^ 2 = x' - x := Real.sq_sqrt (by linarith)
    set Q : Set ℂ := {z | z.re ∈ Ioo x x' ∧ z.im ∈ Ioo (0 : ℝ) π} with hQ
    have hQS : Q ⊆ S := fun z hz => hz.2
    have h1 : ∫⁻ z in Q, ENNReal.ofReal (b z) ≤
        ENNReal.ofReal ((3 / 2 / (r * w) * ((x' - x) * π) + 9 * π / (4 * D) / (3 / 2 / (r * w))) / 2) := by
      refine lintegral_le_of_sq hb0 (mul_nonneg (by linarith) hπ.le) (by positivity)
        (by positivity) ?_ ((lintegral_mono_set hQS).trans hbenergy)
      rw [Measure.restrict_apply_univ, hQ, volume_rect measurableSet_Ioo measurableSet_Ioo,
        Real.volume_Ioo, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by linarith)]
    have h2 : (3 / 2 / (r * w) * ((x' - x) * π) + 9 * π / (4 * D) / (3 / 2 / (r * w))) / 2
        = π * (3 / 2 * w / r) := by
      rw [← hw2, ← hr2]; field_simp; ring
    have h3 : ENNReal.ofReal (π * |m x' - m x|) ≤ ∫⁻ z in Q, ENNReal.ofReal (b z) := by
      have hi : ∀ x : ℝ, IntervalIntegrable (fun y => u (at_ x y)) volume 0 π := fun x =>
        (hcsec x).intervalIntegrable_of_Icc hπ.le
      have he : π * (m x' - m x) = ∫ y in (0 : ℝ)..π, (u (at_ x' y) - u (at_ x y)) := by
        rw [integral_sub (hi x') (hi x)]; simp only [hm]; field_simp
      have he' : π * |m x' - m x| = |∫ y in (0 : ℝ)..π, (u (at_ x' y) - u (at_ x y))| := by
        rw [← he, abs_mul, abs_of_pos hπ]
      rw [he', integral_of_le hπ.le, integral_Ioc_eq_integral_Ioo, ← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [hQ, lintegral_rect measurableSet_Ioo measurableSet_Ioo hbm.ennreal_ofReal,
        lintegral_lintegral_swap (f := fun s y => ENNReal.ofReal (b (at_ s y)))
          (hbm.ennreal_ofReal.comp continuous_at_.measurable).aemeasurable]
      refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
      rw [Real.enorm_eq_ofReal_abs]
      exact hline hy hxx
    have h4 := h3.trans h1
    rw [h2, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    exact le_of_mul_le_mul_left h4 hπ
  have hosc : ∀ c : ℝ, ∃ x ∈ Ioo c (c + 1), ∀ y ∈ Icc (0 : ℝ) π, ∀ y' ∈ Icc (0 : ℝ) π,
      |u (at_ x y') - u (at_ x y)| ≤ 3 / 2 * π / r := by
    intro c
    set q : ℝ → ℝ≥0∞ := fun x => ∫⁻ y in Ioo (0 : ℝ) π, ENNReal.ofReal (b (at_ x y) ^ 2) with hq
    have hq1 : ∫⁻ x in Ioo c (c + 1), q x ≤ ENNReal.ofReal (9 * π / (4 * D)) := by
      rw [hq, ← lintegral_rect measurableSet_Ioo measurableSet_Ioo (hbm.pow_const 2).ennreal_ofReal]
      exact (lintegral_mono_set fun z hz => hz.2).trans hbenergy
    have hvol : volume (Ioo c (c + 1)) = 1 := by simp
    have hqm : Measurable q := by
      rw [hq]
      exact Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal (b (at_ p.1 p.2) ^ 2))
        ((hbm.comp continuous_at_.measurable).pow_const 2).ennreal_ofReal
    obtain ⟨x, hx, hqx⟩ := exists_le_setLAverage (μ := volume) (s := Ioo c (c + 1)) (f := q)
      (by rw [hvol]; exact one_ne_zero) (by rw [hvol]; exact ENNReal.one_ne_top) hqm.aemeasurable
    have hqx' : q x ≤ ENNReal.ofReal (9 * π / (4 * D)) := by
      refine hqx.trans ?_
      rw [setLAverage_eq, hvol, div_one]; exact hq1
    have h1 : ∫⁻ y in Ioo (0 : ℝ) π, ENNReal.ofReal (b (at_ x y)) ≤
        ENNReal.ofReal ((3 / 2 / r * π + 9 * π / (4 * D) / (3 / 2 / r)) / 2) := by
      refine lintegral_le_of_sq (fun y => hb0 _) hπ.le (by positivity) (by positivity) ?_ hqx'
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    have h2 : (3 / 2 / r * π + 9 * π / (4 * D) / (3 / 2 / r)) / 2 = 3 / 2 * π / r := by
      rw [← hr2]; field_simp; ring
    rw [h2] at h1
    have hin : ∀ y ∈ Ioo (0 : ℝ) π, ∀ y' ∈ Ioo (0 : ℝ) π,
        |u (at_ x y') - u (at_ x y)| ≤ 3 / 2 * π / r := by
      intro y hy y' hy'
      have hle : ∀ y ∈ Ioo (0 : ℝ) π, ∀ y' ∈ Ioo (0 : ℝ) π, y ≤ y' →
          |u (at_ x y') - u (at_ x y)| ≤ 3 / 2 * π / r := fun y hy y' hy' hyy =>
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((hvert hy hy' hyy).trans h1)
      rcases le_total y y' with hyy | hyy
      · exact hle y hy y' hy' hyy
      · rw [abs_sub_comm]; exact hle y' hy' y hy hyy
    refine ⟨x, hx, fun y hy y' hy' => ?_⟩
    have hcl : closure (Ioo (0 : ℝ) π) = Icc 0 π := closure_Ioo hπ.ne
    have hstep : ∀ y ∈ Ioo (0 : ℝ) π, ∀ y' ∈ Icc (0 : ℝ) π,
        |u (at_ x y') - u (at_ x y)| ≤ 3 / 2 * π / r := by
      intro y hy y' hy'
      exact le_on_closure (s := Ioo (0 : ℝ) π) (f := fun z => |u (at_ x z) - u (at_ x y)|)
        (g := fun _ => 3 / 2 * π / r) (fun z hz => hin y hy z hz)
        (hcl ▸ ((hcsec x).sub continuousOn_const).abs) continuousOn_const (hcl.symm ▸ hy')
    exact le_on_closure (s := Ioo (0 : ℝ) π) (f := fun z => |u (at_ x y') - u (at_ x z)|)
      (g := fun _ => 3 / 2 * π / r) (fun z hz => hstep z hz y' hy')
      (hcl ▸ (continuousOn_const.sub (hcsec x)).abs) continuousOn_const (hcl.symm ▸ hy)
  -- the ends of the mean
  have hmconst : ∀ x c : ℝ, (∀ y ∈ Icc (0 : ℝ) π, u (at_ x y) = c) → m x = c := by
    intro x c hc
    have : (∫ y in (0 : ℝ)..π, u (at_ x y)) = ∫ _ in (0 : ℝ)..π, c :=
      integral_congr fun y hy => hc y (by rwa [uIcc_of_le hπ.le] at hy)
    simp only [hm, this, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  obtain ⟨X1, hX1⟩ := hlow
  obtain ⟨X2, hX2⟩ := hhigh
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = max (max X1 X2) 0 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact le_max_right _ _
  have hm1 : m (-X) = 1 := by
    refine hmconst _ _ fun y hy => ?_
    rw [hu]; refine smooth_of_one_le ?_
    have := hX1 (at_ (-X) y) (at_mem_T hy) (by
      rw [at_re, neg_le_neg_iff, hX]; exact (le_max_left _ _).trans (le_max_left _ _))
    simp only [ht]; rw [le_div_iff₀ hD0]; linarith
  have hm0 : m X = 0 := by
    refine hmconst _ _ fun y hy => ?_
    rw [hu]; refine smooth_of_nonpos ?_
    have := hX2 (at_ X y) (at_mem_T hy) (by
      rw [at_re, hX]; exact (le_max_right _ _).trans (le_max_left _ _))
    simp only [ht]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le
  obtain ⟨x₀, -, hx₀⟩ : ∃ x₀ ∈ Icc (-X) X, m x₀ = 1 / 2 := by
    have h := intermediate_value_Icc' (by linarith : -X ≤ X) hmcont.continuousOn
    exact h ⟨by rw [hm0]; norm_num, by rw [hm1]; norm_num⟩
  -- the section near the middle level
  obtain ⟨s, hs, hsosc⟩ := hosc (x₀ - 1)
  rw [sub_add_cancel] at hs
  have hms : |m x₀ - m s| ≤ 3 / 2 / r := by
    refine (hmlip s x₀ hs.2.le).trans ?_
    have : Real.sqrt (x₀ - s) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [hs.1]
    gcongr
    exact mul_le_of_le_one_right (by norm_num) this
  have hmean : ∀ x c δ : ℝ, (∀ y ∈ Icc (0 : ℝ) π, |u (at_ x y) - c| ≤ δ) → |m x - c| ≤ δ := by
    intro x c δ hc
    have hi : IntervalIntegrable (fun y => u (at_ x y)) volume 0 π :=
      (hcsec x).intervalIntegrable_of_Icc hπ.le
    have he : π * (m x - c) = ∫ y in (0 : ℝ)..π, (u (at_ x y) - c) := by
      rw [integral_sub hi intervalIntegrable_const]
      simp only [hm, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp
    have h1 : ‖∫ y in (0 : ℝ)..π, (u (at_ x y) - c)‖ ≤ δ * |π - 0| := by
      refine norm_integral_le_of_norm_le_const fun y hy => ?_
      rw [uIoc_of_le hπ.le] at hy
      exact hc y (Ioc_subset_Icc_self hy)
    rw [← he, Real.norm_eq_abs, abs_mul, abs_of_pos hπ, sub_zero, abs_of_pos hπ,
      mul_comm δ] at h1
    exact le_of_mul_le_mul_left h1 hπ
  have hδ : 3 / 2 / r + 3 / 2 * π / r ≤ 7 / 100 := by
    rw [← add_div, div_le_iff₀ hr0]; nlinarith
  have hus : ∀ y ∈ Icc (0 : ℝ) π, |u (at_ s y) - 1 / 2| ≤ 7 / 100 := by
    intro y hy
    have h1 : |m s - u (at_ s y)| ≤ 3 / 2 * π / r :=
      hmean s _ _ fun y' hy' => hsosc y hy y' hy'
    have h2 : |u (at_ s y) - 1 / 2| ≤ |m s - u (at_ s y)| + |m x₀ - m s| := by
      rw [← hx₀, abs_sub_comm (m s), abs_sub_comm (m x₀)]
      exact abs_sub_le _ _ _
    linarith
  have hsneg : s < 0 := by
    by_contra hc
    have h1 := hus y₀ hy₀
    have h2 : u (at_ s y₀) = 0 := by
      simp only [hu, ht]
      refine smooth_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hD0.le)
      have := hbank s (not_lt.1 hc)
      linarith
    rw [h2, abs_le] at h1
    linarith [h1.1]
  have hsfar : s < -D / 16 := by
    obtain ⟨x₁, hx₁, hx₁osc⟩ := hosc 0
    have h1 : |m x₁ - 0| ≤ 3 / 2 * π / r := by
      refine hmean x₁ 0 _ fun y hy => ?_
      have h0 : u (at_ x₁ y₀) = 0 := by
        simp only [hu, ht]
        refine smooth_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hD0.le)
        have := hbank x₁ hx₁.1.le
        linarith
      rw [← h0]; exact hx₁osc y₀ hy₀ y hy
    have h2 : |m s - 1 / 2| ≤ 7 / 100 := hmean s _ _ hus
    have h3 := hmlip s x₁ (hsneg.le.trans hx₁.1.le)
    have h4 : 3 / 2 * π / r ≤ 5 / 100 := by
      rw [div_le_iff₀ hr0]; nlinarith
    have h5 : 38 / 100 ≤ |m x₁ - m s| := by
      rw [sub_zero] at h1
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      have a1 := abs_le.1 h1
      have a2 := abs_le.1 h2
      linarith [a1.2, a2.1]
    have h6 : 38 / 150 * r ≤ Real.sqrt (x₁ - s) := by
      have h := h5.trans h3
      rw [le_div_iff₀ hr0] at h
      linarith
    have h7 := pow_le_pow_left₀ (by positivity) h6 2
    rw [Real.sq_sqrt (by linarith [hx₁.1]), mul_pow, hr2] at h7
    have h8 := hx₁.2
    linarith
  refine ⟨s, hsfar, fun y hy => ?_⟩
  have h := abs_le.1 (hus y hy)
  have ht1 : 2 / 5 < t (at_ s y) := by
    by_contra hc
    have h2 := monotone_smooth (not_lt.1 hc)
    rw [smooth_of_mem (t := 2 / 5) ⟨by norm_num, by norm_num⟩] at h2
    have : u (at_ s y) ≤ 44 / 125 := by rw [hu]; exact h2.trans_eq (by norm_num)
    linarith [h.1]
  have ht2 : t (at_ s y) < 3 / 5 := by
    by_contra hc
    have h2 := monotone_smooth (not_lt.1 hc)
    rw [smooth_of_mem (t := 3 / 5) ⟨by norm_num, by norm_num⟩] at h2
    have : 81 / 125 ≤ u (at_ s y) := by rw [hu]; exact le_trans (by norm_num) h2
    linarith [h.2]
  simp only [ht] at ht1 ht2
  rw [lt_div_iff₀ hD0] at ht1
  rw [div_lt_iff₀ hD0] at ht2
  exact ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N10_7Band
