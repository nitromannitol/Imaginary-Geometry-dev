import IGBlueprint.Lib.N39_1

/-!
# Node 39.4: differences in a round ring

`ring_pair`: the double integral of `(u z - u w)²` over a ring is at most a constant times the fourth power of the scale times the energy in the ring.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib

/-- Two values on an interval. -/
theorem two_val {g dg : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (dg t) t) (hdg : Continuous dg) {p q s t : ℝ} (hs : s ∈ Ioo p q) (ht : t ∈ Ioo p q) :
    ENNReal.ofReal ((g s - g t) ^ 2) ≤ ENNReal.ofReal (q - p) * ∫⁻ x in Ioo p q, ENNReal.ofReal (dg x ^ 2) := by
  have hi : IntegrableOn (fun x => |dg x|) (Icc p q) := hdg.abs.integrableOn_Icc
  have h1 : |g s - g t| ≤ ∫ x in Icc p q, |dg x| := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x) (hdg.intervalIntegrable t s), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    simp only [Real.norm_eq_abs]
    exact setIntegral_mono_set hi (.of_forall fun s => abs_nonneg _)
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs))).eventuallyLE
  have h2 := N39_1.sq_lintegral_le (μ := volume.restrict (Icc p q)) (f := fun s => ENNReal.ofReal |dg s|)
    hdg.abs.measurable.ennreal_ofReal.aemeasurable
  rw [Measure.restrict_apply_univ, Real.volume_Icc] at h2
  calc ENNReal.ofReal ((g s - g t) ^ 2) = ENNReal.ofReal |g s - g t| ^ 2 := by rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ ENNReal.ofReal (∫ x in Icc p q, |dg x|) ^ 2 := by gcongr
    _ = (∫⁻ x in Icc p q, ENNReal.ofReal |dg x|) ^ 2 := by
        rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun s => abs_nonneg _)]
    _ ≤ _ := h2
    _ = _ := by
        rw [mul_comm, setLIntegral_congr (Ioo_ae_eq_Icc (a := p) (b := q)).symm]
        congr 1
        refine lintegral_congr fun s => ?_
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The open ring. -/
def rng (x : ℂ) (a b : ℝ) : Set ℂ := {z | ‖z - x‖ ∈ Ioo a b}

/-- The point with polar coordinates. -/
def pt' (x : ℂ) (ρ θ : ℝ) : ℂ := x + (ρ : ℂ) * Complex.exp (θ * Complex.I)

theorem pt_cont (x : ℂ) : Continuous fun q : ℝ × ℝ => pt' x q.1 q.2 := by unfold pt'; fun_prop

theorem ang_deriv {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) (ρ θ : ℝ) :
    HasDerivAt (fun t => u (pt' x ρ t)) (fderiv ℝ u (pt' x ρ θ) ((ρ : ℂ) * (Complex.exp (θ * Complex.I) * Complex.I))) θ := by
  have h := ((hasDerivAt_id' (θ : ℂ)).mul_const Complex.I).cexp
  have h2 := (h.comp_ofReal.const_mul (ρ : ℂ)).const_add x
  refine (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ (h2.congr_deriv ?_)
  rw [one_mul]

theorem rad_deriv {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) (ρ θ : ℝ) :
    HasDerivAt (fun s => u (pt' x s θ)) (fderiv ℝ u (pt' x ρ θ) (Complex.exp (θ * Complex.I))) ρ := by
  have h2 := (((hasDerivAt_id' (ρ : ℂ)).comp_ofReal).mul_const (Complex.exp (θ * Complex.I))).const_add x
  refine (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ρ (h2.congr_deriv ?_)
  rw [one_mul]

/-- The energy density in polar coordinates. -/
def De (u : ℂ → ℝ) (x : ℂ) (s φ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖fderiv ℝ u (pt' x s φ)‖ ^ 2)

theorem De_meas {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) : Measurable fun q : ℝ × ℝ => De u x q.1 q.2 := by
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hp := pt_cont x
  exact (by fun_prop : Continuous fun q : ℝ × ℝ => ‖fderiv ℝ u (pt' x q.1 q.2)‖ ^ 2).measurable.ennreal_ofReal

theorem De_int {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) {a b : ℝ} (ha : 0 < a) :
    ∫⁻ z in rng x a b, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) = ∫⁻ s in Ioo a b, ∫⁻ φ in Ioo (-π) π, ENNReal.ofReal s * De u x s φ :=
  N39_1.polar_annulus x ha.le _ ((hu.continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal

theorem ang_bd {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) {a b : ℝ} (ha : 0 < a) {s : ℝ} (hs : s ∈ Ioo a b) {θ θ' : ℝ} (hθ : θ ∈ Ioo (-π) π)
    (hθ' : θ' ∈ Ioo (-π) π) : ENNReal.ofReal ((u (pt' x s θ) - u (pt' x s θ')) ^ 2) ≤
      ENNReal.ofReal (2 * π) * (ENNReal.ofReal (b ^ 2) * ∫⁻ φ in Ioo (-π) π, De u x s φ) := by
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hpt : Continuous fun θ => pt' x s θ := (pt_cont x).comp (by fun_prop : Continuous fun θ : ℝ => (s, θ))
  refine (two_val (fun t => ang_deriv hu x s t) ((hD.comp hpt).clm_apply (by fun_prop)) hθ hθ').trans ?_
  rw [show π - -π = 2 * π by ring]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun φ => ?_
  unfold De
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := (fderiv ℝ u (pt' x s φ)).le_opNorm ((s : ℂ) * (Complex.exp (φ * Complex.I) * Complex.I))
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (ha.trans hs.1).le, Real.norm_eq_abs] at h1
  rw [← sq_abs]
  calc _ ≤ (‖fderiv ℝ u (pt' x s φ)‖ * s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = s ^ 2 * ‖fderiv ℝ u (pt' x s φ)‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.trans hs.1).le hs.2.le 2) (sq_nonneg _)

theorem rad_bd {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) {a b : ℝ} (ha : 0 < a) {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b)
    (θ : ℝ) : ENNReal.ofReal ((u (pt' x s θ) - u (pt' x s' θ)) ^ 2) ≤
      ENNReal.ofReal b * (ENNReal.ofReal a⁻¹ * ∫⁻ t in Ioo a b, ENNReal.ofReal t * De u x t θ) := by
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hpc : Continuous fun s => pt' x s θ := (pt_cont x).comp (by fun_prop : Continuous fun s : ℝ => (s, θ))
  refine (two_val (fun t => rad_deriv hu x t θ) ((hD.comp hpc).clm_apply (by fun_prop)) hs hs').trans ?_
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have ht0 := ha.trans ht.1
  unfold De
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := (fderiv ℝ u (pt' x t θ)).le_opNorm (Complex.exp (θ * Complex.I))
  rw [Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs] at h1
  rw [← sq_abs]
  have h2 : 1 ≤ a⁻¹ * t := by rw [inv_mul_eq_div, le_div_iff₀ ha, one_mul]; exact ht.1.le
  calc _ ≤ ‖fderiv ℝ u (pt' x t θ)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) h2

theorem sq_two (p q r : ℝ) : ENNReal.ofReal ((p - r) ^ 2) ≤ 2 * ENNReal.ofReal ((p - q) ^ 2) + 2 * ENNReal.ofReal ((q - r) ^ 2) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((p - q) - (q - r))])

/-- The bound of the radial part, as a function of the angle. -/
def Yb (u : ℂ → ℝ) (x : ℂ) (a b θ : ℝ) : ℝ≥0∞ := ENNReal.ofReal b * (ENNReal.ofReal a⁻¹ * ∫⁻ t in Ioo a b, ENNReal.ofReal t * De u x t θ)

theorem Yb_swap_meas {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.2 * De u x q.2 q.1 := by
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have h1 : Continuous fun q : ℝ × ℝ => pt' x q.2 q.1 := by unfold pt'; fun_prop
  have h2 : Measurable fun q : ℝ × ℝ => De u x q.2 q.1 := (by fun_prop : Continuous fun q : ℝ × ℝ => ‖fderiv ℝ u (pt' x q.2 q.1)‖ ^ 2).measurable.ennreal_ofReal
  have h3 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.2 := measurable_snd.ennreal_ofReal
  exact h3.mul h2

theorem De_mul_meas {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * De u x q.1 q.2 := by
  have h3 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 := measurable_fst.ennreal_ofReal
  exact h3.mul (De_meas hu x)

theorem Yb_meas {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) (a b : ℝ) : Measurable (Yb u x a b) :=
  measurable_const.mul (measurable_const.mul (Measurable.lintegral_prod_right' (Yb_swap_meas hu x)))

theorem Yb_int {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) {a b : ℝ} (ha : 0 < a) :
    ∫⁻ θ in Ioo (-π) π, Yb u x a b θ = ENNReal.ofReal b * (ENNReal.ofReal a⁻¹ * ∫⁻ z in rng x a b, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)) := by
  unfold Yb
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, De_int hu x ha]
  congr 2
  have h := Yb_swap_meas hu x
  exact lintegral_lintegral_swap (f := fun θ t => ENNReal.ofReal t * De u x t θ) h.aemeasurable

/-- The inner integral. -/
theorem ring_in {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) {a b : ℝ} (ha : 0 < a) {s : ℝ} (hs : s ∈ Ioo a b) {θ : ℝ}
    (hθ : θ ∈ Ioo (-π) π) : ∫⁻ w in rng x a b, ENNReal.ofReal ((u (pt' x s θ) - u w) ^ 2) ≤
      ENNReal.ofReal b * (2 * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal (b ^ 2) * ∫⁻ φ in Ioo (-π) π, De u x s φ))) +
        2 * (ENNReal.ofReal b * (ENNReal.ofReal a⁻¹ * ∫⁻ z in rng x a b, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)))) * ENNReal.ofReal b := by
  have hc := hu.continuous
  have hvΘ : volume (Ioo (-π) π) = ENNReal.ofReal (2 * π) := by rw [Real.volume_Ioo]; congr 1; ring
  have hvI : volume (Ioo a b) ≤ ENNReal.ofReal b := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have e1 := N39_1.polar_annulus x (ρ1 := a) (ρ2 := b) ha.le (fun w => ENNReal.ofReal ((u (pt' x s θ) - u w) ^ 2))
    (by fun_prop : Continuous fun w => (u (pt' x s θ) - u w) ^ 2).measurable.ennreal_ofReal
  refine e1.le.trans ?_
  set X := ENNReal.ofReal (2 * π) * (ENNReal.ofReal (b ^ 2) * ∫⁻ φ in Ioo (-π) π, De u x s φ)
  have hYm := Yb_meas hu x a b
  rw [← Yb_int hu x ha]
  have h1 : ∀ s' ∈ Ioo a b, ∫⁻ θ' in Ioo (-π) π, ENNReal.ofReal s' * ENNReal.ofReal ((u (pt' x s θ) - u (pt' x s' θ')) ^ 2) ≤
      ENNReal.ofReal b * (2 * (ENNReal.ofReal (2 * π) * X) + 2 * ∫⁻ θ' in Ioo (-π) π, Yb u x a b θ') := by
    intro s' hs'
    calc _ ≤ ∫⁻ θ' in Ioo (-π) π, ENNReal.ofReal b * (2 * X + 2 * Yb u x a b θ') := by
          refine setLIntegral_mono' measurableSet_Ioo fun θ' hθ' => mul_le_mul' (ENNReal.ofReal_le_ofReal hs'.2.le) ?_
          exact (sq_two _ (u (pt' x s θ')) _).trans
            (add_le_add (mul_le_mul_right (ang_bd hu x ha hs hθ hθ') 2) (mul_le_mul_right (rad_bd hu x ha hs hs' θ') 2))
      _ = _ := by
          rw [lintegral_const_mul _ ((hYm.const_mul 2).const_add _), lintegral_add_left measurable_const, setLIntegral_const, hvΘ,
            lintegral_const_mul _ hYm]
          ring
  refine (setLIntegral_mono' measurableSet_Ioo h1).trans ?_
  rw [setLIntegral_const]
  exact mul_le_mul_right hvI _

theorem ring_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (I E : ℝ≥0∞) :
    ENNReal.ofReal (2 * π) * (ENNReal.ofReal b * (2 * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal (b ^ 2) * I)))) * ENNReal.ofReal b) +
      ENNReal.ofReal (2 * π) * (ENNReal.ofReal b * (ENNReal.ofReal b * (2 * (ENNReal.ofReal b * (ENNReal.ofReal a⁻¹ * E))) * ENNReal.ofReal b)) * ENNReal.ofReal b =
    ENNReal.ofReal (2 * (2 * π) ^ 3 * b ^ 4) * I + ENNReal.ofReal (4 * π * b ^ 5 / a) * E := by
  have h4 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hπ := Real.pi_pos
  have hai : 0 ≤ a⁻¹ := by positivity
  rw [h4, show 4 * π * b ^ 5 / a = 2 * π * b * b * 2 * b * a⁻¹ * b * b by field_simp; ring,
    show 2 * (2 * π) ^ 3 * b ^ 4 = 2 * π * b * 2 * (2 * π) * (2 * π) * b ^ 2 * b by ring]
  have hP : ∀ p q : ℝ, 0 ≤ p → ENNReal.ofReal (p * q) = ENNReal.ofReal p * ENNReal.ofReal q := fun p q h => ENNReal.ofReal_mul h
  rw [hP _ b (by positivity), hP _ (b ^ 2) (by positivity), hP _ (2 * π) (by positivity), hP _ (2 * π) (by positivity), hP _ 2 (by positivity),
    hP _ b (by positivity), hP _ b (by positivity), hP _ b (by positivity), hP _ a⁻¹ (by positivity), hP _ b (by positivity), hP _ 2 (by positivity),
    hP _ b (by positivity), hP _ b (by positivity)]
  ring

/-- **Differences in a ring.** -/
theorem ring_pair {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫⁻ z in rng x a b, ∫⁻ w in rng x a b, ENNReal.ofReal ((u z - u w) ^ 2) ≤
      ENNReal.ofReal (2 * (2 * π) ^ 3 * b ^ 4 + 4 * π * b ^ 5 / a) * ∫⁻ z in rng x a b, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  have hb : 0 < b := ha.trans hab
  have hc := hu.continuous
  have hvΘ : volume (Ioo (-π) π) = ENNReal.ofReal (2 * π) := by rw [Real.volume_Ioo]; congr 1; ring
  have hvI : volume (Ioo a b) ≤ ENNReal.ofReal b := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have e2 := N39_1.polar_annulus x (ρ1 := a) (ρ2 := b) ha.le (fun z => ∫⁻ w in rng x a b, ENNReal.ofReal ((u z - u w) ^ 2))
    (Measurable.lintegral_prod_right' (f := fun q : ℂ × ℂ => ENNReal.ofReal ((u q.1 - u q.2) ^ 2))
      (by fun_prop : Continuous fun q : ℂ × ℂ => (u q.1 - u q.2) ^ 2).measurable.ennreal_ofReal)
  refine e2.le.trans ?_
  have hE := De_int hu x (b := b) ha
  set E := ∫⁻ z in rng x a b, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)
  set k := ENNReal.ofReal (2 * π) * (ENNReal.ofReal b * (ENNReal.ofReal b * (2 * (ENNReal.ofReal b * (ENNReal.ofReal a⁻¹ * E))) * ENNReal.ofReal b)) with hk
  let J : ℝ → ℝ≥0∞ := fun s => ∫⁻ φ in Ioo (-π) π, ENNReal.ofReal s * De u x s φ
  have hJm : Measurable J := Measurable.lintegral_prod_right' (De_mul_meas hu x)
  let c : ℝ≥0∞ → ℝ≥0∞ := fun I =>
    ENNReal.ofReal (2 * π) * (ENNReal.ofReal b * (2 * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal (b ^ 2) * I)))) * ENNReal.ofReal b)
  have hcm : ∀ I, c I = c 1 * I := fun I => by simp only [c]; ring
  have h3 : ∀ s ∈ Ioo a b, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal s * (∫⁻ w in rng x a b, ENNReal.ofReal ((u (pt' x s θ) - u w) ^ 2)) ≤ c (J s) + k := by
    intro s hs
    have hJ : J s = ENNReal.ofReal s * ∫⁻ φ in Ioo (-π) π, De u x s φ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    refine (setLIntegral_mono' measurableSet_Ioo fun θ hθ => mul_le_mul_right (ring_in hu x ha hs hθ) _).trans ?_
    rw [setLIntegral_const, hvΘ, hJ]
    set I₀ := ∫⁻ φ in Ioo (-π) π, De u x s φ
    calc _ = c (ENNReal.ofReal s * I₀) + ENNReal.ofReal (2 * π) * (ENNReal.ofReal s * (ENNReal.ofReal b * (2 * (ENNReal.ofReal b * (ENNReal.ofReal a⁻¹ * E))) * ENNReal.ofReal b)) := by
          simp only [c]; ring
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [hk]
          exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs.2.le) _) _
  refine (setLIntegral_mono' measurableSet_Ioo h3).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have h5 : ∫⁻ s in Ioo a b, c (J s) = c E := by
    simp only [hcm (J _)]
    rw [lintegral_const_mul _ hJm, hcm E, hE]
  rw [h5, ENNReal.ofReal_add (by positivity) (by positivity), add_mul, ← ring_sum ha hb E E]
  exact add_le_add le_rfl (mul_le_mul_right hvI _)

end IGBlueprint.Lib.N39_4Fin
