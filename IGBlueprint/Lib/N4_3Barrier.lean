import InteractingSLE.Spec.Supplement.G12LowLyap

/-!
# A bounded barrier for a fresh landing

The drift of the log ratio has strictly negative left limit and nonpositive
right limit. The centered reciprocal cosh from G12 alone is inadequate
at the critical right limit. Instead shift the inflection of the decreasing
hyperbolic tangent to the left. To the left of zero the drift absorbs the
concave part. On the right the convex part already pays for the budget.
-/

set_option autoImplicit false
noncomputable section

open Real InteractingSLE.Supp7.G12Low
namespace IGBlueprint.Lib.N4_3

def barrier (a y : ℝ) : ℝ := -sinh (a*y+1) / cosh (a*y+1)
def slope (a y : ℝ) : ℝ := -a / cosh (a*y+1)^2
def curvature (a y : ℝ) : ℝ := 2*a^2*sinh (a*y+1) / cosh (a*y+1)^3
def generator (κ m p a y : ℝ) : ℝ :=
  κ / 2 * curvature a y + lowDrift m p y * slope a y

theorem barrier_deriv (a y : ℝ) : HasDerivAt (barrier a) (slope a y) y := by
  have h : HasDerivAt (fun t : ℝ => a*t+1) a y := by
    simpa using (((hasDerivAt_id y).const_mul a).add_const 1)
  have hs := (hasDerivAt_sinh _).comp y h
  have hc := (hasDerivAt_cosh _).comp y h
  refine (hs.neg.div hc (cosh_pos _).ne').congr_deriv ?_
  simp only [Function.comp_apply, Pi.neg_apply, slope]
  congr 1
  have he := congrArg (fun z : ℝ => a*z) (cosh_sq (a*y+1))
  linarith only [he]

theorem slope_deriv (a y : ℝ) : HasDerivAt (slope a) (curvature a y) y := by
  have h : HasDerivAt (fun t : ℝ => a*t+1) a y := by
    simpa using (((hasDerivAt_id y).const_mul a).add_const 1)
  have hc := (hasDerivAt_cosh _).comp y h
  refine ((hasDerivAt_const y (-a)).div (hc.pow 2)
    (pow_ne_zero 2 (cosh_pos _).ne')).congr_deriv ?_
  simp only [Function.comp_apply, curvature]
  have hp := cosh_pos (a*y+1)
  norm_num
  field_simp

theorem smooth_barrier {n : WithTop ℕ∞} (a : ℝ) : ContDiff ℝ n (barrier a) := by
  have h : ContDiff ℝ n fun t : ℝ => a*t+1 := by fun_prop
  exact (contDiff_sinh.comp h).neg.div (contDiff_cosh.comp h) fun _ => (cosh_pos _).ne'

theorem continuous_slope (a : ℝ) : Continuous (slope a) :=
  continuous_iff_continuousAt.2 fun y => (slope_deriv a y).continuousAt

theorem continuous_curvature (a : ℝ) : Continuous (curvature a) := by
  unfold curvature
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ => pow_ne_zero 3 (cosh_pos _).ne'

theorem abs_barrier_le (a y : ℝ) : |barrier a y| ≤ 1 := by
  rw [barrier, abs_div, abs_neg, abs_of_pos (cosh_pos _), div_le_iff₀ (cosh_pos _), one_mul]
  refine abs_le.2 ⟨?_, (sinh_lt_cosh (x := a*y+1)).le⟩
  have h := sinh_lt_cosh (x := -(a*y+1))
  rw [sinh_neg, cosh_neg] at h
  linarith

private theorem right_convex {z : ℝ} (hz : 1 ≤ z) : cosh z / 2 ≤ sinh z := by
  have h : 2 ≤ exp z := by linarith [add_one_le_exp z]
  have h' : exp (-z) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  rw [cosh_eq, sinh_eq]
  linarith

theorem generator_ge {κ m p a : ℝ} (hk : 0 < κ) (hm : 4 * κ * a ≤ -m)
    (hp : p ≤ 0) (ha : 0 < a) (y : ℝ) :
    κ * a^2 / (2 * cosh (a*y+1)^2) ≤ generator κ m p a y := by
  set z := a*y+1
  have hc := cosh_pos z
  have hka : 0 < κ*a := by positivity
  have hm0 : m < 0 := by linarith
  have hd : lowDrift m p y = (m * exp (-y) + p) / (1 + exp (-y)) := by
    unfold lowDrift
    field_simp
    ring
  have hmain : κ*a/2 * cosh z ≤ κ*a*sinh z - lowDrift m p y * cosh z := by
    rcases le_total 0 y with hy|hy
    · have hb : lowDrift m p y ≤ 0 := by
        rw [hd]
        exact div_nonpos_of_nonpos_of_nonneg
          (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hm0.le (exp_pos _).le) hp) (by positivity)
      have hs := right_convex (z := z) (by unfold z; nlinarith)
      linarith [mul_le_mul_of_nonneg_left hs hka.le,
        mul_nonpos_of_nonpos_of_nonneg hb hc.le]
    · have he : 1 ≤ exp (-y) := by linarith [add_one_le_exp (-y)]
      have hb : lowDrift m p y ≤ m/2 := by
        rw [hd, div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonpos_left he hm0.le]
      have hs := sinh_lt_cosh (x := -z)
      rw [sinh_neg, cosh_neg] at hs
      have hn : lowDrift m p y ≤ -(2*κ*a) := by linarith
      linarith [mul_lt_mul_of_pos_left hs hka, mul_le_mul_of_nonneg_right hn hc.le, mul_pos hka hc]
  unfold generator slope curvature
  change κ * a^2 / (2 * cosh z^2) ≤
    κ / 2 * (2*a^2*sinh z / cosh z^3) + lowDrift m p y * (-a / cosh z^2)
  field_simp
  <;> linarith [mul_le_mul_of_nonneg_left hmain ha.le]

theorem slope_control {κ m p a : ℝ} (hk : 0 < κ) (hm : 4 * κ * a ≤ -m)
    (hp : p ≤ 0) (ha : 0 < a) (y : ℝ) :
    slope a y ^ 2 ≤ 2 / κ * generator κ m p a y := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (generator_ge hk hm hp ha y)
    (show 0 ≤ 2 / κ by positivity))
  have hc := one_le_cosh (a*y+1)
  have hc' := cosh_pos (a*y+1)
  rw [slope, div_pow, neg_sq]
  field_simp
  <;> nlinarith [sq_nonneg (cosh (a*y+1)-1)]

theorem shift_bound {a : ℝ} (ha : 0 < a) (hal : a ≤ 1/2) (y : ℝ) :
    cosh (a*y+1) ≤ 2 * cosh 1 * cosh (y/2) := by
  have ha' : cosh (a*y) ≤ cosh (y/2) := by
    rw [cosh_le_cosh, abs_mul, abs_of_pos ha, abs_div, abs_two]
    linarith [mul_le_mul_of_nonneg_right hal (abs_nonneg y)]
  rw [cosh_add]
  have hs := sinh_lt_cosh (x := a*y)
  have h1 : 0 ≤ sinh 1 := sinh_nonneg_iff.2 (by norm_num)
  linarith [mul_le_mul_of_nonneg_right (hs.le.trans ha') h1,
    mul_le_mul_of_nonneg_left (sinh_lt_cosh (x := 1)).le (cosh_pos (y/2)).le,
    mul_le_mul_of_nonneg_right ha' (cosh_pos 1).le]

def rate (κ m : ℝ) := min (1/2) (-m / (4*κ))
def cost (κ m : ℝ) := 4 * (2*cosh 1)^2 / (κ * rate κ m ^ 2)

theorem rate_pos {κ m : ℝ} (hk : 0 < κ) (hm : m < 0) : 0 < rate κ m :=
  lt_min (by norm_num) (div_pos (neg_pos.mpr hm) (by positivity))

theorem rate_bound {κ m : ℝ} (hk : 0 < κ) : 4 * κ * rate κ m ≤ -m := by
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _

theorem cost_pos {κ m : ℝ} (hk : 0 < κ) (hm : m < 0) : 0 < cost κ m := by
  have h := rate_pos hk hm
  have hc := cosh_pos 1
  unfold cost
  positivity

theorem budget_le_generator {κ m p o e : ℝ} (hk : 0 < κ) (hm : m < 0)
    (hp : p ≤ 0) (ho : 0 < o) (he : 0 < e) :
    4 * e / ((o + e) ^ 2 * o) + 4 * e / (o + e) ^ 3 ≤
      cost κ m * (generator κ m p (rate κ m) (log o - log e) / o^2) := by
  set y := log o - log e
  have ha := rate_pos hk hm
  have hlo := generator_ge hk (rate_bound (m := m) hk) hp ha y
  refine (budget_le_cosh ho he).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlo (sq_nonneg o))
      (cost_pos hk hm).le))
  have hco := cosh_pos (rate κ m*y+1)
  have hcy := cosh_pos (y/2)
  have h2 := pow_le_pow_left₀ hco.le (shift_bound ha (min_le_left _ _) y) 2
  unfold cost
  change 2 / (o ^ 2 * cosh (y / 2) ^ 2) ≤ _
  field_simp
  <;> rw [mul_comm (rate κ m) y] at h2
  <;> nlinarith only [h2]

/-- Energy absorbs the discrepancy from the true force word.
The square completion follows G12Low.lowGen_sub_ge. -/
theorem generator_energy {κ m p o : ℝ} (hk : 0 < κ) (hm : m < 0) (hp : p ≤ 0)
    (y : ℝ) (ho : 0 < o) (D : ℝ) :
    generator κ m p (rate κ m) y / (2 * o ^ 2) - D ^ 2 / κ ≤
      generator κ m p (rate κ m) y / o ^ 2 - slope (rate κ m) y * D / o := by
  set G := generator κ m p (rate κ m) y
  set x := slope (rate κ m) y
  have hx := slope_control hk (rate_bound (m := m) hk) hp (rate_pos hk hm) y
  have hw : κ*x^2 ≤ 2*G := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk] at hx
    linarith
  have hs := sq_nonneg (κ*x - 2*o*D)
  change G / (2 * o ^ 2) - D ^ 2 / κ ≤ G / o ^ 2 - x * D / o
  field_simp
  <;> linarith [mul_le_mul_of_nonneg_left hw hk.le]

end IGBlueprint.Lib.N4_3
