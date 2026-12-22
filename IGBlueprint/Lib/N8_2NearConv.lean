import InteractingSLE.Spec.Supplement.Aux4EntranceConv
import IGBlueprint.Lib.N8_2JacobiFrom

/-!
# Node 8.2, D1c: weak convergence of the entrance paths of a near mark

A mark at distance `e` from the launch gives a Jacobi diffusion started from `0` at the logarithmic
time `log e` (`N8_2NearBridge`). As `e → 0` its entrance path (`InteractingSLE.Supp12.Aux4.vPath`)
converges in law to that of the stationary diffusion, the entrance path of a mark at the launch.

The arguments are Leo's (`Aux4EntranceMoments`, `Aux4EntranceTight`, `Aux4EntranceConv`), run after
the starting time:

* `from_integral_pow_four_sub_le`: the quartic increment bound after the start;
* `quartProc_of_from`: the same bound at all times for a diffusion that is `0` before its start;
* `isTightMeasureSet_qLaw`: tightness from the quartic bound alone;
* `tendsto_qLaw`: the weak convergence.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology BoundedContinuousFunction
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Sec2.Jacobi InteractingSLE.Supp12.Aux4
open IGBlueprint.Lib.N8_2JacobiFrom

namespace IGBlueprint.Lib.N8_2NearConv

/-! ### The quartic bound after the start -/

section Quartic

variable {Ω : Type*} [MeasurableSpace Ω] {κ a b w₀ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℝ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem from_genInt_eq (_hU : IsJacobiFrom κ a b P U w₀) (n : ℕ) (w x : ℝ) (ω : Ω) :
    ∫ y in w..x, gen κ a b (fun z => z ^ n) (U y ω) = genInt κ a b U n w x ω := by
  simp only [genInt, gen_pow]

omit [IsProbabilityMeasure P] in
theorem from_intervalIntegrable_gen (hU : IsJacobiFrom κ a b P U w₀) (n : ℕ) (w x : ℝ) (ω : Ω) :
    IntervalIntegrable (fun y => dcoef κ a n * U y ω ^ (n - 1) + ccoef κ a b n * U y ω ^ n) volume w x :=
  ((((hU.continuous ω).pow _).const_mul _).add (((hU.continuous ω).pow _).const_mul _)).intervalIntegrable _ _

omit [IsProbabilityMeasure P] in
theorem from_measurable_genInt (hU : IsJacobiFrom κ a b P U w₀) (n : ℕ) {w x : ℝ} (hwx : w ≤ x) :
    Measurable (genInt κ a b U n w x) := by
  have h2 : Measurable fun p : Ω × ℝ => U p.2 p.1 := hU.measurable_uncurry
  have hm : Measurable fun p : Ω × ℝ => dcoef κ a n * U p.2 p.1 ^ (n - 1) + ccoef κ a b n * U p.2 p.1 ^ n :=
    ((h2.pow_const _).const_mul _).add ((h2.pow_const _).const_mul _)
  have : genInt κ a b U n w x = fun ω => ∫ y in Ioc w x,
      (dcoef κ a n * U y ω ^ (n - 1) + ccoef κ a b n * U y ω ^ n) := by
    funext ω; simp only [genInt, intervalIntegral.integral_of_le hwx]
  rw [this]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc w x))
    (f := fun p : Ω × ℝ => dcoef κ a n * U p.2 p.1 ^ (n - 1) + ccoef κ a b n * U p.2 p.1 ^ n)).measurable

omit [IsProbabilityMeasure P] in
theorem from_abs_gen_le (hU : IsJacobiFrom κ a b P U w₀) (n : ℕ) (y : ℝ) (ω : Ω) :
    |dcoef κ a n * U y ω ^ (n - 1) + ccoef κ a b n * U y ω ^ n| ≤ |dcoef κ a n| + |ccoef κ a b n| := by
  have h2 := abs_le_one_of_mem_Icc (hU.pow_mem y ω (n - 1))
  have h3 := abs_le_one_of_mem_Icc (hU.pow_mem y ω n)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  · exact mul_le_of_le_one_right (abs_nonneg _) h2
  · exact mul_le_of_le_one_right (abs_nonneg _) h3

omit [IsProbabilityMeasure P] in
theorem from_abs_genInt_le (hU : IsJacobiFrom κ a b P U w₀) (n : ℕ) {w x : ℝ} (hwx : w ≤ x) (ω : Ω) :
    |genInt κ a b U n w x ω| ≤ (|dcoef κ a n| + |ccoef κ a b n|) * (x - w) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := w) (b := x)
    (f := fun y => dcoef κ a n * U y ω ^ (n - 1) + ccoef κ a b n * U y ω ^ n)
    (C := |dcoef κ a n| + |ccoef κ a b n|) (fun y _ => by
      rw [Real.norm_eq_abs]; exact from_abs_gen_le hU n y ω)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hwx)] at this
  simpa only [genInt, mul_comm] using this

theorem from_integrable_pow_mul_genInt (hU : IsJacobiFrom κ a b P U w₀) (j n : ℕ) {w x : ℝ}
    (hwx : w ≤ x) : Integrable (fun ω => U w ω ^ j * genInt κ a b U n w x ω) P := by
  refine Integrable.of_bound (((hU.measurable w).pow_const j).mul
    (from_measurable_genInt hU n hwx)).aestronglyMeasurable
    ((|dcoef κ a n| + |ccoef κ a b n|) * (x - w)) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_le_one_of_mem_Icc (hU.pow_mem w ω j)
  calc |U w ω ^ j| * |genInt κ a b U n w x ω| ≤ 1 * ((|dcoef κ a n| + |ccoef κ a b n|) * (x - w)) :=
        mul_le_mul h1 (from_abs_genInt_le hU n hwx ω) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem from_integrable_pow_mul_pow (hU : IsJacobiFrom κ a b P U w₀) (j n : ℕ) (w x : ℝ) :
    Integrable (fun ω => U w ω ^ j * U x ω ^ n) P := by
  refine Integrable.of_bound (((hU.measurable w).pow_const j).mul
    ((hU.measurable x).pow_const n)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact abs_mul_abs_le_one (abs_le_one_of_mem_Icc (hU.pow_mem w ω j))
    (abs_le_one_of_mem_Icc (hU.pow_mem x ω n))

/-- **The martingale problem with one earlier time.** -/
theorem from_integral_mul_pow_sub (hU : IsJacobiFrom κ a b P U w₀) (j n : ℕ) {w x : ℝ}
    (hw : w₀ ≤ w) (hwx : w ≤ x) :
    ∫ ω, U w ω ^ j * (U x ω ^ n - U w ω ^ n) ∂P = ∫ ω, U w ω ^ j * genInt κ a b U n w x ω ∂P := by
  have hmp := hU.mart 1 (fun _ => w) (fun _ => j) n w x hw (fun _ => ⟨hw, le_rfl⟩) hwx
  simp only [prodPow, Fin.prod_univ_one, from_genInt_eq hU] at hmp
  have h1 : Integrable (fun ω => U w ω ^ j * (U x ω ^ n - U w ω ^ n)) P :=
    ((from_integrable_pow_mul_pow hU j n w x).sub (from_integrable_pow_mul_pow hU j n w w)).congr
      (ae_of_all _ fun ω => by simp only [Pi.sub_apply]; ring)
  have e : (fun ω => U w ω ^ j * (U x ω ^ n - U w ω ^ n - genInt κ a b U n w x ω)) =
      fun ω => U w ω ^ j * (U x ω ^ n - U w ω ^ n) - U w ω ^ j * genInt κ a b U n w x ω := by
    funext ω; ring
  rw [e, integral_sub h1 (from_integrable_pow_mul_genInt hU j n hwx), sub_eq_zero] at hmp
  exact hmp

/-- **Second moment of an increment.** -/
theorem from_integral_sq_sub_le (hU : IsJacobiFrom κ a b P U w₀) (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {w v : ℝ} (hw : w₀ ≤ w) (hwv : w ≤ v) :
    ∫ ω, (U v ω - U w ω) ^ 2 ∂P ≤ (κ / 8 + (a + b)) * (v - w) := by
  have e1 := from_integral_mul_pow_sub hU 0 2 hw hwv
  have e2 := from_integral_mul_pow_sub hU 1 1 hw hwv
  have i1 : Integrable (fun ω => U w ω ^ 0 * (U v ω ^ 2 - U w ω ^ 2)) P :=
    ((from_integrable_pow_mul_pow hU 0 2 w v).sub (from_integrable_pow_mul_pow hU 0 2 w w)).congr
      (ae_of_all _ fun ω => by simp only [Pi.sub_apply]; ring)
  have i2 : Integrable (fun ω => U w ω ^ 1 * (U v ω ^ 1 - U w ω ^ 1)) P :=
    ((from_integrable_pow_mul_pow hU 1 1 w v).sub (from_integrable_pow_mul_pow hU 1 1 w w)).congr
      (ae_of_all _ fun ω => by simp only [Pi.sub_apply]; ring)
  have hsplit : ∫ ω, (U v ω - U w ω) ^ 2 ∂P = ∫ ω, U w ω ^ 0 * (U v ω ^ 2 - U w ω ^ 2) ∂P -
      2 * ∫ ω, U w ω ^ 1 * (U v ω ^ 1 - U w ω ^ 1) ∂P := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul 2)]
    congr 1; funext ω; ring
  rw [hsplit, e1, e2, ← integral_const_mul,
    ← integral_sub (from_integrable_pow_mul_genInt hU 0 2 hwv) ((from_integrable_pow_mul_genInt hU 1 1 hwv).const_mul 2)]
  -- pointwise bound
  have hpt : ∀ ω, U w ω ^ 0 * genInt κ a b U 2 w v ω - 2 * (U w ω ^ 1 * genInt κ a b U 1 w v ω) ≤
      (κ / 8 + (a + b)) * (v - w) := fun ω => by
    have hrw : U w ω ^ 0 * genInt κ a b U 2 w v ω - 2 * (U w ω ^ 1 * genInt κ a b U 1 w v ω) =
        ∫ y in w..v, q2 κ a b (U w ω) (U y ω) := by
      have e : (fun y => q2 κ a b (U w ω) (U y ω)) = fun y =>
          (dcoef κ a 2 * U y ω ^ (2 - 1) + ccoef κ a b 2 * U y ω ^ 2) -
            2 * (U w ω * (dcoef κ a 1 * U y ω ^ (1 - 1) + ccoef κ a b 1 * U y ω ^ 1)) := by
        funext y; simp only [q2, dcoef, ccoef]; norm_num; ring
      rw [e, intervalIntegral.integral_sub (from_intervalIntegrable_gen hU 2 w v ω)
        (((from_intervalIntegrable_gen hU 1 w v ω).const_mul _).const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [genInt, pow_zero, one_mul, pow_one]
    rw [hrw]
    have hc := hU.continuous ω
    have hcq : Continuous fun y => q2 κ a b (U w ω) (U y ω) := by unfold q2; fun_prop
    exact intervalIntegral_le_mul_of_le hcq hwv fun y _ => q2_le hκ ha hb (hU.mem_Icc y ω) (hU.mem_Icc w ω)
  calc ∫ ω, (U w ω ^ 0 * genInt κ a b U 2 w v ω - 2 * (U w ω ^ 1 * genInt κ a b U 1 w v ω)) ∂P
      ≤ ∫ _ω, (κ / 8 + (a + b)) * (v - w) ∂P :=
        integral_mono ((from_integrable_pow_mul_genInt hU 0 2 hwv).sub
          ((from_integrable_pow_mul_genInt hU 1 1 hwv).const_mul 2)) (integrable_const _) hpt
    _ = (κ / 8 + (a + b)) * (v - w) := by simp

/-- **The fourth-moment bound** `E (U_v − U_w)⁴ ≤ quartC κ a b · (v − w)²`. -/
theorem from_integral_pow_four_sub_le (hU : IsJacobiFrom κ a b P U w₀) (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {w v : ℝ} (hw : w₀ ≤ w) (hwv : w ≤ v) :
    ∫ ω, (U v ω - U w ω) ^ 4 ∂P ≤ quartC κ a b * (v - w) ^ 2 := by
  have hI : ∀ (j n : ℕ), Integrable (fun ω => U w ω ^ j * (U v ω ^ n - U w ω ^ n)) P := fun j n =>
    ((from_integrable_pow_mul_pow hU j n w v).sub (from_integrable_pow_mul_pow hU j n w w)).congr
      (ae_of_all _ fun ω => by simp only [Pi.sub_apply]; ring)
  have hG : ∀ (j n : ℕ), Integrable (fun ω => U w ω ^ j * genInt κ a b U n w v ω) P := fun j n =>
    from_integrable_pow_mul_genInt hU j n hwv
  have hsplit : ∫ ω, (U v ω - U w ω) ^ 4 ∂P =
      -4 * ∫ ω, U w ω ^ 3 * (U v ω ^ 1 - U w ω ^ 1) ∂P + 6 * ∫ ω, U w ω ^ 2 * (U v ω ^ 2 - U w ω ^ 2) ∂P
      - 4 * ∫ ω, U w ω ^ 1 * (U v ω ^ 3 - U w ω ^ 3) ∂P + ∫ ω, U w ω ^ 0 * (U v ω ^ 4 - U w ω ^ 4) ∂P := by
    rw [← integral_comb4 (hI 3 1) (hI 2 2) (hI 1 3) (hI 0 4)]
    congr 1; funext ω; ring
  rw [hsplit, from_integral_mul_pow_sub hU 3 1 hw hwv, from_integral_mul_pow_sub hU 2 2 hw hwv,
    from_integral_mul_pow_sub hU 1 3 hw hwv, from_integral_mul_pow_sub hU 0 4 hw hwv,
    ← integral_comb4 (hG 3 1) (hG 2 2) (hG 1 3) (hG 0 4)]
  -- the pointwise identity with `q4`
  have hrw : ∀ ω, -4 * (U w ω ^ 3 * genInt κ a b U 1 w v ω) + 6 * (U w ω ^ 2 * genInt κ a b U 2 w v ω) -
      4 * (U w ω ^ 1 * genInt κ a b U 3 w v ω) + U w ω ^ 0 * genInt κ a b U 4 w v ω =
      ∫ y in w..v, q4 κ a b (U w ω) (U y ω) := fun ω => by
    have e : (fun y => q4 κ a b (U w ω) (U y ω)) = fun y =>
        -4 * (U w ω ^ 3 * (dcoef κ a 1 * U y ω ^ (1 - 1) + ccoef κ a b 1 * U y ω ^ 1)) +
          6 * (U w ω ^ 2 * (dcoef κ a 2 * U y ω ^ (2 - 1) + ccoef κ a b 2 * U y ω ^ 2)) -
          4 * (U w ω ^ 1 * (dcoef κ a 3 * U y ω ^ (3 - 1) + ccoef κ a b 3 * U y ω ^ 3)) +
          U w ω ^ 0 * (dcoef κ a 4 * U y ω ^ (4 - 1) + ccoef κ a b 4 * U y ω ^ 4) := by
      funext y; simp only [q4, dcoef, ccoef]; norm_num; ring
    have i1 := ((from_intervalIntegrable_gen hU 1 w v ω).const_mul (U w ω ^ 3)).const_mul (-4)
    have i2 := ((from_intervalIntegrable_gen hU 2 w v ω).const_mul (U w ω ^ 2)).const_mul 6
    have i3 := ((from_intervalIntegrable_gen hU 3 w v ω).const_mul (U w ω ^ 1)).const_mul 4
    have i4 := (from_intervalIntegrable_gen hU 4 w v ω).const_mul (U w ω ^ 0)
    rw [e, intervalIntegral.integral_add ((i1.add i2).sub i3) i4, intervalIntegral.integral_sub (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2]
    simp only [intervalIntegral.integral_const_mul, genInt]
  simp only [hrw]
  -- Fubini and the second-moment bound
  have hm2 : Measurable fun p : ℝ × Ω => U p.1 p.2 :=
    hU.measurable_uncurry.comp measurable_swap
  have hq4m : Measurable fun p : ℝ × Ω => q4 κ a b (U w p.2) (U p.1 p.2) := by
    have hw' : Measurable fun p : ℝ × Ω => U w p.2 := (hU.measurable w).comp measurable_snd
    unfold q4; fun_prop
  set C₁ := 3 * κ / 4 + 2 * (a + b) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hpt : ∀ ω, ∫ y in w..v, q4 κ a b (U w ω) (U y ω) ≤ ∫ y in w..v, C₁ * (U y ω - U w ω) ^ 2 := fun ω => by
    have hc := hU.continuous ω
    refine intervalIntegral.integral_mono_on hwv ?_ ?_ fun y _ => ?_
    · exact (show Continuous fun y => q4 κ a b (U w ω) (U y ω) by unfold q4; fun_prop).intervalIntegrable _ _
    · exact (show Continuous fun y => C₁ * (U y ω - U w ω) ^ 2 by fun_prop).intervalIntegrable _ _
    · exact q4_le hκ ha hb (hU.mem_Icc y ω) (hU.mem_Icc w ω)
  have hbd : ∀ p : ℝ × Ω, ‖C₁ * (U p.1 p.2 - U w p.2) ^ 2‖ ≤ C₁ * 1 := fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := hU.mem_Icc p.1 p.2
    have h2 := hU.mem_Icc w p.2
    gcongr
    rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have : IsFiniteMeasure (volume.restrict (uIoc w v)) := by rw [uIoc_of_le hwv]; infer_instance
  have hsq_int : Integrable (fun p : ℝ × Ω => C₁ * (U p.1 p.2 - U w p.2) ^ 2)
      ((volume.restrict (uIoc w v)).prod P) :=
    Integrable.of_bound (by
      have hw' : Measurable fun p : ℝ × Ω => U w p.2 := (hU.measurable w).comp measurable_snd
      fun_prop) _ (ae_of_all _ hbd)
  have hswap := intervalIntegral_integral_swap (μ := P)
    (f := fun y ω => C₁ * (U y ω - U w ω) ^ 2) hsq_int
  have hq4_int : Integrable (fun ω => ∫ y in w..v, q4 κ a b (U w ω) (U y ω)) P := by
    refine Integrable.of_bound ?_ ((3 * κ / 4 + 2 * (a + b)) * 1 * |v - w|) (ae_of_all _ fun ω => ?_)
    · have : (fun ω => ∫ y in w..v, q4 κ a b (U w ω) (U y ω)) = fun ω =>
          ∫ y in Ioc w v, q4 κ a b (U w ω) (U y ω) := by
        funext ω; simp only [intervalIntegral.integral_of_le hwv]
      rw [this]
      exact ((hq4m.comp measurable_swap).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc w v))).aestronglyMeasurable
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (3 * κ / 4 + 2 * (a + b)) * 1) fun y _ => ?_).trans (le_of_eq ?_)
      · have h1 := hU.mem_Icc y ω
        have h2 := hU.mem_Icc w ω
        rw [Real.norm_eq_abs]
        unfold q4
        have hx1 : |U y ω * (1 - U y ω)| ≤ 1 / 4 := by
          rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, sq_nonneg (U y ω - 1 / 2)]
        have hx2 : |a * (1 - U y ω) - b * U y ω| ≤ a + b := by
          rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2]
        have hx3 : |U y ω - U w ω| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        calc |3 * κ * (U y ω * (1 - U y ω)) * (U y ω - U w ω) ^ 2 +
              2 * (a * (1 - U y ω) - b * U y ω) * (U y ω - U w ω) ^ 3|
            ≤ 3 * κ * (1 / 4) * 1 + 2 * (a + b) * 1 := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
                  abs_of_nonneg hκ]
                gcongr
                exact pow_le_one₀ (abs_nonneg _) hx3
              · rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
                gcongr
                exact pow_le_one₀ (abs_nonneg _) hx3
          _ = (3 * κ / 4 + 2 * (a + b)) * 1 := by ring
      · rfl
  calc ∫ ω, (∫ y in w..v, q4 κ a b (U w ω) (U y ω)) ∂P
      ≤ ∫ ω, (∫ y in w..v, C₁ * (U y ω - U w ω) ^ 2) ∂P :=
        integral_mono hq4_int (hsq_int.integral_prod_right.congr (ae_of_all _ fun ω => by
          simp only [intervalIntegral.integral_of_le hwv, uIoc_of_le hwv])) hpt
    _ = ∫ y in w..v, ∫ ω, C₁ * (U y ω - U w ω) ^ 2 ∂P := hswap.symm
    _ ≤ ∫ y in w..v, C₁ * ((κ / 8 + (a + b)) * (y - w)) := by
        refine intervalIntegral.integral_mono_on hwv ?_
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => ?_
        · exact intervalIntegrable_iff.2 hsq_int.integral_prod_left
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (from_integral_sq_sub_le hU hκ ha hb hw hy.1) hC₁0
    _ = quartC κ a b * (v - w) ^ 2 := by
        simp only [quartC, hC₁]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun y => y) w, integral_id]
        ring

end Quartic

/-! ### Processes with a quartic increment bound -/

section Quart

variable {Ω : Type*} [MeasurableSpace Ω] {C : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℝ → Ω → ℝ}

/-- A continuous `[0,1]`-valued process with `E (U_t - U_s)⁴ ≤ C (t - s)²`. -/
structure QuartProc {Ω : Type*} [MeasurableSpace Ω] (C : ℝ) (P : Measure Ω) (U : ℝ → Ω → ℝ) :
    Prop where
  nonneg : 0 ≤ C
  mem_Icc : ∀ u ω, U u ω ∈ Icc (0 : ℝ) 1
  continuous : ∀ ω, Continuous fun u => U u ω
  measurable : ∀ u, Measurable (U u)
  quart : ∀ s t, s ≤ t → ∫ ω, (U t ω - U s ω) ^ 4 ∂P ≤ C * (t - s) ^ 2

/-- A Jacobi diffusion that is `0` before its start satisfies the quartic bound at all times. -/
theorem quartProc_of_from {κ a b w₀ : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hU : IsJacobiFrom κ a b P U w₀) (h0 : ∀ u ≤ w₀, ∀ ω, U u ω = 0) :
    QuartProc (quartC κ a b) P U where
  nonneg := quartC_nonneg hκ ha hb
  mem_Icc := hU.mem_Icc
  continuous := hU.continuous
  measurable := hU.measurable
  quart s t hst := by
    have hC := quartC_nonneg hκ ha hb
    rcases le_total w₀ s with hs | hs
    · exact from_integral_pow_four_sub_le hU hκ ha hb hs hst
    rcases le_total w₀ t with ht | ht
    · have h := from_integral_pow_four_sub_le hU hκ ha hb le_rfl ht
      have e : ∀ ω, (U t ω - U s ω) ^ 4 = (U t ω - U w₀ ω) ^ 4 := fun ω => by
        rw [h0 s hs ω, h0 w₀ le_rfl ω]
      simp only [e]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · have e : ∀ ω, (U t ω - U s ω) ^ 4 = 0 := fun ω => by
        rw [h0 s hs ω, h0 t ht ω]; norm_num
      simp only [e, integral_zero]
      positivity

/-- The angle is a Kolmogorov process with exponents `(4, 2)` and constant `C`. -/
theorem q_isKolmogorovProcess (hU : QuartProc C P U) :
    IsKolmogorovProcess U P 4 2 (C).toNNReal := by
  refine ⟨fun s t => ?_, fun s t => ?_, by norm_num, by norm_num⟩
  · rw [← BorelSpace.measurable_eq (α := ℝ × ℝ)]
    exact (hU.measurable s).prodMk (hU.measurable t)
  · have hint : Integrable (fun ω => (U t ω - U s ω) ^ 4) P := by
      refine Integrable.of_bound (((hU.measurable t).sub (hU.measurable s)).pow_const 4).aestronglyMeasurable
        1 (ae_of_all _ fun ω => ?_)
      have h1 := hU.mem_Icc t ω
      have h2 := hU.mem_Icc s ω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
    have e : ∀ ω, edist (U s ω) (U t ω) ^ (4 : ℝ) = ENNReal.ofReal ((U t ω - U s ω) ^ 4) := by
      intro ω
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs, abs_of_nonneg (by positivity)]
      congr 1
      ring
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by positivity)]
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    have hMe : (((C).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (C) := rfl
    rw [hMe, ← ENNReal.ofReal_mul hU.nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total s t with hst | hst
    · exact (hU.quart s t hst).trans (le_of_eq (by ring))
    · have := hU.quart t s hst
      calc ∫ ω, (U t ω - U s ω) ^ 4 ∂P = ∫ ω, (U s ω - U t ω) ^ 4 ∂P := by
            congr 1; funext ω; ring
        _ ≤ C * (s - t) ^ 2 := this
        _ = _ := by ring

/-- **The Kolmogorov–Chentsov inequality for the angle on `J_n`.** -/
theorem q_lintegral_holderSup_le (hU : QuartProc C P U) (n : ℕ) :
    ∫⁻ ω, holderSup U n ω ∂P ≤ (C).toNNReal * kcConst n :=
  countable_kolmogorov_chentsov (U := Ioo (-((n : ℝ) + 1)) (n + 1)) (c := 3 * (2 * ((n : ℝ≥0∞) + 1)))
    (d := 1) (X := U) (P := P) (p := 4) (q := 2) (M := (C).toNNReal) (β := 1 / 8)
    (Sec2.JacobiExists.isCoverWithBoundedCoveringNumber_Ioo_real.hasBoundedCoveringNumber n)
    (q_isKolmogorovProcess hU).IsAEKolmogorovProcess one_pos (by norm_num) (by norm_num)
    (ratPts n) (fun _ h => h.1)

omit [IsProbabilityMeasure P] in
theorem q_measurable_holderSup (hU : QuartProc C P U) (n : ℕ) : Measurable (holderSup U n) := by
  refine Measurable.iSup fun s => Measurable.iSup fun t => ?_
  exact ((((hU.measurable s).edist (hU.measurable t)).pow_const _)).div_const _

omit [IsProbabilityMeasure P] in
/-- **The Hölder bound on the event `{sup ≤ K}`**, at all points of `J_n`. -/
theorem q_abs_sub_le_of_holderSup_le (hU : QuartProc C P U) {n : ℕ} {ω : Ω} {K : ℝ≥0}
    (hK : holderSup U n ω ≤ K) {s t : ℝ} (hs : s ∈ Ioo (-((n : ℝ) + 1)) (n + 1))
    (ht : t ∈ Ioo (-((n : ℝ) + 1)) (n + 1)) :
    |U s ω - U t ω| ^ 4 ≤ K * |s - t| ^ (1 / 2 : ℝ) := by
  -- at rational points
  have hrat : ∀ s' t' : ratPts n, |U s' ω - U t' ω| ^ 4 ≤ K * |(s' : ℝ) - t'| ^ (1 / 2 : ℝ) := by
    intro s' t'
    have h1 : edist (U s' ω) (U t' ω) ^ (4 : ℝ) / edist s' t' ^ ((1 / 8 : ℝ) * 4) ≤ K :=
      (le_iSup₂ (f := fun (s t : ratPts n) => edist (U s ω) (U t ω) ^ (4 : ℝ) /
        edist s t ^ ((1 / 8 : ℝ) * 4)) s' t').trans hK
    by_cases hst : (s' : ℝ) = t'
    · have : U s' ω = U t' ω := by rw [hst]
      rw [this, sub_self, abs_zero, zero_pow (by norm_num)]
      exact mul_nonneg (NNReal.coe_nonneg K) (Real.rpow_nonneg (abs_nonneg _) _)
    have hpos : 0 < edist s' t' := edist_pos.2 fun h => hst (congrArg Subtype.val h)
    have hfin : edist s' t' ≠ ⊤ := edist_ne_top _ _
    rw [ENNReal.div_le_iff (ENNReal.rpow_pos hpos hfin).ne' (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)]
      at h1
    rw [Subtype.edist_eq, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), show (1 / 8 : ℝ) * 4 = 1 / 2 by norm_num,
      show ((K : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal K from (ENNReal.ofReal_coe_nnreal).symm,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  -- density and continuity
  set S : Set (ℝ × ℝ) := {p | |U p.1 ω - U p.2 ω| ^ 4 ≤ K * |p.1 - p.2| ^ (1 / 2 : ℝ)} with hS
  have hc : Continuous fun u => U u ω := hU.continuous ω
  have hScl : IsClosed S := isClosed_le (by fun_prop) (continuous_const.mul
    ((continuous_abs.comp (continuous_fst.sub continuous_snd)).rpow_const fun _ => Or.inr (by norm_num)))
  set J := Ioo (-((n : ℝ) + 1)) (n + 1)
  have hD : Dense (range fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) := by
    have := (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
    exact this
  have hsub : J ×ˢ J ⊆ closure ((J ×ˢ J) ∩ range fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) :=
    hD.open_subset_closure_inter (isOpen_Ioo.prod isOpen_Ioo)
  have hinS : (J ×ˢ J) ∩ (range fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) ⊆ S := by
    rintro _ ⟨⟨h1, h2⟩, ⟨q, rfl⟩⟩
    exact hrat ⟨q.1, h1, q.1, rfl⟩ ⟨q.2, h2, q.2, rfl⟩
  exact hScl.closure_subset_iff.2 hinS (hsub (show (s, t) ∈ J ×ˢ J from ⟨hs, ht⟩))

open scoped InteractingSLE.Supp12.DSReach.PathMeas in
/-- **Tightness of the laws of the entrance paths** of Jacobi angles with a common quartic constant. -/
theorem isTightMeasureSet_qLaw {R : ℝ≥0} (hR : 0 < R) {C : ℝ} {ι : Type*} {Ω' : ι → Type*}
    [∀ i, MeasurableSpace (Ω' i)] {P' : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (P' i)]
    {U' : ∀ i, ℝ → Ω' i → ℝ} (hU : ∀ i, QuartProc C (P' i) (U' i)) :
    IsTightMeasureSet (range fun i => (P' i).map fun ω => vPath (R := R) (U' i · ω) ((hU i).continuous ω)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hR' : (0 : ℝ) < R := hR
  obtain ⟨ε', hε'0, hε'ε⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
  set N₀ : ℕ := ⌈|Real.log R|⌉₊ with hN₀
  set n : ℕ → ℕ := fun j => j + N₀ with hn
  set Mq' : ℝ≥0 := (max C 0).toNNReal with hMq'
  set L : ℕ → ℝ≥0 := fun j => (kcConst (n j)).toNNReal with hL
  have hLe : ∀ j, kcConst (n j) = L j := fun j => (ENNReal.coe_toNNReal (kcConst_lt_top _).ne).symm
  set K : ℕ → ℝ≥0 := fun j => (Mq' * L j + 1) * 2 ^ (j + 1) / ε'.toNNReal with hK
  have hε'nn : 0 < ε'.toNNReal := Real.toNNReal_pos.2 hε'0
  have hKpos : ∀ j, 0 < K j := fun j => div_pos (by positivity) hε'nn
  -- the bad events
  have hbad : ∀ i j, P' i {ω | (K j : ℝ≥0∞) < holderSup (U' i) (n j) ω} ≤
      ENNReal.ofReal ε' * 2⁻¹ ^ (j + 1) := by
    intro i j
    have hM : (C.toNNReal : ℝ≥0∞) ≤ Mq' :=
      ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (le_max_left _ _))
    calc P' i {ω | (K j : ℝ≥0∞) < holderSup (U' i) (n j) ω}
        ≤ P' i {ω | (K j : ℝ≥0∞) ≤ holderSup (U' i) (n j) ω} :=
          measure_mono fun ω h => by simp only [mem_ofPred_eq] at h ⊢; exact h.le
      _ ≤ (∫⁻ ω, holderSup (U' i) (n j) ω ∂(P' i)) / K j :=
          meas_ge_le_lintegral_div (q_measurable_holderSup (hU i) _).aemeasurable
            (by exact_mod_cast (hKpos j).ne') ENNReal.coe_ne_top
      _ ≤ ((Mq' * L j : ℝ≥0) : ℝ≥0∞) / K j := by
          gcongr
          refine (q_lintegral_holderSup_le (hU i) (n j)).trans ?_
          rw [hLe, ENNReal.coe_mul]
          gcongr
      _ ≤ ENNReal.ofReal ε' * 2⁻¹ ^ (j + 1) := by
          rw [← ENNReal.coe_div (hKpos j).ne', ← ENNReal.ofReal_coe_nnreal]
          rw [show (2⁻¹ : ℝ≥0∞) ^ (j + 1) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (j + 1)) by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
            ← ENNReal.ofReal_mul hε'0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hK, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_one,
            NNReal.coe_ofNat, Real.coe_toNNReal _ hε'0.le]
          have hA : (0 : ℝ) ≤ (Mq' : ℝ) * L j := by positivity
          rw [div_div_eq_mul_div, div_le_iff₀ (by positivity), inv_pow]
          field_simp
          nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (j + 1)]
  -- the compact set
  set ω : ℕ → ℝ := fun k => ⨅ j, modC R K j (1 / ((k : ℝ) + 1)) with hω
  set Cp : Set C(Icc (0 : ℝ≥0) R, ℝ) := {f | (∀ x, f x ∈ Icc (-(R : ℝ)) R) ∧
    ∀ (k : ℕ) x y, dist x y ≤ 1 / ((k : ℝ) + 1) → dist (f x) (f y) ≤ ω k} with hCp
  have hCc : IsCompact Cp :=
    InteractingSLE.Supp12.DSReach.isCompact_modulusSet isCompact_Icc (fun k => by positivity) (tendsto_iInf_modC hR K)
  refine ⟨Cp, hCc, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hmeas := measurable_vPath (R := R) (hU i).measurable (hU i).continuous
  rw [Measure.map_apply hmeas hCc.isClosed.measurableSet.compl]
  have hincl : (fun ω => vPath (R := R) (U' i · ω) ((hU i).continuous ω)) ⁻¹' Cpᶜ ⊆
      ⋃ j, {ω | (K j : ℝ≥0∞) < holderSup (U' i) (n j) ω} := by
    intro ω hω
    by_contra hcon
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hcon
    apply hω
    refine ⟨fun x => ?_, fun k x y hxy => ?_⟩
    · have hx0 : (0 : ℝ) ≤ (x : ℝ≥0) := NNReal.coe_nonneg _
      have hxR : ((x : ℝ≥0) : ℝ) ≤ R := by exact_mod_cast x.2.2
      have hc := clamp01_mem (U' i (Real.log (x : ℝ≥0)) ω)
      simp only [vPath, ContinuousMap.coe_mk]
      constructor <;> nlinarith [hc.1, hc.2]
    · refine le_ciInf fun j => ?_
      have hρ : 0 < (R : ℝ) * Real.exp (-(j : ℝ)) := by positivity
      refine abs_vPath_sub_le ((hU i).continuous ω) hρ (NNReal.coe_nonneg (K j)) (fun s hs t ht => ?_) hxy
      have hlogρ : Real.log ((R : ℝ) * Real.exp (-(j : ℝ))) = Real.log R - j := by
        rw [Real.log_mul hR'.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have habs : |Real.log R| ≤ N₀ := Nat.le_ceil _
      have hmemJ : ∀ u ∈ Icc (Real.log ((R : ℝ) * Real.exp (-(j : ℝ)))) (Real.log R),
          u ∈ Ioo (-((n j : ℕ) + 1 : ℝ)) ((n j : ℕ) + 1) := fun u hu => by
        rw [hlogρ] at hu
        simp only [hn, Nat.cast_add]
        constructor <;> linarith [hu.1, hu.2, neg_abs_le (Real.log R), le_abs_self (Real.log R)]
      exact q_abs_sub_le_of_holderSup_le (hU i) (hcon j) (hmemJ s hs) (hmemJ t ht)
  calc P' i ((fun ω => vPath (R := R) (U' i · ω) ((hU i).continuous ω)) ⁻¹' Cpᶜ)
      ≤ ∑' j, P' i {ω | (K j : ℝ≥0∞) < holderSup (U' i) (n j) ω} :=
        (measure_mono hincl).trans (measure_iUnion_le _)
    _ ≤ ∑' j, ENNReal.ofReal ε' * 2⁻¹ ^ (j + 1) := ENNReal.tsum_le_tsum (hbad i)
    _ = ENNReal.ofReal ε' := by
        have hgeo : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
          simp_rw [pow_succ]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
        rw [ENNReal.tsum_mul_left, hgeo, mul_one]
    _ ≤ ε := hε'ε

end Quart

/-! ### Convergence of the entrance paths -/

section Main

open scoped InteractingSLE.Supp12.DSReach.PathMeas

variable {R : ℝ≥0}

/-- The law of the entrance path of a solution of the Jacobi martingale problem. -/
def qLaw {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {C : ℝ}
    {U' : ℝ → Ω' → ℝ} (hU : QuartProc C P' U') : ProbabilityMeasure C(Icc (0 : ℝ≥0) R, ℝ) :=
  ⟨P'.map fun ω => vPath (R := R) (U' · ω) (hU.continuous ω),
    inferInstance⟩

theorem qLaw_suppV {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {C : ℝ}
    {U' : ℝ → Ω' → ℝ} (hU : QuartProc C P' U') :
    ((qLaw (R := R) hU : ProbabilityMeasure _) : Measure C(Icc (0 : ℝ≥0) R, ℝ)) (suppV R) = 1 := by
  change (P'.map _) (suppV R) = 1
  rw [Measure.map_apply (measurable_vPath hU.measurable hU.continuous) isClosed_suppV.measurableSet]
  convert measure_univ (μ := P')
  ext ω
  simp only [mem_preimage, mem_univ, iff_true]
  intro y
  have hy0 : (0 : ℝ) ≤ (y : ℝ≥0) := NNReal.coe_nonneg _
  have hc := clamp01_mem (U' (Real.log (y : ℝ≥0)) ω)
  simp only [vPath, ContinuousMap.coe_mk]
  exact ⟨mul_nonneg hy0 hc.1, mul_le_of_le_one_right hy0 hc.2⟩

theorem integral_monoB_qLaw {d : ℕ → Icc (0 : ℝ≥0) R} (hdpos : ∀ n, 0 < ((d n : ℝ≥0) : ℝ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {C : ℝ}
    {U' : ℝ → Ω' → ℝ} (hU : QuartProc C P' U') (J : Finset ℕ) (k : J → ℕ) :
    ∫ f, monoB d J k f ∂((qLaw (R := R) hU : ProbabilityMeasure _) : Measure C(Icc (0 : ℝ≥0) R, ℝ)) =
      ∫ ω, ∏ j : J, U' (Real.log ((d j : ℝ≥0) : ℝ)) ω ^ k j ∂P' := by
  change ∫ f, monoB d J k f ∂(P'.map _) = _
  rw [integral_map (measurable_vPath hU.measurable hU.continuous).aemeasurable
    (monoB d J k).continuous.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [monoB, mkOfBound_coe, ContinuousMap.coe_mk, normCoord, vPath]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_div_cancel_left₀ _ (hdpos j).ne']
  have hc := hU.mem_Icc (Real.log ((d j : ℝ≥0) : ℝ)) ω
  have e1 : clamp01 (U' (Real.log ((d j : ℝ≥0) : ℝ)) ω) = U' (Real.log ((d j : ℝ≥0) : ℝ)) ω := by
    simp only [clamp01, min_eq_right hc.2, max_eq_right hc.1]
  rw [e1, e1]

/-- Mixed moments of products indexed by a finite set converge (reindexing `N8_2JacobiFrom.tendsto_prodPow`). -/
theorem tendsto_integral_prod_from {κ a b : ℝ} {ws : ℕ → ℝ} (hκ : 0 ≤ κ) (hab : 0 < a + b)
    (hws : Tendsto ws atTop atBot)
    {Ωs : ℕ → Type*} [∀ m, MeasurableSpace (Ωs m)] {Ps : ∀ m, Measure (Ωs m)} [∀ m, IsProbabilityMeasure (Ps m)]
    {Us : ∀ m, ℝ → Ωs m → ℝ} (hUs : ∀ m, IsJacobiFrom κ a b (Ps m) (Us m) (ws m))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {U' : ℝ → Ω' → ℝ}
    (hU : IsJacobiMP κ a b P' U') (J : Finset ℕ) (t : J → ℝ) (k : J → ℕ) :
    Tendsto (fun m => ∫ ω, ∏ j : J, Us m (t j) ω ^ k j ∂(Ps m)) atTop (𝓝 (∫ ω, ∏ j : J, U' (t j) ω ^ k j ∂P')) := by
  set e := J.equivFin
  have h := N8_2JacobiFrom.tendsto_prodPow hκ hab hws hUs hU J.card (fun i => t (e.symm i))
    (fun i => k (e.symm i))
  have e1 : (fun m => ∫ ω, prodPow (Us m) (fun i => t (e.symm i)) (fun i => k (e.symm i)) ω ∂(Ps m)) =
      fun m => ∫ ω, ∏ j : J, Us m (t j) ω ^ k j ∂(Ps m) := by
    funext m
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [prodPow]
    exact Fintype.prod_equiv e.symm _ _ (fun i => rfl)
  have e2 : ∫ ω, prodPow U' (fun i => t (e.symm i)) (fun i => k (e.symm i)) ω ∂P' =
      ∫ ω, ∏ j : J, U' (t j) ω ^ k j ∂P' := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [prodPow]
    exact Fintype.prod_equiv e.symm _ _ (fun i => rfl)
  rw [e1, e2] at h
  exact h

/-- **Identification of the weak limits** of entrance-path laws along a subsequence. -/
theorem eq_vLaw_of_tendsto_qLaw (hR : 0 < R) {κ a b : ℝ} {ws : ℕ → ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b)
    (hws : Tendsto ws atTop atBot)
    {Ωs : ℕ → Type*} [∀ m, MeasurableSpace (Ωs m)] {Ps : ∀ m, Measure (Ωs m)} [∀ m, IsProbabilityMeasure (Ps m)]
    {Us : ∀ m, ℝ → Ωs m → ℝ} (hUs : ∀ m, IsJacobiFrom κ a b (Ps m) (Us m) (ws m))
    (h0 : ∀ m, ∀ u ≤ ws m, ∀ ω, Us m u ω = 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {U' : ℝ → Ω' → ℝ}
    (hU : IsJacobiMP κ a b P' U') {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {π : ProbabilityMeasure C(Icc (0 : ℝ≥0) R, ℝ)}
    (hlim : Tendsto (fun n => qLaw (R := R) (quartProc_of_from hκ ha.le hb.le (hUs (φ n)) (h0 (φ n)))) atTop (𝓝 π)) : π = vLaw (R := R) hU := by
  obtain ⟨d, hdpos, hd⟩ := exists_dense_pos_seq hR
  have hsupp : (π : Measure C(Icc (0 : ℝ≥0) R, ℝ)) (suppV R) = 1 :=
    Prokhorov.measure_eq_one_of_tendsto_of_isClosed hlim isClosed_suppV
      (Eventually.of_forall fun n => qLaw_suppV (quartProc_of_from hκ ha.le hb.le (hUs (φ n)) (h0 (φ n))))
  have hπprob : IsProbabilityMeasure (π : Measure C(Icc (0 : ℝ≥0) R, ℝ)) := π.2
  have hμprob : IsProbabilityMeasure ((vLaw (R := R) hU : ProbabilityMeasure _) :
    Measure C(Icc (0 : ℝ≥0) R, ℝ)) := (vLaw (R := R) hU).2
  apply Subtype.ext
  change (π : Measure C(Icc (0 : ℝ≥0) R, ℝ)) =
    ((vLaw (R := R) hU : ProbabilityMeasure _) : Measure C(Icc (0 : ℝ≥0) R, ℝ))
  refine eq_of_fdd_eq hd fun J => ?_
  -- the normalized coordinates have the same law
  have hmom : ∀ k : J → ℕ, ∫ f, monoB d J k f ∂(π : Measure C(Icc (0 : ℝ≥0) R, ℝ)) =
      ∫ f, monoB d J k f ∂((vLaw (R := R) hU : ProbabilityMeasure _) : Measure C(Icc (0 : ℝ≥0) R, ℝ)) := by
    intro k
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) (monoB d J k)
    have h2 := tendsto_integral_prod_from hκ (by linarith) hws
      hUs hU J (fun j => Real.log ((d j : ℝ≥0) : ℝ)) k
    have h3 := h2.comp hφ
    simp only [integral_monoB_qLaw hdpos] at h1
    rw [integral_monoB_vLaw hdpos]
    exact tendsto_nhds_unique h1 h3
  have hlaw : (π : Measure C(Icc (0 : ℝ≥0) R, ℝ)).map (normCoord d J) =
      ((vLaw (R := R) hU : ProbabilityMeasure _) : Measure C(Icc (0 : ℝ≥0) R, ℝ)).map (normCoord d J) :=
    map_eq_of_moments (continuous_normCoord d J).measurable (continuous_normCoord d J).measurable
      fun k => hmom k
  -- on the support, the coordinates are recovered from the normalized ones
  set Lmap : cubeI J → (J → ℝ) := fun x j => ((d j : ℝ≥0) : ℝ) * (x : J → ℝ) j with hLmap
  have hLm : Measurable Lmap := by
    have : Continuous Lmap := continuous_pi fun j => continuous_const.mul
      ((continuous_apply j).comp continuous_subtype_val)
    exact this.measurable
  have hrec : ∀ f ∈ suppV R, (fun j : J => f (d j)) = Lmap (normCoord d J f) := by
    intro f hf
    funext j
    simp only [hLmap, normCoord]
    have h := hf (d j)
    have hpos := hdpos j
    have hq : f (d j) / ((d j : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h.1 hpos.le, (div_le_one hpos).2 h.2⟩
    simp only [clamp01, min_eq_right hq.2, max_eq_right hq.1]
    rw [mul_div_cancel₀ _ hpos.ne']
  have hae : ∀ (ν : Measure C(Icc (0 : ℝ≥0) R, ℝ)), ν (suppV R)ᶜ = 0 →
      ν.map (fun f (j : J) => f (d j)) = (ν.map (normCoord d J)).map Lmap := by
    intro ν hν
    rw [Measure.map_map hLm (continuous_normCoord d J).measurable]
    refine Measure.map_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν] with f hf
    exact hrec f (by simpa using hf)
  have hπc : (π : Measure C(Icc (0 : ℝ≥0) R, ℝ)) (suppV R)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff isClosed_suppV.measurableSet]; exact hsupp
  have hμc : ((vLaw (R := R) hU : ProbabilityMeasure _) : Measure C(Icc (0 : ℝ≥0) R, ℝ)) (suppV R)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff isClosed_suppV.measurableSet]; exact vLaw_suppV hU
  rw [hae _ hπc, hae _ hμc, hlaw]

/-- **Weak convergence of the entrance-path laws** as the start tends to `-∞`. -/
theorem tendsto_qLaw (hR : 0 < R) {κ a b : ℝ} {ws : ℕ → ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b)
    (hws : Tendsto ws atTop atBot)
    {Ωs : ℕ → Type*} [∀ m, MeasurableSpace (Ωs m)] {Ps : ∀ m, Measure (Ωs m)} [∀ m, IsProbabilityMeasure (Ps m)]
    {Us : ∀ m, ℝ → Ωs m → ℝ} (hUs : ∀ m, IsJacobiFrom κ a b (Ps m) (Us m) (ws m))
    (h0 : ∀ m, ∀ u ≤ ws m, ∀ ω, Us m u ω = 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {U' : ℝ → Ω' → ℝ}
    (hU : IsJacobiMP κ a b P' U') :
    Tendsto (fun m => qLaw (R := R) (quartProc_of_from hκ ha.le hb.le (hUs m) (h0 m))) atTop (𝓝 (vLaw (R := R) hU)) := by
  have htight := isTightMeasureSet_qLaw (R := R) hR fun m =>
    quartProc_of_from hκ ha.le hb.le (hUs m) (h0 m)
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  have htφ : IsTightMeasureSet (range fun n =>
      ((qLaw (R := R) (quartProc_of_from hκ ha.le hb.le (hUs (φ n)) (h0 (φ n))) : ProbabilityMeasure _) : Measure C(Icc (0 : ℝ≥0) R, ℝ))) :=
    htight.subset (by rintro _ ⟨n, rfl⟩; exact ⟨φ n, rfl⟩)
  obtain ⟨π, ψ, hψ, hlim⟩ := Prokhorov.exists_subseq_tendsto_of_isTightMeasureSet
    (fun n => qLaw (R := R) (quartProc_of_from hκ ha.le hb.le (hUs (φ n)) (h0 (φ n)))) htφ
  refine ⟨ψ, ?_⟩
  rw [← eq_vLaw_of_tendsto_qLaw hR hκ ha hb hws hUs h0 hU (hφ.comp hψ.tendsto_atTop) hlim]
  exact hlim

end Main

end IGBlueprint.Lib.N8_2NearConv
