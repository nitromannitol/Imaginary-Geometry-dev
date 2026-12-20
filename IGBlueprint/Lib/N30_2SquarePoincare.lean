import IGBlueprint.Lib.N30_2IntervalPoincare
import IGBlueprint.Lib.N30_2ParameterIntegral

/-! A square with zero average has its L² norm bounded by its squared
mesh size times its gradient energy. The proof uses row averages and
one-dimensional Poincaré in each coordinate, with an explicit constant. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper.K3

namespace IGBlueprint.Lib.N30_2SquarePoincare

open N30_2IntervalPoincare N30_2ParameterIntegral

/-- Mean-zero Poincaré on a square, in iterated Lebesgue integrals.
Both coordinate derivatives are ordinary continuous derivatives. -/
theorem square_poincare {f dx dy : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hdx : Continuous (Function.uncurry dx))
    (hdy : Continuous (Function.uncurry dy))
    (hx : ∀ y x, HasDerivAt (f y) (dx y x) x)
    (hy : ∀ y x, HasDerivAt (fun r => f r x) (dy y x) y)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hmesh : b-a = d-c)
    (hzero : ∫ y in c..d, ∫ x in a..b, f y x = 0) :
    ∫ y in c..d, ∫ x in a..b, (f y x)^2 ≤
       2*(b-a)^2*((∫ y in c..d, ∫ x in a..b, (dx y x)^2) +
         (∫ y in c..d, ∫ x in a..b, (dy y x)^2)) := by
  let L := b-a
  have hL : 0 < L := sub_pos.2 hab
  let m (y : ℝ) := (∫ x in a..b, f y x)/L
  let m' (y : ℝ) := (∫ x in a..b, dy y x)/L
  let X (y : ℝ) := ∫ x in a..b, (dx y x)^2
  let Y (y : ℝ) := ∫ x in a..b, (dy y x)^2
  have hmc : Continuous m := (continuous_row hf hab.le).div_const _
  have hmc' : Continuous m' := (continuous_row hdy hab.le).div_const _
  have hmd : ∀ y, HasDerivAt m (m' y) y := fun y =>
    (hasDerivAt_row hf hdy hy hab.le y).div_const L
  have hXc : Continuous X := continuous_row (f := fun y x => (dx y x)^2) (by
    have he : Function.uncurry (fun y x => dx y x ^ 2) = (Function.uncurry dx)^2 := by
      funext p
      rfl
    rw [he]
    exact hdx.pow 2) hab.le
  have hYc : Continuous Y := continuous_row (f := fun y x => (dy y x)^2) (by
    have he : Function.uncurry (fun y x => dy y x ^ 2) = (Function.uncurry dy)^2 := by
      funext p
      rfl
    rw [he]
    exact hdy.pow 2) hab.le
  have hfc (y : ℝ) : Continuous (f y) := hf.comp (continuous_const.prodMk continuous_id)
  have hxc (y : ℝ) : Continuous (dx y) := hdx.comp (continuous_const.prodMk continuous_id)
  have hyc (y : ℝ) : Continuous (dy y) := hdy.comp (continuous_const.prodMk continuous_id)
  have hm0 : ∫ y in c..d, m y = 0 := by
    unfold m
    rw [intervalIntegral.integral_div,hzero,zero_div]
  have hmdsq (y : ℝ) : (m' y)^2 ≤ Y y/L := by
    have hcs := interval_cauchy_schwarz_sq (hyc y) hab.le
    change (∫ x in a..b, dy y x)^2 ≤ L*Y y at hcs
    unfold m'
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hL)).2
    calc (∫ x in a..b, dy y x)^2 ≤ L*Y y := hcs
      _ = Y y/L*L^2 := by field_simp [hL.ne']
  have hmdint : ∫ y in c..d, (m' y)^2 ≤ (∫ y in c..d, Y y)/L := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_mono_on hcd.le ((hmc'.pow 2).intervalIntegrable _ _)
      ((hYc.div_const _).intervalIntegrable _ _) (fun y _ => hmdsq y)
  have hmEnergy : ∫ y in c..d, (m y)^2 ≤ L*(∫ y in c..d, Y y) := by
    have h := integral_sq_sub_mean_le hcd hmc hmc' (fun y _ => hmd y)
    rw [hm0,zero_div] at h
    simp only [sub_zero] at h
    rw [← hmesh] at h
    change (∫ y in c..d, (m y)^2) ≤ L^2*(∫ y in c..d, (m' y)^2) at h
    calc (∫ y in c..d, (m y)^2) ≤ L^2*(∫ y in c..d, (m' y)^2) := h
      _ ≤ L^2*((∫ y in c..d, Y y)/L) := mul_le_mul_of_nonneg_left hmdint (sq_nonneg _)
      _ = _ := by field_simp [hL.ne']
  have hrow (y : ℝ) : ∫ x in a..b, (f y x)^2 ≤ 2*L^2*X y + 2*L*(m y)^2 := by
    have hp : ∫ x in a..b, (f y x-m y)^2 ≤ L^2*X y :=
      integral_sq_sub_mean_le hab (hfc y) (hxc y) (fun x _ => hx y x)
    have hi : IntervalIntegrable (fun x => (f y x-m y)^2) volume a b :=
      (((hfc y).sub continuous_const).pow 2).intervalIntegrable _ _
    calc
      ∫ x in a..b, (f y x)^2 ≤ ∫ x in a..b, 2*(f y x-m y)^2+2*(m y)^2 :=
        intervalIntegral.integral_mono_on hab.le (((hfc y).pow 2).intervalIntegrable _ _)
          ((hi.const_mul _).add intervalIntegrable_const) (fun x _ => by nlinarith [sq_nonneg (f y x-2*m y)])
      _ = 2*(∫ x in a..b, (f y x-m y)^2)+2*L*(m y)^2 := by
        rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
        dsimp [L]; ring
      _ ≤ _ := by linarith
  let Z (y : ℝ) := ∫ x in a..b, (f y x)^2
  have hZc : Continuous Z := continuous_row (f := fun y x => (f y x)^2) (by
    have he : Function.uncurry (fun y x => f y x ^ 2) = (Function.uncurry f)^2 := by
      funext p
      rfl
    rw [he]
    exact hf.pow 2) hab.le
  change ∫ y in c..d, Z y ≤ 2*L^2*((∫ y in c..d, X y)+(∫ y in c..d, Y y))
  calc
    ∫ y in c..d, Z y ≤ ∫ y in c..d, 2*L^2*X y+2*L*(m y)^2 :=
      intervalIntegral.integral_mono_on hcd.le (hZc.intervalIntegrable _ _)
        (((hXc.const_mul _).add ((hmc.pow 2).const_mul _)).intervalIntegrable _ _)
        (fun y _ => hrow y)
    _ = 2*L^2*(∫ y in c..d, X y) + 2*L*(∫ y in c..d, (m y)^2) := by
      have h1 : IntervalIntegrable (fun y => 2*L^2*X y) volume c d := (hXc.const_mul _).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun y => 2*L*(m y)^2) volume c d := ((hmc.pow 2).const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    _ ≤ _ := by nlinarith [mul_nonneg hL.le (sub_nonneg.2 hmEnergy)]

end IGBlueprint.Lib.N30_2SquarePoincare
