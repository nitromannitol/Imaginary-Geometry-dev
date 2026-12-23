import IGBlueprint.Lib.N79_1ForTx2
import IGBlueprint.Lib.N79_1ForPlr

/-!
# Node 79.1, second line: the arguments of the chart of the stub

Arguments are compared as angles; on a connected set two continuous functions with the same angle differ by whole turns.
`mean_eq` is the identity of the constants: with `r / 2π = A + σ` and `a = 2 σ + A` the field of the disc plus the argument of the insertion is
`-A arg` of the plane, up to whole periods `2π σ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1For

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay

/-- The angle of a point. -/
def ang (z : ℂ) : Real.Angle := (Complex.arg z : Real.Angle)

theorem ang_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : ang (x * y) = ang x + ang y := Complex.arg_mul_coe_angle hx hy

theorem ang_div {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : ang (x / y) = ang x - ang y := by
  have h := ang_mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  rw [h, add_sub_cancel_right]

theorem ang_exp (w : ℂ) : ang (Complex.exp w) = (w.im : Real.Angle) := by
  unfold ang
  rw [Complex.arg_exp, Real.Angle.coe_toIocMod]

theorem ang_pos {x : ℝ} (hx : 0 < x) : ang (x : ℂ) = 0 := by
  unfold ang
  rw [Complex.arg_ofReal_of_nonneg hx.le]; rfl

theorem ang_cis (x : ℝ) : ang (cis x) = (x : Real.Angle) := by
  have h := ang_exp ((x : ℂ) * Complex.I)
  simpa [cis] using h

theorem ang_neg {x : ℂ} (hx : x ≠ 0) : ang (-x) = ang x + (π : Real.Angle) := by
  have h := ang_mul (neg_ne_zero.2 (one_ne_zero (α := ℂ))) hx
  rw [neg_one_mul] at h
  rw [h, add_comm]
  congr 1
  unfold ang; rw [Complex.arg_neg_one]

/-- `argAt` is an argument. -/
theorem ang_argAt (β : ℝ) {v : ℂ} (hv : v ≠ 0) : (argAt β v : Real.Angle) = ang v := by
  have h := congrArg ang (exp_argAt β v)
  rw [ang_mul (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)) (Complex.exp_ne_zero _), ang_pos (norm_pos_iff.2 hv), zero_add, ang_exp] at h
  simpa using h

theorem exp_of_ang {x : ℝ} (h : (x : Real.Angle) = 0) : Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (h.trans Real.Angle.coe_zero.symm)
  rw [sub_zero] at hn
  refine Complex.exp_eq_one_iff.2 ⟨n, ?_⟩
  rw [hn]; push_cast; ring

/-- A continuous function with the angle zero is a constant number of whole turns. -/
theorem whole_const {S : Set ℂ} (hS : IsPreconnected S) {h : ℂ → ℝ} (hc : ContinuousOn h S) (ha : ∀ x ∈ S, (h x : Real.Angle) = 0) {x₀ : ℂ}
    (h0 : x₀ ∈ S) : ∃ n : ℤ, ∀ x ∈ S, h x = 2 * π * n := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ((ha _ h0).trans Real.Angle.coe_zero.symm)
  rw [sub_zero] at hn
  refine ⟨n, fun x hx => ?_⟩
  have := eq_zero_of_exp hS (h := fun x => h x - h x₀) (hc.sub continuousOn_const)
    (fun u hu => exp_of_ang (by rw [Real.Angle.coe_sub, ha u hu, ha _ h0, sub_zero])) h0 (sub_self _) x hx
  linarith

theorem r_turn (p : Seed) : p.r = 2 * π * (p.A + p.σ) := by
  have : p.A = p.r / (2 * π) - p.σ := rfl
  rw [this]; field_simp; ring

/-- **The constants.** `q, l` are the arguments `Im Q`, `Im L` of the chart term, `g` the argument of the point of the plane, `α` that of the point of the disc,
`c` the turn of the chart, `m` minus the argument of the derivative of the chart, `x` the argument of the quotient of the two points. -/
theorem mean_eq (p : Seed) {q l g α c m x N j d : ℝ} (h1 : g = q - (α + c) + 2 * π * N) (h2 : l = π + 2 * g + c + m + 2 * π * j) :
    (d - (p.a * q - p.σ * l - π * p.σ) + (c / (2 * π) - N) * p.r) - (p.σ * m - p.a * x) + p.a * (α - x) =
      -p.A * g + (N + j + 1) * (2 * π * p.σ) + d := by
  have ha : p.a = 2 * p.σ + p.A := rfl
  have e1 : c / (2 * π) * p.r = c * (p.A + p.σ) := by rw [r_turn]; field_simp
  rw [sub_mul, e1, r_turn, ha, h2]
  have : q = g + (α + c) - 2 * π * N := by linarith
  rw [this]; ring

/-- The strength of the word is the coefficient of the insertion. -/
theorem fore_strength {p : PairParameters} (hp : p.good) (v x : ℝ) : (fore p v x).strength p.q = (ps p).a := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  unfold CircleWord.strength fore
  rw [N79_1F.forceWord_total]
  change chi p.q + (2 + (p.right + 2 + p.left)) / (2 * Real.sqrt p.q) =
    2 * chi p.q + ((p.left + p.right + 2 + 2) * (π / Real.sqrt p.q) / (2 * π) - chi p.q)
  field_simp
  ring

theorem flow_r {q : ℝ} (hq : 0 < q) : (Seed.flow q 0 0).r = 2 * π * chi q := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have h2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  change (2 - q + 2 * π * 0 / lam q + 2) * (π / Real.sqrt q) = 2 * π * (2 / Real.sqrt q - Real.sqrt q / 2)
  field_simp
  rw [h2]; ring

end IGBlueprint.Lib.N79_1For
