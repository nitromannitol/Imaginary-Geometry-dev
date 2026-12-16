import IGBlueprint.Lib.SemimartZero
import Mathlib.Analysis.Calculus.Deriv.Abs

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Yamada–Watanabe profiles

`ψ(x) = |x| k(log |x|)` with `k` smooth, `k = 0` on `(-∞, -c]` and `0 ≤ k ≤ 1`. Then `ψ` is
smooth (it vanishes near `0`), `ψ' = ±(k + k')(log|x|)` and `x ψ''(x) = (k' + k'')(log |x|)`.
With `k(s) = S((s + c)/m)` (`S` the smooth transition) the slope `k'` is `O(1/m)`, so
`|ψ'| ≤ 1 + O(1/m)` and `|x ψ''(x)| = O(1/m)`, while `ψ(x) ≥ |x| - e^{-c+m}`. -/

section Generic

variable {k : ℝ → ℝ}

/-- The profile. -/
def ywP (k : ℝ → ℝ) (x : ℝ) : ℝ := |x| * k (Real.log |x|)

/-- The positive branch. -/
def ywF (k : ℝ → ℝ) (y : ℝ) : ℝ := y * k (Real.log y)

/-- The derivative of the positive branch. -/
def ywF1 (k : ℝ → ℝ) (y : ℝ) : ℝ := k (Real.log y) + deriv k (Real.log y)

theorem hasDerivAt_ywF (hk : Differentiable ℝ k) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (ywF k) (ywF1 k y) y := by
  have := (hasDerivAt_id y).mul ((hk (Real.log y)).hasDerivAt.comp y
    (Real.hasDerivAt_log hy.ne'))
  refine (show HasDerivAt (ywF k) _ y from this).congr_deriv ?_
  simp only [ywF1, Function.comp, id, one_mul]
  field_simp

theorem hasDerivAt_ywF1 (hk : Differentiable ℝ k) (hk1 : Differentiable ℝ (deriv k))
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (ywF1 k) ((deriv k (Real.log y) + deriv (deriv k) (Real.log y)) / y) y := by
  have hl := Real.hasDerivAt_log hy.ne'
  have := ((hk (Real.log y)).hasDerivAt.comp y hl).add
    ((hk1 (Real.log y)).hasDerivAt.comp y hl)
  refine (show HasDerivAt (ywF1 k) _ y from this).congr_deriv ?_
  field_simp

theorem ywP_eq_ywF {x : ℝ} : ywP k x = ywF k |x| := rfl

theorem ywP_neg (x : ℝ) : ywP k (-x) = ywP k x := by simp [ywP]

theorem ywP_zero : ywP k 0 = 0 := by simp [ywP]

theorem ywP_nhds_pos {x : ℝ} (hx : 0 < x) : ywP k =ᶠ[𝓝 x] ywF k := by
  filter_upwards [lt_mem_nhds hx] with z hz
  simp [ywP, ywF, abs_of_pos hz]

/-- Vanishing near zero. -/
theorem ywP_nhds_zero {c : ℝ} (hk0 : ∀ s ≤ -c, k s = 0) : ywP k =ᶠ[𝓝 0] fun _ => 0 := by
  have hmem : Metric.ball (0 : ℝ) (Real.exp (-c)) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (Real.exp_pos _)
  filter_upwards [hmem] with z hz
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
  by_cases hz0 : z = 0
  · simp [hz0, ywP]
  · have : Real.log |z| ≤ -c := by
      rw [← Real.log_exp (-c)]
      exact Real.log_le_log (abs_pos.2 hz0) hz.le
    simp only [ywP, hk0 _ this, mul_zero]

theorem deriv_ywP_pos (hk : Differentiable ℝ k) {x : ℝ} (hx : 0 < x) :
    deriv (ywP k) x = ywF1 k x := by
  rw [(ywP_nhds_pos hx).deriv_eq]; exact (hasDerivAt_ywF hk hx).deriv

theorem deriv_ywP_nhds_pos (hk : Differentiable ℝ k) {x : ℝ} (hx : 0 < x) :
    deriv (ywP k) =ᶠ[𝓝 x] ywF1 k := by
  filter_upwards [lt_mem_nhds hx] with z hz
  exact deriv_ywP_pos hk hz

theorem deriv2_ywP_pos (hk : Differentiable ℝ k) (hk1 : Differentiable ℝ (deriv k))
    {x : ℝ} (hx : 0 < x) :
    deriv (deriv (ywP k)) x = (deriv k (Real.log x) + deriv (deriv k) (Real.log x)) / x := by
  rw [(deriv_ywP_nhds_pos hk hx).deriv_eq]; exact (hasDerivAt_ywF1 hk hk1 hx).deriv

theorem deriv_ywP_zero {c : ℝ} (hk0 : ∀ s ≤ -c, k s = 0) : deriv (ywP k) 0 = 0 := by
  rw [(ywP_nhds_zero hk0).deriv_eq]; simp

theorem deriv2_ywP_zero {c : ℝ} (hk0 : ∀ s ≤ -c, k s = 0) : deriv (deriv (ywP k)) 0 = 0 := by
  have : deriv (ywP k) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [(ywP_nhds_zero hk0).deriv] with z hz
    rw [hz]; simp
  rw [this.deriv_eq]; simp

theorem ywP_comp_neg : (fun x => ywP k (-x)) = ywP k := funext ywP_neg

/-- The derivative is odd. -/
theorem deriv_ywP_neg (x : ℝ) : deriv (ywP k) (-x) = -deriv (ywP k) x := by
  have := deriv_comp_neg (ywP k) x
  rw [ywP_comp_neg] at this
  rw [this, neg_neg]

theorem deriv2_ywP_neg (x : ℝ) : deriv (deriv (ywP k)) (-x) = deriv (deriv (ywP k)) x := by
  have hodd : (fun z => deriv (ywP k) (-z)) = fun z => -deriv (ywP k) z :=
    funext deriv_ywP_neg
  have h1 := deriv_comp_neg (deriv (ywP k)) x
  rw [hodd, deriv.fun_neg] at h1
  linarith

theorem contDiff_ywP {c : ℝ} (hk : ContDiff ℝ 3 k) (hk0 : ∀ s ≤ -c, k s = 0) :
    ContDiff ℝ 3 (ywP k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    exact contDiffAt_const.congr_of_eventuallyEq (ywP_nhds_zero hk0)
  · have hax : 0 < |x| := abs_pos.2 hx
    have hF : ContDiffAt ℝ 3 (ywF k) |x| :=
      contDiffAt_id.mul (hk.contDiffAt.comp _ (Real.contDiffAt_log.2 hax.ne'))
    exact hF.comp x (contDiffAt_abs hx)

theorem abs_deriv_ywP_le {c B0 B1 : ℝ} (hk : Differentiable ℝ k) (hk0 : ∀ s ≤ -c, k s = 0)
    (hB0 : ∀ s, |k s| ≤ B0) (hB1 : ∀ s, |deriv k s| ≤ B1) (x : ℝ) :
    |deriv (ywP k) x| ≤ B0 + B1 := by
  have hpos : ∀ y, 0 < y → |deriv (ywP k) y| ≤ B0 + B1 := fun y hy => by
    rw [deriv_ywP_pos hk hy]
    exact (abs_add_le _ _).trans (add_le_add (hB0 _) (hB1 _))
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have := hpos (-x) (neg_pos.2 hx)
    rwa [deriv_ywP_neg, abs_neg] at this
  · subst hx
    rw [deriv_ywP_zero hk0, abs_zero]
    exact (abs_nonneg _).trans ((hB0 0).trans (le_add_of_nonneg_right
      ((abs_nonneg _).trans (hB1 0))))
  · exact hpos x hx

theorem abs_mul_deriv2_ywP_le {c B1 B2 : ℝ} (hk : Differentiable ℝ k)
    (hk1 : Differentiable ℝ (deriv k)) (hk0 : ∀ s ≤ -c, k s = 0)
    (hB1 : ∀ s, |deriv k s| ≤ B1) (hB2 : ∀ s, |deriv (deriv k) s| ≤ B2) (x : ℝ) :
    |deriv (deriv (ywP k)) x| * |x| ≤ B1 + B2 := by
  have hpos : ∀ y, 0 < y → |deriv (deriv (ywP k)) y| * |y| ≤ B1 + B2 := fun y hy => by
    rw [deriv2_ywP_pos hk hk1 hy, abs_div, abs_of_pos hy, div_mul_cancel₀ _ hy.ne']
    exact (abs_add_le _ _).trans (add_le_add (hB1 _) (hB2 _))
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have := hpos (-x) (neg_pos.2 hx)
    rwa [deriv2_ywP_neg, abs_neg] at this
  · subst hx
    rw [abs_zero, mul_zero]
    exact add_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0))
  · exact hpos x hx

theorem le_ywP {c : ℝ} (hk1 : ∀ s, -c ≤ s → k s = 1) (hk01 : ∀ s, 0 ≤ k s) (x : ℝ) :
    |x| - Real.exp (-c) ≤ ywP k x := by
  by_cases hx : Real.exp (-c) ≤ |x|
  · have hpos : 0 < |x| := (Real.exp_pos _).trans_le hx
    have : -c ≤ Real.log |x| := by
      rw [← Real.log_exp (-c)]; exact Real.log_le_log (Real.exp_pos _) hx
    rw [ywP, hk1 _ this, mul_one]
    linarith [Real.exp_pos (-c)]
  · push Not at hx
    have : 0 ≤ ywP k x := mul_nonneg (abs_nonneg _) (hk01 _)
    linarith

end Generic

/-! ### The concrete profiles -/

open Real in
/-- `k_m(s) = S((s + c_m)/m')` with `m' = m + 1` and `c_m = m'² + m'`. -/
def ywK (m : ℕ) (s : ℝ) : ℝ :=
  smoothTransition ((s + (((m : ℝ) + 1) ^ 2 + ((m : ℝ) + 1))) / ((m : ℝ) + 1))

/-- The `m`-th Yamada–Watanabe profile. -/
def ywψ (m : ℕ) : ℝ → ℝ := ywP (ywK m)

theorem exists_bound_deriv_smoothTransition :
    ∃ B, ∀ x, |deriv Real.smoothTransition x| ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by decide)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hx] with z hz
      exact Real.smoothTransition.zero_of_nonpos hz.le
    rw [this.deriv_eq]; simp
  rcases le_or_gt x 1 with hx1 | hx1
  · have := hB x ⟨hx, hx1⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hx1] with z hz
      exact Real.smoothTransition.one_of_one_le hz.le
    rw [this.deriv_eq]; simp

theorem exists_bound_deriv2_smoothTransition :
    ∃ B, ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ B := by
  have h2 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  have hc : Continuous (deriv (deriv Real.smoothTransition)) :=
    (h2.deriv' (n := 1)).continuous_deriv (by decide)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have : deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hx] with z hz
      have : Real.smoothTransition =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hz] with w hw
        exact Real.smoothTransition.zero_of_nonpos hw.le
      rw [this.deriv_eq]; simp
    rw [this.deriv_eq]; simp
  rcases le_or_gt x 1 with hx1 | hx1
  · have := hB x ⟨hx, hx1⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have : deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hx1] with z hz
      have : Real.smoothTransition =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hz] with w hw
        exact Real.smoothTransition.one_of_one_le hw.le
      rw [this.deriv_eq]; simp
    rw [this.deriv_eq]; simp

section Concrete

variable (m : ℕ)

theorem ywK_pos' : (0 : ℝ) < (m : ℝ) + 1 := by positivity

theorem deriv_ywK : deriv (ywK m) = fun s =>
    ((m : ℝ) + 1)⁻¹ * deriv Real.smoothTransition
      ((s + (((m : ℝ) + 1) ^ 2 + ((m : ℝ) + 1))) / ((m : ℝ) + 1)) := by
  funext s
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by decide)
  have h1 : HasDerivAt (fun s : ℝ => (s + (((m : ℝ) + 1) ^ 2 + ((m : ℝ) + 1))) / ((m : ℝ) + 1))
      ((m : ℝ) + 1)⁻¹ s := by
    have := ((hasDerivAt_id s).add_const (((m : ℝ) + 1) ^ 2 + ((m : ℝ) + 1))).div_const
      ((m : ℝ) + 1)
    simpa [one_div] using this
  have := (hd _).hasDerivAt.comp s h1
  exact this.deriv.trans (by ring)

theorem deriv2_ywK : deriv (deriv (ywK m)) = fun s =>
    ((m : ℝ) + 1)⁻¹ * (((m : ℝ) + 1)⁻¹ * deriv (deriv Real.smoothTransition)
      ((s + (((m : ℝ) + 1) ^ 2 + ((m : ℝ) + 1))) / ((m : ℝ) + 1))) := by
  rw [deriv_ywK]
  funext s
  have hd : Differentiable ℝ (deriv Real.smoothTransition) :=
    ((Real.smoothTransition.contDiff (n := 2)).deriv' (n := 1)).differentiable (by decide)
  have h1 : HasDerivAt (fun s : ℝ => (s + (((m : ℝ) + 1) ^ 2 + ((m : ℝ) + 1))) / ((m : ℝ) + 1))
      ((m : ℝ) + 1)⁻¹ s := by
    have := ((hasDerivAt_id s).add_const (((m : ℝ) + 1) ^ 2 + ((m : ℝ) + 1))).div_const
      ((m : ℝ) + 1)
    simpa [one_div] using this
  have := ((hd _).hasDerivAt.comp s h1).const_mul ((m : ℝ) + 1)⁻¹
  exact this.deriv.trans (by ring)

theorem contDiff_ywK : ContDiff ℝ 3 (ywK m) := by
  unfold ywK
  have h3 : ContDiff ℝ 3 Real.smoothTransition := Real.smoothTransition.contDiff (n := 3)
  exact h3.comp ((contDiff_id.add contDiff_const).div_const _)

theorem differentiable_ywK : Differentiable ℝ (ywK m) :=
  (contDiff_ywK m).differentiable (by decide)

theorem differentiable_deriv_ywK : Differentiable ℝ (deriv (ywK m)) :=
  ((contDiff_ywK m).of_le (by decide)).differentiable_deriv_two

theorem ywK_zero_of_le {s : ℝ} (hs : s ≤ -(((m : ℝ) + 1) ^ 2 + ((m : ℝ) + 1))) :
    ywK m s = 0 := by
  unfold ywK
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
    (ywK_pos' m).le)
  linarith

theorem ywK_one_of_le {s : ℝ} (hs : -(((m : ℝ) + 1) ^ 2) ≤ s) : ywK m s = 1 := by
  unfold ywK
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (ywK_pos' m)]
  linarith

theorem ywK_nonneg (s : ℝ) : 0 ≤ ywK m s := Real.smoothTransition.nonneg _

theorem abs_ywK_le (s : ℝ) : |ywK m s| ≤ 1 := by
  rw [abs_of_nonneg (ywK_nonneg m s)]; exact Real.smoothTransition.le_one _

theorem contDiff_ywψ : ContDiff ℝ 3 (ywψ m) :=
  contDiff_ywP (contDiff_ywK m) fun _ hs => ywK_zero_of_le m hs

theorem differentiable_ywψ : Differentiable ℝ (ywψ m) :=
  (contDiff_ywψ m).differentiable (by decide)

theorem differentiable_deriv_ywψ : Differentiable ℝ (deriv (ywψ m)) :=
  ((contDiff_ywψ m).of_le (by decide)).differentiable_deriv_two

theorem ywψ_zero : ywψ m 0 = 0 := ywP_zero

theorem le_ywψ (x : ℝ) : |x| - Real.exp (-(((m : ℝ) + 1) ^ 2)) ≤ ywψ m x :=
  le_ywP (fun _ hs => ywK_one_of_le m hs) (ywK_nonneg m) x

/-- Slope bound: `|ψ'| ≤ 1 + B/(m+1)`. -/
theorem abs_deriv_ywψ_le {B : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (x : ℝ) :
    |deriv (ywψ m) x| ≤ 1 + B / ((m : ℝ) + 1) := by
  refine abs_deriv_ywP_le (differentiable_ywK m) (fun _ hs => ywK_zero_of_le m hs)
    (abs_ywK_le m) (fun s => ?_) x
  rw [deriv_ywK, abs_mul, abs_of_pos (inv_pos.2 (ywK_pos' m))]
  refine (mul_le_mul_of_nonneg_left (hB _) (inv_pos.2 (ywK_pos' m)).le).trans (le_of_eq ?_)
  ring

/-- Curvature bound: `|x ψ''(x)| ≤ (B₁ + B₂)/(m+1)`. -/
theorem abs_mul_deriv2_ywψ_le {B1 B2 : ℝ} (hB1 : ∀ x, |deriv Real.smoothTransition x| ≤ B1)
    (hB2 : ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ B2) (x : ℝ) :
    |deriv (deriv (ywψ m)) x| * |x| ≤ (B1 + B2) / ((m : ℝ) + 1) := by
  have hm := ywK_pos' m
  have hm1 : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [m.cast_nonneg (α := ℝ)])
  have hB2' : 0 ≤ B2 := (abs_nonneg _).trans (hB2 0)
  refine (abs_mul_deriv2_ywP_le (differentiable_ywK m) (differentiable_deriv_ywK m)
    (fun _ hs => ywK_zero_of_le m hs) (B1 := ((m : ℝ) + 1)⁻¹ * B1)
    (B2 := ((m : ℝ) + 1)⁻¹ * B2) (fun s => ?_) (fun s => ?_) x).trans ?_
  · rw [deriv_ywK, abs_mul, abs_of_pos (inv_pos.2 hm)]
    exact mul_le_mul_of_nonneg_left (hB1 _) (inv_pos.2 hm).le
  · rw [deriv2_ywK, abs_mul, abs_of_pos (inv_pos.2 hm), abs_mul, abs_of_pos (inv_pos.2 hm)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hm).le
    calc ((m : ℝ) + 1)⁻¹ * |deriv (deriv Real.smoothTransition) _| ≤ 1 * B2 :=
          mul_le_mul hm1 (hB2 _) (abs_nonneg _) zero_le_one
      _ = B2 := one_mul _
  · exact le_of_eq (by ring)

end Concrete

end IGBlueprint.Lib.Semimart
