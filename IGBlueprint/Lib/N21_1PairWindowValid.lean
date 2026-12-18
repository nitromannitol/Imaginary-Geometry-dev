import IGBlueprint.Lib.N21_1PairWindowDuration

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- The common bounded regular-drift coefficient for either orientation of
the extended pair window. -/
def extendedDriftBound (q μ l r M : ℝ) : ℝ :=
  |q*μ|+(5+M)*(|1+r/2|+|r/2|+|1+l/2|+|l/2|)

theorem extendedDriftBound_nonneg {q μ l r M : ℝ} (hM : 0 ≤ M) :
    0 ≤ extendedDriftBound q μ l r M := by
  unfold extendedDriftBound
  positivity

/-- The deterministic validity criterion for an extended left window.
When the common Brownian oscillation and the duration are sufficiently
small, the second gap never reaches the truncation threshold. -/
theorem extended_left_window_valid {T : ℝ≥0} {q μ l r m M D : ℝ}
    (hr : -2 < r) (hm : 0 < m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {X Y B : ℝ≥0 → ℝ} (hXc : Continuous X) (hYc : Continuous Y)
    (hX0 : 0 ≤ X 0) (hY0 : m/2 ≤ Y 0)
    {R c : ℝ → ℝ} (hRc : Continuous R) (hcc : Continuous c)
    (hRb : ∀ x, |R x| ≤ 5) (hcb : ∀ y, |c y| ≤ M)
    (hB : ∀ t ≤ T, |Real.sqrt q*B t| ≤ D)
    (hI : IntervalIntegrable (fun u : ℝ => (X u.toNNReal)⁻¹) volume 0 T)
    (hpos : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < X u.toNNReal)
    (he : ∀ t ≤ T,
      let I := ∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal)
      let J := ∫ u in (0:ℝ)..t, c (Y u.toNNReal)
      X t = X 0+Real.sqrt q*B t+q*μ*t+(1+r/2)*I-l/2*J ∧
      Y t = Y 0-Real.sqrt q*B t-q*μ*t+(1+l/2)*J-r/2*I)
    (hsmall : let A := D+extendedDriftBound q μ l r M*T
      A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(T:ℝ))) < m/4) :
    ∀ t ≤ T, m/4 < Y t := by
  let p := r+2
  let K := extendedDriftBound q μ l r M
  let A := D+K*T
  let N (t : ℝ≥0) := Real.sqrt q*B t+q*μ*t+(1+r/2)*(∫ u in (0:ℝ)..t, R (X u.toNNReal))-
    l/2*(∫ u in (0:ℝ)..t, c (Y u.toNNReal))
  let E (t : ℝ≥0) := -Real.sqrt q*B t-q*μ*t+(1+l/2)*(∫ u in (0:ℝ)..t, c (Y u.toNNReal))-
    r/2*(∫ u in (0:ℝ)..t, R (X u.toNNReal))
  have hp : 0 < p := by dsimp [p]; linarith
  have hK := extendedDriftBound_nonneg (q := q) (μ := μ) (l := l) (r := r) hM
  have hA : 0 ≤ A := add_nonneg hD (mul_nonneg hK T.2)
  have hRi (t : ℝ≥0) : IntervalIntegrable (fun u : ℝ => R (X u.toNNReal)) volume 0 t :=
    (hRc.comp (hXc.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hci (t : ℝ≥0) : IntervalIntegrable (fun u : ℝ => c (Y u.toNNReal)) volume 0 t :=
    (hcc.comp (hYc.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hRint (t : ℝ≥0) : |∫ u in (0:ℝ)..t, R (X u.toNNReal)| ≤ 5*(t:ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
      (f := fun u => R (X u.toNNReal)) (C := 5) (fun u _ => by simpa only [Real.norm_eq_abs] using hRb (X u.toNNReal))
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg (show 0 ≤ (t:ℝ) from t.2)] using h
  have hcint (t : ℝ≥0) : |∫ u in (0:ℝ)..t, c (Y u.toNNReal)| ≤ M*(t:ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
      (f := fun u => c (Y u.toNNReal)) (C := M) (fun u _ => by simpa only [Real.norm_eq_abs] using hcb (Y u.toNNReal))
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg (show 0 ≤ (t:ℝ) from t.2)] using h
  have hN (t : ℝ≥0) (ht : t ≤ T) : |N t| ≤ A := by
    unfold N
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans
      ((add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_))
    rw [abs_mul (q*μ),abs_of_nonneg (show 0 ≤ (t:ℝ) from t.2),abs_mul (1+r/2),abs_mul (l/2)]
    have h1 := mul_le_mul_of_nonneg_left (hRint t) (abs_nonneg (1+r/2))
    have h2 := mul_le_mul_of_nonneg_left (hcint t) (abs_nonneg (l/2))
    have hk₁ : |q*μ|+|1+r/2| *5+|l/2| *M ≤ K := by
      unfold K extendedDriftBound
      have h₁ := mul_nonneg (abs_nonneg (1+r/2)) hM
      have h₂ := mul_nonneg (abs_nonneg (l/2)) (show 0 ≤ (5:ℝ) by norm_num)
      have h₃ := mul_nonneg (abs_nonneg (r/2)) (show 0 ≤ 5+M by linarith)
      have h₄ := mul_nonneg (abs_nonneg (1+l/2)) (show 0 ≤ 5+M by linarith)
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right hk₁ (show 0 ≤ (t:ℝ) from t.2)
    have h4 : K*(t:ℝ) ≤ K*(T:ℝ) := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hK
    calc
      _ ≤ D+(|q*μ|+|1+r/2| *5+|l/2| *M)*(t:ℝ) := by nlinarith [hB t ht]
      _ ≤ D+K*(t:ℝ) := add_le_add_right h3 _
      _ ≤ A := add_le_add_right h4 _
  have hE (t : ℝ≥0) (ht : t ≤ T) : |E t| ≤ A := by
    unfold E
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans
      ((add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans ?_))
    rw [neg_mul,abs_neg,abs_mul (q*μ),abs_of_nonneg (show 0 ≤ (t:ℝ) from t.2),abs_mul (1+l/2),abs_mul (r/2)]
    have h1 := mul_le_mul_of_nonneg_left (hcint t) (abs_nonneg (1+l/2))
    have h2 := mul_le_mul_of_nonneg_left (hRint t) (abs_nonneg (r/2))
    have hk₁ : |q*μ|+|1+l/2| *M+|r/2| *5 ≤ K := by
      unfold K extendedDriftBound
      have h₁ := mul_nonneg (abs_nonneg (r/2)) hM
      have h₂ := mul_nonneg (abs_nonneg (1+l/2)) (show 0 ≤ (5:ℝ) by norm_num)
      have h₃ := mul_nonneg (abs_nonneg (l/2)) (show 0 ≤ 5+M by linarith)
      have h₄ := mul_nonneg (abs_nonneg (1+r/2)) (show 0 ≤ 5+M by linarith)
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right hk₁ (show 0 ≤ (t:ℝ) from t.2)
    have h4 : K*(t:ℝ) ≤ K*(T:ℝ) := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hK
    calc
      _ ≤ D+(|q*μ|+|1+l/2| *M+|r/2| *5)*(t:ℝ) := by nlinarith [hB t ht]
      _ ≤ D+K*(t:ℝ) := add_le_add_right h3 _
      _ ≤ A := add_le_add_right h4 _
  have hInt (t : ℝ≥0) (ht : t ≤ T) : (∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal)) =
      2*(∫ u in (0:ℝ)..t, (X u.toNNReal)⁻¹)+∫ u in (0:ℝ)..t, R (X u.toNNReal) := by
    have hi := hI.mono_set (by
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2),uIcc_of_le (show 0 ≤ (T:ℝ) from T.2)]
      exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht))
    have hi' : IntervalIntegrable (fun u : ℝ => 2*(X u.toNNReal)⁻¹) volume 0 t := hi.const_mul _
    rw [show (fun u : ℝ => 2/X u.toNNReal+R (X u.toNNReal)) = fun u => 2*(X u.toNNReal)⁻¹+R (X u.toNNReal) by
      funext u; rw [div_eq_mul_inv],intervalIntegral.integral_add hi' (hRi t),intervalIntegral.integral_const_mul]
  have hIntP (t : ℝ≥0) : (∫ u in (0:ℝ)..t, p / X u.toNNReal) = p*∫ u in (0:ℝ)..t, (X u.toNNReal)⁻¹ := by
    simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul]
  have hX (t : ℝ≥0) (ht : t ≤ T) :
      X t = X 0+N t+∫ u in (0:ℝ)..t, p / X u.toNNReal := by
    have hh := (he t ht).1
    change X t = X 0+Real.sqrt q*B t+q*μ*t+(1+r/2)*(∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal))-l/2*(∫ u in (0:ℝ)..t, c (Y u.toNNReal)) at hh
    rw [hInt t ht] at hh
    rw [hIntP,hh]
    dsimp only [N]
    dsimp [p]
    ring
  have hY (t : ℝ≥0) (ht : t ≤ T) :
      Y t-Y 0 = E t+(-(r/p))*(∫ u in (0:ℝ)..t, p / X u.toNNReal) := by
    have hh := (he t ht).2
    change Y t = Y 0-Real.sqrt q*B t-q*μ*t+(1+l/2)*(∫ u in (0:ℝ)..t, c (Y u.toNNReal))-r/2*(∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal)) at hh
    rw [hInt t ht] at hh
    rw [hh,hIntP]
    dsimp only [E]
    have h : r/p*p = r := div_mul_cancel₀ _ hp.ne'
    linear_combination (∫ u in (0:ℝ)..t, (X u.toNNReal)⁻¹)*h
  have hi : IntervalIntegrable (fun u : ℝ => p / X u.toNNReal) volume 0 T :=
    (hI.const_mul p).congr fun _ _ => (div_eq_mul_inv _ _).symm
  refine larger_gap_stays_in_window hp.le hA hm hX0 hY0 hi hpos hN hE hX hY ?_
  simpa only [abs_neg,A,K,p] using hsmall

end IGBlueprint.Lib.N21_1Pair
