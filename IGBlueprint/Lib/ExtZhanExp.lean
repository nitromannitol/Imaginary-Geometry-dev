import IGBlueprint.Lib.ExtZhanLam

/-! # Derivative bounds of `exp (-Λ)` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {O : Set E} {x : E}

theorem norm_exp_neg_comp (hO : IsOpen O) (hx : x ∈ O) {n : ℕ} (hf : ContDiffOn ℝ n f O) {Q : ℝ}
    (hQ : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ Q ^ i) :
    ‖iteratedFDeriv ℝ n (fun y => Real.exp (-f y)) x‖ ≤ n.factorial * Real.exp (-f x) * Q ^ n := by
  have hg : ContDiffOn ℝ n (fun s : ℝ => Real.exp s) univ := Real.contDiff_exp.contDiffOn
  have h := norm_iteratedFDerivWithin_comp_le (g := fun s : ℝ => Real.exp s) (f := fun y => -f y)
    (n := n) (N := n) hg hf.neg le_rfl uniqueDiffOn_univ hO.uniqueDiffOn (mapsTo_univ _ _) hx
    (C := Real.exp (-f x)) (D := Q) (fun i _ => ?_) (fun i h1 h2 => ?_)
  · simpa only [iteratedFDerivWithin_of_isOpen _ hO hx, Function.comp_def] using h
  · rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
  · rw [iteratedFDerivWithin_of_isOpen _ hO hx]
    have : iteratedFDeriv ℝ i (fun y => -f y) x = -iteratedFDeriv ℝ i f x := by
      have := iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := i) (f := f) (x := x)
      simpa [Pi.neg_def] using this
    rw [this, norm_neg]
    exact hQ i h1 h2

def c3 (p : ℕ) : ℝ := ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * i.factorial

theorem c3_nonneg (p : ℕ) : 0 ≤ c3 p := Finset.sum_nonneg fun _ _ => by positivity

/-- For a function with small derivatives, those of `exp (-f)` keep one factor of smallness. -/
theorem norm_exp_neg_small (hO : IsOpen O) (hx : x ∈ O) {p : ℕ} (hf : ContDiffOn ℝ (p + 1 : ℕ) f O)
    {K e : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e)
    (hQ : ∀ i ≤ p + 1, ‖iteratedFDeriv ℝ i f x‖ ≤ e * K ^ i) :
    ‖iteratedFDeriv ℝ (p + 1) (fun y => Real.exp (-f y)) x‖ ≤
      c3 p * Real.exp (-f x) * (e * (1 + e) ^ p * K ^ (p + 1)) := by
  have h1 : ∀ i ≤ p, ‖iteratedFDeriv ℝ i (fun y => Real.exp (-f y)) x‖ ≤
      i.factorial * Real.exp (-f x) * ((1 + e) * K) ^ i := by
    intro i hi
    refine norm_exp_neg_comp hO hx (hf.of_le (by exact_mod_cast hi.trans p.le_succ)) fun j hj hji => ?_
    refine (hQ j (by omega)).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc e ≤ 1 + e := by linarith
      _ ≤ (1 + e) ^ j := le_self_pow₀ (by linarith) (by omega)
  have hd : ∀ y ∈ O, HasFDerivAt f (fderiv ℝ f y) y := fun y hy =>
    ((hf.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hfd : ∀ y ∈ O, fderiv ℝ (fun y => Real.exp (-f y)) y =
      Real.exp (-f y) • -fderiv ℝ f y := fun y hy => ((hd y hy).neg.exp).fderiv
  have hgO : ContDiffOn ℝ p (fun y => Real.exp (-f y)) O :=
    (hf.of_le (by exact_mod_cast p.le_succ)).neg.exp
  have hfO : ContDiffOn ℝ p (fun y => -fderiv ℝ f y) O :=
    (hf.fderiv_of_isOpen hO (by norm_cast)).neg
  have h2 := norm_iteratedFDerivWithin_smul_le hgO hfO hO.uniqueDiffOn hx (n := p) le_rfl
  rw [← norm_iteratedFDeriv_fderiv]
  have h3 : iteratedFDeriv ℝ p (fderiv ℝ fun y => Real.exp (-f y)) x =
      iteratedFDerivWithin ℝ p (fun y => Real.exp (-f y) • -fderiv ℝ f y) O x := by
    rw [← iteratedFDerivWithin_of_isOpen _ hO hx]
    exact iteratedFDerivWithin_congr hfd hx p
  rw [h3]
  refine h2.trans ?_
  rw [c3, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hip : i ≤ p := by have := Finset.mem_range.1 hi; omega
  rw [iteratedFDerivWithin_of_isOpen _ hO hx, iteratedFDerivWithin_of_isOpen _ hO hx]
  have h4 : ‖iteratedFDeriv ℝ (p - i) (fun y => -fderiv ℝ f y) x‖ ≤ e * K ^ (p - i + 1) := by
    have : iteratedFDeriv ℝ (p - i) (fun y => -fderiv ℝ f y) x = -iteratedFDeriv ℝ (p - i) (fderiv ℝ f) x := by
      have := iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := p - i) (f := fderiv ℝ f) (x := x)
      simpa [Pi.neg_def] using this
    rw [this, norm_neg, norm_iteratedFDeriv_fderiv]
    exact hQ _ (by omega)
  calc (p.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => Real.exp (-f y)) x‖ *
        ‖iteratedFDeriv ℝ (p - i) (fun y => -fderiv ℝ f y) x‖
      ≤ (p.choose i : ℝ) * (i.factorial * Real.exp (-f x) * ((1 + e) * K) ^ i) * (e * K ^ (p - i + 1)) := by
        gcongr; exact h1 i hip
    _ = (p.choose i : ℝ) * i.factorial * Real.exp (-f x) * (e * (1 + e) ^ i * (K ^ i * K ^ (p - i + 1))) := by
        rw [mul_pow]; ring
    _ ≤ (p.choose i : ℝ) * i.factorial * Real.exp (-f x) * (e * (1 + e) ^ p * (K ^ i * K ^ (p - i + 1))) := by
        gcongr; linarith
    _ = _ := by rw [← pow_add]; congr 3; omega

end Abstract

theorem sq_mul_pow_le {s : ℝ} (hs : 0 ≤ s) {k J : ℕ} (hkJ : k + 2 ≤ J) :
    s ^ 2 * (1 + s) ^ k ≤ 2 ^ k * (s ^ 2 + s ^ J) := by
  rcases le_total s 1 with h | h
  · have h1 : (1 + s) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have h2 : 0 ≤ s ^ J := by positivity
    have h3 : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg s), mul_nonneg h3.le h2]
  · have h1 : (1 + s) ^ k ≤ 2 ^ k * s ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) k
    have h2 : s ^ 2 * s ^ k ≤ s ^ J := by rw [← pow_add]; exact pow_le_pow_right₀ h (by omega)
    have h3 : (0 : ℝ) < 2 ^ k := by positivity
    calc s ^ 2 * (1 + s) ^ k ≤ s ^ 2 * (2 ^ k * s ^ k) := by gcongr
      _ = 2 ^ k * (s ^ 2 * s ^ k) := by ring
      _ ≤ 2 ^ k * (s ^ 2 + s ^ J) := by gcongr; nlinarith [sq_nonneg s]

variable {W : ℝ → ℝ} {ι : Type} [Fintype ι]

/-- A constant bounding `c2` up to order `N`. -/
def c2m (N : ℕ) : ℝ := ∑ i ∈ Finset.range (N + 1), c2 i

theorem c2_le_c2m {i N : ℕ} (h : i ≤ N) : c2 i ≤ c2m N :=
  Finset.single_le_sum (f := c2) (fun _ _ => c2_nonneg _) (Finset.mem_range.2 (by omega))

theorem c2m_nonneg (N : ℕ) : 0 ≤ c2m N := Finset.sum_nonneg fun _ _ => c2_nonneg _

/-- The constant of the exponential bound. -/
def cE (m : ι → ι → ℝ) (η : ℝ) (p : ℕ) : ℝ :=
  c3 p * (1 + 2 * wt m * c2m (p + 1) / (4 * η)) ^ (p + 1) * (1 + (1 + 1 / (2 * η))) ^ (p + 1) * 2 ^ (3 * p + 1)

theorem cE_nonneg (m : ι → ι → ℝ) {η : ℝ} (hη : 0 < η) (p : ℕ) : 0 ≤ cE m η p := by
  have := wt_nonneg m; have := c2m_nonneg (p + 1); have := c3_nonneg p
  unfold cE; positivity

/-- **Pathwise derivative bound of `exp (-Λ)`**, with at least two factors of the gap. -/
theorem Bnd.exp_bound (h : Alive W) (hT : Tame W) {a b : ι} (m : ι → ι → ℝ) {x : ι → ℝ}
    (hx : x ∈ Cfg a b) {S η : ℝ} (hb : Bnd W (x a) (x b) S η) (p : ℕ) {J : ℕ} (hJ : 3 * p + 3 ≤ J) :
    (x b - x a) ^ (p + 1) * ‖iteratedFDeriv ℝ (p + 1) (fun y => Real.exp (-Lam W m y)) x‖ ≤
      cE m η p * (Real.exp (-Lam W m x) * (((x b - x a) * S) ^ 2 + ((x b - x a) * S) ^ J)) := by
  have hd : 0 < x b - x a := by linarith [hx.2.1]
  have hw := wt_nonneg m
  have hcm := c2m_nonneg (p + 1)
  have hS := hb.hS
  have hη := hb.hη
  set d := x b - x a with hdd
  set K := Kf (x a) (x b) S η with hKd
  set s := d * S with hs
  have hs0 : 0 < s := mul_pos hd hS
  have hK : 0 ≤ K := by rw [hKd]; unfold Kf; positivity
  set c := 2 * wt m * c2m (p + 1) / (4 * η) with hc
  have hc0 : 0 ≤ c := by positivity
  set e := c * s ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have h1 := norm_exp_neg_small (isOpen_Cfg a b) hx (contDiffOn_Lam h hT m a b (p + 1)) hK he0
    (fun i hi => (hb.Lam_bound h hT m hx i).trans (by
      have := c2_le_c2m hi
      calc 2 * wt m * c2 i * ((d * S) ^ 2 / (4 * η)) * K ^ i
          ≤ 2 * wt m * c2m (p + 1) * ((d * S) ^ 2 / (4 * η)) * K ^ i := by gcongr
        _ = e * K ^ i := by rw [he, hc, hs]; ring))
  have hdK : d * K = 1 + s * (1 + 1 / (2 * η)) := by
    rw [hKd, Kf, ← hdd, hs]; field_simp
    try ring
  set c' := 1 + 1 / (2 * η) with hc'
  have hc'0 : 0 ≤ c' := by positivity
  have h3 := c3_nonneg p
  have hexp := (Real.exp_pos (-Lam W m x)).le
  have b1 : (d * K) ^ (p + 1) ≤ ((1 + c') * (1 + s)) ^ (p + 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [hdK]; nlinarith [mul_nonneg hc'0 hs0.le]
  have b2 : (1 + e) ^ p ≤ ((1 + c) * (1 + s) ^ 2) ^ p := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [he]; nlinarith [mul_nonneg hc0 hs0.le, sq_nonneg s]
  have b3 : e ≤ (1 + c) * s ^ 2 := by rw [he]; nlinarith [sq_nonneg s]
  have b4 := sq_mul_pow_le hs0.le (k := 3 * p + 1) (J := J) (by omega)
  calc d ^ (p + 1) * ‖iteratedFDeriv ℝ (p + 1) (fun y => Real.exp (-Lam W m y)) x‖
      ≤ d ^ (p + 1) * (c3 p * Real.exp (-Lam W m x) * (e * (1 + e) ^ p * K ^ (p + 1))) := by gcongr
    _ = c3 p * Real.exp (-Lam W m x) * (e * (1 + e) ^ p * (d * K) ^ (p + 1)) := by rw [mul_pow]; ring
    _ ≤ c3 p * Real.exp (-Lam W m x) * (((1 + c) * s ^ 2) * ((1 + c) * (1 + s) ^ 2) ^ p *
          ((1 + c') * (1 + s)) ^ (p + 1)) := by gcongr
    _ = c3 p * (1 + c) ^ (p + 1) * (1 + c') ^ (p + 1) * Real.exp (-Lam W m x) *
          (s ^ 2 * (1 + s) ^ (3 * p + 1)) := by
        generalize 1 + c = A
        generalize 1 + c' = A'
        generalize 1 + s = Z
        rw [show 3 * p + 1 = 2 * p + (p + 1) by ring, pow_add Z, pow_mul, mul_pow, mul_pow, pow_succ A]; ring
    _ ≤ c3 p * (1 + c) ^ (p + 1) * (1 + c') ^ (p + 1) * Real.exp (-Lam W m x) *
          (2 ^ (3 * p + 1) * (s ^ 2 + s ^ J)) := by gcongr
    _ = _ := by rw [cE]; ring

end IGBlueprint.Lib.ExtZhan
