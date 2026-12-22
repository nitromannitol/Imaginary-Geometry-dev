import IGBlueprint.Lib.N21_3FinW

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Node 21.3: the regularised separator angle, its generator and its bracket -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- The generator of the separator direction with half-gap value `s`. -/
def Gs (p : Seed) (j0 jh : ℝ → ℝ) (γ γ' : Fin 2 → ℝ) (s v : ℝ) (e : PlaneRay) : ℝ :=
  gb p 0 γ (j0 (hs v e ^ 2)) (deriv j0 (hs v e ^ 2)) (deriv (deriv j0) (hs v e ^ 2)) v e +
    gb p 0 γ' (jh (hs v e ^ 2) * s) (deriv jh (hs v e ^ 2) * s + jh (hs v e ^ 2) * (1 / (2 * s)))
      (deriv (deriv jh) (hs v e ^ 2) * s + 2 * (deriv jh (hs v e ^ 2) * (1 / (2 * s))) +
        jh (hs v e ^ 2) * (-1 / (4 * s ^ 3))) v e

/-- The bracket direction of the separator direction with half-gap value `s`. -/
def Ds (p : Seed) (j0 jh : ℝ → ℝ) (γ γ' : Fin 2 → ℝ) (s v : ℝ) (e : PlaneRay) : ℝ :=
  db p 0 γ (j0 (hs v e ^ 2)) (deriv j0 (hs v e ^ 2)) v e +
    db p 0 γ' (jh (hs v e ^ 2) * s) (deriv jh (hs v e ^ 2) * s + jh (hs v e ^ 2) * (1 / (2 * s))) v e

/-- The regularised component. -/
def Fe (p : Seed) (j0 jh : ℝ → ℝ) (γ γ' : Fin 2 → ℝ) (f : ℝ → ℝ) (y : Fin 2 → ℝ) : ℝ :=
  blk p 0 γ j0 y + blk p 0 γ' (fun r => jh r * f r) y

theorem deriv_props {φ : ℝ → ℝ} (h : ContDiff ℝ 3 φ) :
    Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧ Continuous (deriv φ) ∧
      Continuous (deriv (deriv φ)) := by
  have h2 : ContDiff ℝ 2 (deriv φ) := by simpa using h.iterate_deriv' 2 1
  have h1 : ContDiff ℝ 1 (deriv (deriv φ)) := by simpa using h2.iterate_deriv' 1 1
  exact ⟨h.differentiable (by norm_num), h2.differentiable (by norm_num), h2.continuous,
    h1.continuous⟩

section Gen

variable {p : Seed} (hk : kap p ≠ 0) {j0 jh : ℝ → ℝ} (c0 : ContDiff ℝ 3 j0) (ch : ContDiff ℝ 3 jh)
  (γ γ' : Fin 2 → ℝ)

theorem contDiff_Fe (c0 : ContDiff ℝ 3 j0) (ch : ContDiff ℝ 3 jh) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) : ContDiff ℝ 3 (Fe p j0 jh γ γ' f) :=
  (contDiff_blk p 0 γ c0).add (contDiff_blk p 0 γ' (ch.mul hf))

include hk c0 ch in
/-- **Values, generator and bracket direction of the regularised component.** -/
theorem Fe_along {ε : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hfe : ∀ r ∈ Icc (0 : ℝ) 1, f r = Real.sqrt (r + ε) ∧ deriv f r = 1 / (2 * Real.sqrt (r + ε)) ∧
      deriv (deriv f) r = -1 / (4 * Real.sqrt (r + ε) ^ 3)) (v : ℝ) (e : PlaneRay) :
    Fe p j0 jh γ γ' f (Yv p v e) = Wv p j0 jh γ γ' (se ε v e) v e ∧
      gen p (Fe p j0 jh γ γ' f) v e = Gs p j0 jh γ γ' (se ε v e) v e ∧
      dir p (Fe p j0 jh γ γ' f) v e = Ds p j0 jh γ γ' (se ε v e) v e := by
  have hjf : ContDiff ℝ 3 fun r => jh r * f r := ch.mul hf
  obtain ⟨d1, d2, -, -⟩ := deriv_props ch
  obtain ⟨d3, d4, -, -⟩ := deriv_props hf
  obtain ⟨e0, e1, e2⟩ := hfe _ (hs_sq_mem v e)
  have hR : Real.sin (rX v e / 2) ^ 2 = hs v e ^ 2 := rfl
  have hse : Real.sqrt (hs v e ^ 2 + ε) = se ε v e := rfl
  rw [hR, hse] at e0 e1 e2
  have D1 : deriv (fun r => jh r * f r) = fun r => deriv jh r * f r + jh r * deriv f r :=
    funext fun r => ((d1 r).hasDerivAt.mul (d3 r).hasDerivAt).deriv
  have D2 : deriv (deriv fun r => jh r * f r) (hs v e ^ 2) =
      deriv (deriv jh) (hs v e ^ 2) * f (hs v e ^ 2) +
        2 * (deriv jh (hs v e ^ 2) * deriv f (hs v e ^ 2)) +
          jh (hs v e ^ 2) * deriv (deriv f) (hs v e ^ 2) := by
    rw [D1]
    have h := ((d2 (hs v e ^ 2)).hasDerivAt.mul (d3 (hs v e ^ 2)).hasDerivAt).add
      ((d1 (hs v e ^ 2)).hasDerivAt.mul (d4 (hs v e ^ 2)).hasDerivAt)
    exact h.deriv.trans (by ring)
  have hF1 := contDiff_blk p 0 γ c0
  have hF2 := contDiff_blk p 0 γ' hjf
  have a1 := blk_along v e hk 0 γ c0
  have a2 := blk_along v e hk 0 γ' hjf
  rw [hR] at a1 a2
  rw [D2, D1] at a2
  beta_reduce at a2
  rw [e0, e1, e2] at a2
  have hd1 := hF1.differentiable (by norm_num)
  have hd2 := hF2.differentiable (by norm_num)
  have hdd1 : Differentiable ℝ (fderiv ℝ (blk p 0 γ j0)) :=
    (hF1.fderiv_right (show 2 + 1 ≤ (3 : WithTop ℕ∞) by norm_num)).differentiable (by norm_num)
  have hdd2 : Differentiable ℝ (fderiv ℝ (blk p 0 γ' fun r => jh r * f r)) :=
    (hF2.fderiv_right (show 2 + 1 ≤ (3 : WithTop ℕ∞) by norm_num)).differentiable (by norm_num)
  have hFe : Fe p j0 jh γ γ' f = blk p 0 γ j0 + blk p 0 γ' fun r => jh r * f r := rfl
  have hf1 : fderiv ℝ (Fe p j0 jh γ γ' f) =
      fderiv ℝ (blk p 0 γ j0) + fderiv ℝ (blk p 0 γ' fun r => jh r * f r) := by
    funext y; rw [hFe, fderiv_add (hd1 y) (hd2 y)]; rfl
  have hf2 : fderiv ℝ (fderiv ℝ (Fe p j0 jh γ γ' f)) (Yv p v e) =
      fderiv ℝ (fderiv ℝ (blk p 0 γ j0)) (Yv p v e) +
        fderiv ℝ (fderiv ℝ (blk p 0 γ' fun r => jh r * f r)) (Yv p v e) := by
    rw [hf1, fderiv_add (hdd1 _) (hdd2 _)]
  refine ⟨?_, ?_, ?_⟩
  · unfold Fe blk Wv
    rw [rr_Yv v e hk, hR]
    beta_reduce
    rw [e0]
  · unfold gen Gs
    rw [hf2, hf1, ← a1.2, ← a2.2]
    simp only [Pi.add_apply, add_apply]
    ring
  · unfold dir Ds
    rw [hf1, ← a1.1, ← a2.1]
    simp only [Pi.add_apply, add_apply]

end Gen

/-! ### Bounds -/

theorem gb_real_bound {A P s x1 x2 x3 b m φ0 φ1 φ2 : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hs0 : 0 < s)
    (hs2 : s ≤ 2) (h1 : |x1| ≤ A) (h2 : |x2| ≤ A) (h3 : |x3| ≤ A) (hb : |b| ≤ A)
    (hm : |m| ≤ A * s) (f0 : |φ0| ≤ P) (f1 : |φ1| ≤ P / s) (f2 : |φ2| ≤ P / s ^ 3) :
    |x1 * φ0 + x2 * (φ1 * b + (1 / 2) * φ2 * m ^ 2) - x3 * φ1 * m| ≤
      (2 * A * P + 3 * A ^ 2 * P + A ^ 3 * P) / s ∧
    |x3 * φ0 - x2 * φ1 * m| ≤ A * P + A ^ 2 * P := by
  have hps : 0 ≤ P / s := by positivity
  have hps3 : 0 ≤ P / s ^ 3 := by positivity
  have t1 : |x1 * φ0| ≤ A * P := by rw [abs_mul]; exact mul_le_mul h1 f0 (abs_nonneg _) hA
  have t1' : |x3 * φ0| ≤ A * P := by rw [abs_mul]; exact mul_le_mul h3 f0 (abs_nonneg _) hA
  have t2 : |x2 * (φ1 * b)| ≤ A * (P / s * A) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul h2 (mul_le_mul f1 hb (abs_nonneg _) hps) (by positivity) hA
  have hm2 : |m ^ 2| ≤ (A * s) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have t3 : |x2 * (φ2 * m ^ 2)| ≤ A * (P / s ^ 3 * (A * s) ^ 2) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul h2 (mul_le_mul f2 hm2 (abs_nonneg _) hps3) (by positivity) hA
  have t4 : ∀ x : ℝ, |x| ≤ A → |x * φ1 * m| ≤ A * (P / s) * (A * s) := fun x hx => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hx f1 (abs_nonneg _) hA) hm (abs_nonneg _) (by positivity)
  have e3 : A * (P / s ^ 3 * (A * s) ^ 2) = A ^ 3 * P / s := by field_simp
  have e4 : A * (P / s) * (A * s) = A ^ 2 * P := by field_simp
  rw [e3] at t3
  rw [e4] at t4
  have hle : ∀ y : ℝ, 0 ≤ y → y ≤ 2 * y / s := fun y hy => by
    rw [le_div_iff₀ hs0]; nlinarith
  constructor
  · have e : x1 * φ0 + x2 * (φ1 * b + (1 / 2) * φ2 * m ^ 2) - x3 * φ1 * m =
        x1 * φ0 + x2 * (φ1 * b) + (1 / 2) * (x2 * (φ2 * m ^ 2)) - x3 * φ1 * m := by ring
    rw [e]
    have a1 := abs_le.1 t1; have a2 := abs_le.1 t2; have a3 := abs_le.1 t3
    have a4 := abs_le.1 (t4 x3 h3)
    have b1 := hle (A * P) (by positivity)
    have b2 := hle (A ^ 2 * P) (by positivity)
    have b3 : 0 ≤ A ^ 3 * P / s := by positivity
    have e5 : (2 * A * P + 3 * A ^ 2 * P + A ^ 3 * P) / s =
        2 * (A * P) / s + 2 * (A ^ 2 * P) / s + A * (P / s * A) + A ^ 3 * P / s := by
      field_simp; ring
    rw [e5, abs_le]
    constructor <;> linarith
  · exact (abs_sub _ _).trans (add_le_add t1' (t4 x2 h2))

end IGBlueprint.Lib.N21_3Fin
