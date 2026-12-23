import IGBlueprint.Lib.N21_3FinW2

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Node 21.3: uniform bounds and the vanishing bracket of the separator direction -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

theorem coords_bound (p : Seed) : ∃ L, 1 ≤ L ∧ ∀ v e i, |Yv p v e i| ≤ L ∧ |dY p v e i| ≤ L ∧
    |uY v e i| ≤ L := by
  refine ⟨|cco p| + |uco p| + ‖Kco p‖ + 1, ?_, fun v e i => ?_⟩
  · have := abs_nonneg (cco p); have := abs_nonneg (uco p); have := norm_nonneg (Kco p); linarith
  have h1 := norm_sg_le p v e
  have h2 : ‖sg p v e + Kco p * cis (rU v e)‖ ≤ |cco p| + |uco p| + ‖Kco p‖ := by
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul, norm_cis, mul_one]
  have hK := norm_nonneg (Kco p)
  have hc := abs_nonneg (cco p)
  have hu := abs_nonneg (uco p)
  fin_cases i
  · refine ⟨(Complex.abs_re_le_norm _).trans (by linarith), ?_, ?_⟩
    · show |-(sg p v e + Kco p * cis (rU v e)).re| ≤ _
      rw [abs_neg]; exact (Complex.abs_re_le_norm _).trans (by linarith)
    · show |-Real.sin (rU v e)| ≤ _
      rw [abs_neg]; have := Real.abs_sin_le_one (rU v e); linarith
  · refine ⟨(Complex.abs_im_le_norm _).trans (by linarith), ?_, ?_⟩
    · show |-(sg p v e + Kco p * cis (rU v e)).im| ≤ _
      rw [abs_neg]; exact (Complex.abs_im_le_norm _).trans (by linarith)
    · show |Real.cos (rU v e)| ≤ _
      have := Real.abs_cos_le_one (rU v e); linarith

theorem abs_dt2_le {γ y : Fin 2 → ℝ} {L : ℝ} (hy : ∀ i, |y i| ≤ L) :
    |dt2 γ y| ≤ (|γ 0| + |γ 1|) * L := by
  unfold dt2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hy 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hy 1) (abs_nonneg _))

theorem abs_sin_div_le {p : Seed} (hp : p.good) {s v : ℝ} {e : PlaneRay} (h : hs v e ≤ s) :
    |Real.sin (rX v e) / (2 * cco p)| ≤ 1 / cco p * s := by
  have hc := cco_pos hp
  have h0 := hs_nonneg v e
  rw [sin_eq, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * hs v e),
    abs_of_pos (by positivity : 0 < 2 * cco p), one_div, inv_mul_eq_div,
    div_le_div_iff₀ (by positivity) hc]
  have h1 : 2 * hs v e * |Real.cos (rX v e / 2)| ≤ 2 * s :=
    (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (by linarith)
  nlinarith

/-- Products with the regularised square root. -/
theorem reg_bounds {c s a0 a1 a2 : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hs2 : s ≤ 2) (h0 : |a0| ≤ c)
    (h1 : |a1| ≤ c) (h2 : |a2| ≤ c) :
    (|a0| ≤ 21 * c ∧ |a1| ≤ 21 * c / s ∧ |a2| ≤ 21 * c / s ^ 3) ∧
    |a0 * s| ≤ 21 * c ∧ |a1 * s + a0 * (1 / (2 * s))| ≤ 21 * c / s ∧
    |a2 * s + 2 * (a1 * (1 / (2 * s))) + a0 * (-1 / (4 * s ^ 3))| ≤ 21 * c / s ^ 3 := by
  have hs3 : 0 < s ^ 3 := by positivity
  have hs38 : s ^ 3 ≤ 8 := by
    calc s ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hs.le hs2 3
      _ = 8 := by norm_num
  have i0 : |a0 * s| ≤ c * 2 := by
    rw [abs_mul, abs_of_pos hs]; exact mul_le_mul h0 hs2 hs.le hc
  have i1 : |a1 * s| ≤ 4 * c / s := by
    rw [abs_mul, abs_of_pos hs, le_div_iff₀ hs]
    calc |a1| * s * s ≤ c * 2 * 2 :=
          mul_le_mul (mul_le_mul h1 hs2 hs.le hc) hs2 hs.le (by positivity)
      _ = 4 * c := by ring
  have i2 : |a0 * (1 / (2 * s))| ≤ c / s := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * s)), mul_one_div]
    exact div_le_div₀ hc h0 hs (by linarith)
  have i3 : |a2 * s| ≤ 16 * c / s ^ 3 := by
    rw [abs_mul, abs_of_pos hs, le_div_iff₀ hs3]
    calc |a2| * s * s ^ 3 ≤ c * 2 * 8 :=
          mul_le_mul (mul_le_mul h2 hs2 hs.le hc) hs38 hs3.le (by positivity)
      _ = 16 * c := by ring
  have i4 : |2 * (a1 * (1 / (2 * s)))| ≤ 4 * c / s ^ 3 := by
    have e' : 2 * (a1 * (1 / (2 * s))) = a1 * s ^ 2 / s ^ 3 := by field_simp
    rw [e', abs_div, abs_of_pos hs3, abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
    refine div_le_div_of_nonneg_right ?_ hs3.le
    calc |a1| * s ^ 2 ≤ c * 2 ^ 2 :=
          mul_le_mul h1 (pow_le_pow_left₀ hs.le hs2 2) (by positivity) hc
      _ = 4 * c := by ring
  have i5 : |a0 * (-1 / (4 * s ^ 3))| ≤ c / s ^ 3 := by
    have e' : a0 * (-1 / (4 * s ^ 3)) = -a0 / 4 / s ^ 3 := by field_simp
    rw [e', abs_div, abs_of_pos hs3]
    refine div_le_div_of_nonneg_right ?_ hs3.le
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  refine ⟨⟨by linarith, ?_, ?_⟩, by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ hs]
    calc |a1| * s ≤ c * 2 := mul_le_mul h1 hs2 hs.le hc
      _ ≤ 21 * c := by linarith
  · rw [le_div_iff₀ hs3]
    calc |a2| * s ^ 3 ≤ c * 8 := mul_le_mul h2 hs38 hs3.le hc
      _ ≤ 21 * c := by linarith
  · calc _ ≤ 4 * c / s + c / s := (abs_add_le _ _).trans (add_le_add i1 i2)
      _ ≤ 21 * c / s := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hs.le
  · calc _ ≤ 16 * c / s ^ 3 + 4 * c / s ^ 3 + c / s ^ 3 :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add i3 i4)) i5)
      _ = 21 * c / s ^ 3 := by rw [← add_div, ← add_div]; congr 1; ring

/-- **Uniform bounds for the generator and the bracket direction.** -/
theorem exists_Gs_bound {p : Seed} (hp : p.good) {j0 jh : ℝ → ℝ} (c0 : ContDiff ℝ 3 j0)
    (ch : ContDiff ℝ 3 jh) (γ γ' : Fin 2 → ℝ) : ∃ C, 0 ≤ C ∧ ∀ s v e, hs v e ≤ s → 0 < s → s ≤ 2 →
      |Gs p j0 jh γ γ' s v e| ≤ C / s ∧ |Ds p j0 jh γ γ' s v e| ≤ C := by
  obtain ⟨L, hL, hb⟩ := coords_bound p
  have hc := cco_pos hp
  obtain ⟨-, -, d01, d02⟩ := deriv_props c0
  obtain ⟨-, -, dh1, dh2⟩ := deriv_props ch
  have hcp : ∀ φ : ℝ → ℝ, Continuous φ → ∃ B, ∀ v e, |φ (hs v e ^ 2)| ≤ B := fun φ hφ => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hφ.continuousOn
    exact ⟨B, fun v e => hB _ (hs_sq_mem v e)⟩
  obtain ⟨B1, h1⟩ := hcp _ c0.continuous
  obtain ⟨B2, h2⟩ := hcp _ d01
  obtain ⟨B3, h3⟩ := hcp _ d02
  obtain ⟨B4, h4⟩ := hcp _ ch.continuous
  obtain ⟨B5, h5⟩ := hcp _ dh1
  obtain ⟨B6, h6⟩ := hcp _ dh2
  have pos : ∀ {φ : ℝ → ℝ} {B : ℝ}, (∀ v e, |φ (hs v e ^ 2)| ≤ B) → 0 ≤ B := fun h =>
    (abs_nonneg _).trans (h 0 default)
  have p1 := pos h1; have p2 := pos h2; have p3 := pos h3
  have p4 := pos h4; have p5 := pos h5; have p6 := pos h6
  set c := B1 + B2 + B3 + B4 + B5 + B6 with hcdef
  have hc0 : 0 ≤ c := by positivity
  set A := (|γ 0| + |γ 1| + (|γ' 0| + |γ' 1|)) * L + (4 * L ^ 2 + 1) / |kap p| + 1 / cco p with hA
  have g0 : 0 ≤ (|γ 0| + |γ 1|) * L := by positivity
  have g0' : 0 ≤ (|γ' 0| + |γ' 1|) * L := by positivity
  have q0 : 0 ≤ (4 * L ^ 2 + 1) / |kap p| := by positivity
  have q1 : 0 ≤ 1 / cco p := by positivity
  have hA0 : 0 ≤ A := by rw [hA, add_mul]; positivity
  have a1 : (|γ 0| + |γ 1|) * L ≤ A := by rw [hA, add_mul]; linarith
  have a2 : (|γ' 0| + |γ' 1|) * L ≤ A := by rw [hA, add_mul]; linarith
  have a3 : (4 * L ^ 2 + 1) / |kap p| ≤ A := by rw [hA, add_mul]; linarith
  have a4 : 1 / cco p ≤ A := by rw [hA, add_mul]; linarith
  have hbet : ∀ v e, |bet p v e| ≤ A := fun v e => by
    refine le_trans ?_ a3
    unfold bet
    rw [abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have h : |dt2 (Yv p v e) (dY p v e)| ≤ 2 * L ^ 2 := by
      refine (abs_dt2_le (L := L) fun i => (hb v e i).2.1).trans ?_
      have h0 := (hb v e 0).1; have h1' := (hb v e 1).1
      nlinarith
    have := abs_le.1 h
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have haff : ∀ (δ : Fin 2 → ℝ) v e, aff 0 δ (Yv p v e) = dt2 δ (Yv p v e) := fun δ v e => by
    unfold aff dt2; ring
  refine ⟨2 * (2 * A * (21 * c) + 3 * A ^ 2 * (21 * c) + A ^ 3 * (21 * c)), by positivity,
    fun s v e hs0 hs1 hs2 => ?_⟩
  have hm : |Real.sin (rX v e) / (2 * cco p)| ≤ A * s :=
    (abs_sin_div_le hp hs0).trans (mul_le_mul_of_nonneg_right a4 hs1.le)
  have hP : 0 ≤ 21 * c := by positivity
  obtain ⟨⟨r0, r1, r2⟩, -⟩ := reg_bounds hc0 hs1 hs2 ((h1 v e).trans (by linarith : B1 ≤ c))
    ((h2 v e).trans (by linarith : B2 ≤ c)) ((h3 v e).trans (by linarith : B3 ≤ c))
  obtain ⟨-, f1, f2, f3⟩ := reg_bounds hc0 hs1 hs2 ((h4 v e).trans (by linarith : B4 ≤ c))
    ((h5 v e).trans (by linarith : B5 ≤ c)) ((h6 v e).trans (by linarith : B6 ≤ c))
  have R1 := gb_real_bound hA0 hP hs1 hs2 (x1 := dt2 γ (dY p v e)) (x2 := aff 0 γ (Yv p v e))
    (x3 := dt2 γ (uY v e)) (b := bet p v e) (m := Real.sin (rX v e) / (2 * cco p))
    ((abs_dt2_le fun i => (hb v e i).2.1).trans a1)
    (by rw [haff]; exact (abs_dt2_le fun i => (hb v e i).1).trans a1)
    ((abs_dt2_le fun i => (hb v e i).2.2).trans a1) (hbet v e) hm r0 r1 r2
  have R2 := gb_real_bound hA0 hP hs1 hs2 (x1 := dt2 γ' (dY p v e)) (x2 := aff 0 γ' (Yv p v e))
    (x3 := dt2 γ' (uY v e)) (b := bet p v e) (m := Real.sin (rX v e) / (2 * cco p))
    ((abs_dt2_le fun i => (hb v e i).2.1).trans a2)
    (by rw [haff]; exact (abs_dt2_le fun i => (hb v e i).1).trans a2)
    ((abs_dt2_le fun i => (hb v e i).2.2).trans a2) (hbet v e) hm f1 f2 f3
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add R1.1 R2.1).trans (le_of_eq ?_))
    ring
  · refine (abs_add_le _ _).trans ((add_le_add R1.2 R2.2).trans ?_)
    have : 0 ≤ A ^ 3 * (21 * c) := by positivity
    have : 0 ≤ A ^ 2 * (21 * c) := by positivity
    have : 0 ≤ A * (21 * c) := by positivity
    linarith

end IGBlueprint.Lib.N21_3Fin
