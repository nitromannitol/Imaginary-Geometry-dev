import LQGDimension.Existence.CountableGram

/-!
# A measurable Cholesky factor of a positive semidefinite kernel on `ℕ`

For a kernel `Q : ℕ → ℕ → ℝ`, `chol Q` is the lower triangular factor computed row by row
(Cholesky–Banachiewicz, with zero pivots giving zero columns). It is an explicit function of the
entries of `Q`, hence measurable in a measurable family of kernels (`measurable_chol`), and when
`Q` is positive semidefinite on every finite set, `Q m n = Σ_k chol Q m k * chol Q n k`
(`sum_chol_mul_chol`). The proof identifies `chol Q` with the Gram–Schmidt coefficients of a
feature map of `Q` (`LQGDimension.CountableGram`).
-/

noncomputable section

open scoped RealInnerProductSpace
open InnerProductSpace Finset

namespace IGBlueprint.Lib.N2_2Gram

/-- The Cholesky factor of a kernel on `ℕ`, row by row. -/
def chol (Q : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | n, k =>
    if hk : k < n then
      if chol Q k k = 0 then 0
      else (Q n k - ∑ j : Fin k, chol Q n j * chol Q k j) / chol Q k k
    else if hkn : k = n then Real.sqrt (Q n n - ∑ j : Fin n, chol Q n j ^ 2) else 0
termination_by n k => (n, k)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ hk
  · exact Prod.Lex.right _ j.2
  · exact Prod.Lex.left _ _ hk
  · exact Prod.Lex.right _ (hkn ▸ j.2)

theorem chol_of_lt (Q : ℕ → ℕ → ℝ) {n k : ℕ} (hk : k < n) :
    chol Q n k = if chol Q k k = 0 then 0
      else (Q n k - ∑ j : Fin k, chol Q n j * chol Q k j) / chol Q k k := by
  rw [chol, dif_pos hk]

theorem chol_self (Q : ℕ → ℕ → ℝ) (n : ℕ) :
    chol Q n n = Real.sqrt (Q n n - ∑ j : Fin n, chol Q n j ^ 2) := by
  rw [chol, dif_neg (lt_irrefl n), dif_pos rfl]

theorem chol_of_gt (Q : ℕ → ℕ → ℝ) {n k : ℕ} (hk : n < k) : chol Q n k = 0 := by
  rw [chol, dif_neg (not_lt.2 hk.le), dif_neg hk.ne']

/-- Measurability of the Cholesky factor in a measurable family of kernels. -/
theorem measurable_chol {α : Type*} [MeasurableSpace α] {Q : α → ℕ → ℕ → ℝ}
    (hQ : ∀ n k, Measurable fun a => Q a n k) (n k : ℕ) :
    Measurable fun a => chol (Q a) n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ihn =>
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  rcases lt_trichotomy k n with hk | rfl | hk
  · simp_rw [chol_of_lt _ hk]
    have hkk := ihn k hk k
    refine Measurable.ite (measurableSet_eq_fun hkk measurable_const) measurable_const ?_
    refine ((hQ n k).sub ?_).div hkk
    exact Finset.measurable_sum _ fun j _ => (ihk j j.2).mul (ihn k hk j)
  · simp_rw [chol_self]
    refine ((hQ k k).sub ?_).sqrt
    exact Finset.measurable_sum _ fun j _ => (ihk j j.2).pow_const 2
  · simp_rw [chol_of_gt _ hk]
    exact measurable_const

section Gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : ℕ → E)

/-- The Gram–Schmidt coefficients. -/
def gsc (n k : ℕ) : ℝ := ⟪gramSchmidtNormed ℝ u k, u n⟫

theorem gramSchmidt_eq_sub_sum (k : ℕ) :
    gramSchmidt ℝ u k = u k - ∑ i ∈ Iio k, gsc u k i • gramSchmidtNormed ℝ u i := by
  conv_lhs => rw [gramSchmidt_def ℝ u k]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.starProjection_singleton]
  simp only [gsc, gramSchmidtNormed, inner_smul_left, smul_smul]
  by_cases h0 : gramSchmidt ℝ u i = 0
  · simp [h0]
  · have hn : ‖gramSchmidt ℝ u i‖ ≠ 0 := norm_ne_zero_iff.2 h0
    congr 1
    simp only [RCLike.conj_to_real, map_inv₀]
    field_simp
    norm_cast

theorem inner_gramSchmidt_self (k : ℕ) :
    ⟪gramSchmidt ℝ u k, u k⟫ = ‖gramSchmidt ℝ u k‖ ^ 2 := by
  have h := gramSchmidt_def' ℝ u k
  conv_lhs => rw [h]
  rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
  have : ∀ i ∈ Iio k, ⟪gramSchmidt ℝ u k,
      (ℝ ∙ gramSchmidt ℝ u i).starProjection (u k)⟫ = 0 := by
    intro i hi
    rw [Submodule.starProjection_singleton, inner_smul_right,
      gramSchmidt_orthogonal ℝ u (Finset.mem_Iio.1 hi).ne', mul_zero]
  rw [Finset.sum_eq_zero this, add_zero]

theorem gsc_self (k : ℕ) : gsc u k k = ‖gramSchmidt ℝ u k‖ := by
  simp only [gsc, gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real,
    inner_gramSchmidt_self]
  by_cases h0 : ‖gramSchmidt ℝ u k‖ = 0
  · simp [h0]
  · field_simp
    rfl

theorem gsc_of_gt {n k : ℕ} (h : n < k) : gsc u n k = 0 :=
  LQGDimension.CountableGram.cgram_gsn_inner_eq_zero u h

theorem inner_eq_sum_gsc (m n N : ℕ) (hm : m ≤ N) (hn : n ≤ N) :
    ⟪u m, u n⟫ = ∑ k ∈ range (N + 1), gsc u m k * gsc u n k := by
  rw [LQGDimension.CountableGram.cgram_inner_eq_tsum u m n, tsum_eq_sum (s := range (N + 1))]
  · rfl
  · intro k hk
    have hk' : N < k := by simpa [Nat.lt_succ_iff] using hk
    show gsc u m k * gsc u n k = 0
    rw [gsc_of_gt u (hm.trans_lt hk'), zero_mul]

theorem gsc_of_lt {n k : ℕ} (hk : k < n) :
    gsc u n k = if gsc u k k = 0 then 0
      else (⟪u n, u k⟫ - ∑ j : Fin k, gsc u n j * gsc u k j) / gsc u k k := by
  rw [gsc_self]
  by_cases h0 : ‖gramSchmidt ℝ u k‖ = 0
  · rw [if_pos h0]
    have : gramSchmidt ℝ u k = 0 := norm_eq_zero.1 h0
    simp [gsc, gramSchmidtNormed, this]
  · rw [if_neg h0]
    have hgs : gsc u n k = ⟪gramSchmidt ℝ u k, u n⟫ / ‖gramSchmidt ℝ u k‖ := by
      simp only [gsc, gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real]
      field_simp
      simp only [RCLike.ofReal_real_eq_id, id]
      ring
    rw [hgs, gramSchmidt_eq_sub_sum, inner_sub_left, sum_inner, real_inner_comm (u k)]
    congr 2
    have hI : Iio k = range k := by ext; simp
    rw [Fin.sum_univ_eq_sum_range (fun j => gsc u n j * gsc u k j), hI]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    simp only [gsc]
    ring

theorem gsc_self_eq_sqrt (n : ℕ) :
    gsc u n n = Real.sqrt (⟪u n, u n⟫ - ∑ j : Fin n, gsc u n j ^ 2) := by
  have h := inner_eq_sum_gsc u n n n le_rfl le_rfl
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun k => gsc u n k * gsc u n k)] at h
  have hs : ∑ j : Fin n, gsc u n j ^ 2 = ∑ j : Fin n, gsc u n j * gsc u n j :=
    Finset.sum_congr rfl fun j _ => sq _
  rw [hs, h, add_sub_cancel_left, ← sq, Real.sqrt_sq]
  rw [gsc_self]
  exact norm_nonneg _

end Gram

/-- `chol Q` is the Gram–Schmidt coefficient matrix of any feature map of `Q`. -/
theorem chol_eq_gsc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : ℕ → E)
    {Q : ℕ → ℕ → ℝ} (hQ : ∀ m n, ⟪u m, u n⟫ = Q m n) (n k : ℕ) : chol Q n k = gsc u n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ihn =>
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  rcases lt_trichotomy k n with hk | rfl | hk
  · have e1 : ∀ j : Fin k, chol Q n j = gsc u n j := fun j => ihk j j.2
    rw [chol_of_lt _ hk, gsc_of_lt u hk, hQ]
    simp only [e1, ihn k hk]
  · have e1 : ∀ j : Fin k, chol Q k j = gsc u k j := fun j => ihk j j.2
    rw [chol_self, gsc_self_eq_sqrt, hQ]
    simp only [e1]
  · rw [chol_of_gt _ hk, gsc_of_gt u hk]

/-- **The Gram identity**: for a kernel positive semidefinite on every finite set,
`Q m n = Σ_{k ≤ N} chol Q m k * chol Q n k` once `m, n ≤ N`. -/
theorem sum_chol_mul_chol {Q : ℕ → ℕ → ℝ}
    (hQ : ∀ F : Finset ℕ, LQGDimension.PSDOn F Q) {m n N : ℕ} (hm : m ≤ N)
    (hn : n ≤ N) : ∑ k ∈ range (N + 1), chol Q m k * chol Q n k = Q m n := by
  obtain ⟨E, _, _, u, hu⟩ := LQGDimension.CountableGram.cgram_exists_feature Q hQ
  rw [← hu, inner_eq_sum_gsc u m n N hm hn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chol_eq_gsc u hu, chol_eq_gsc u hu]

end IGBlueprint.Lib.N2_2Gram
