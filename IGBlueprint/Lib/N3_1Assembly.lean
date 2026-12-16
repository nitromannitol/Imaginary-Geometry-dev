import IGBlueprint.Lib.N3_1Moments

/-! Helpers for node 3.1: triangular inversion and assembly (IG.tex 1152-1175).

`Ex μ r c r' c'` is the expectation of the entry `(r, r'), (c, c')` of `U_F`, `F ~ μ`, and
`Law μ ν` is the law of `F ∘ G` for independent `F ~ μ`, `G ~ ν`. The matrices `E U_F` are
triangular with nonzero diagonal and `E U_{F∘G}` is their product (`integral_law`), so the law of
the composition and either factor determine the expected entries of the other factor
(`Ex_right_eq`, `Ex_left_eq`); these include all mixed coefficient moments, which determine the law
(`eq_of_moments`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N3_1

/-- Expected tensor entry. -/
def Ex (μ : Measure Self) {a b : ℕ} (r c : Fin a → ℕ) (r' c' : Fin b → ℕ) : ℂ :=
  ∫ f, tensorEntry f r c r' c' ∂μ

/-- Law of the composition of independent factors, outer map first. -/
def Law (μ ν : Measure Self) : Measure Self := (μ.prod ν).map fun p => comp p.1 p.2

lemma le_of_mem_cols {a : ℕ} {c j : Fin a → ℕ} (hj : j ∈ cols c) : j ≤ c := fun i =>
  Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hj i))

lemma mem_cols {a : ℕ} {c j : Fin a → ℕ} (h : j ≤ c) : j ∈ cols c :=
  Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (h i))

/-- Triangularity of `U_F`. -/
lemma tensorEntry_eq_zero (f : Self) {a b : ℕ} {r j : Fin a → ℕ} {r' j' : Fin b → ℕ}
    (h : ¬ (r ≤ j ∧ r' ≤ j')) : tensorEntry f r j r' j' = 0 := by
  unfold tensorEntry
  rcases not_and_or.1 h with h | h
  · simp only [Pi.le_def, not_forall, not_le] at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (powCoeff_of_lt f hi), zero_mul]
  · simp only [Pi.le_def, not_forall, not_le] at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [powCoeff_of_lt f hi]), mul_zero]

lemma Ex_eq_zero (μ : Measure Self) {a b : ℕ} {r j : Fin a → ℕ} {r' j' : Fin b → ℕ}
    (h : ¬ (r ≤ j ∧ r' ≤ j')) : Ex μ r j r' j' = 0 := by
  unfold Ex
  simp only [tensorEntry_eq_zero _ h, integral_zero]

/-- Positive diagonal of `U_F`. -/
lemma tensorEntry_diag (f : Self) {a b : ℕ} (r : Fin a → ℕ) (r' : Fin b → ℕ) :
    ∃ t : ℝ, 0 < t ∧ tensorEntry f r r r' r' = (t : ℂ) := by
  obtain ⟨-, -, -, s, hs, hfs, -⟩ := f.2
  refine ⟨s ^ (∑ i, r i + ∑ i, r' i), by positivity, ?_⟩
  unfold tensorEntry
  simp only [powCoeff_diag, hfs, map_pow, Complex.conj_ofReal, Finset.prod_pow_eq_pow_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, pow_add]

lemma Ex_diag_ne_zero (μ : Measure Self) [IsProbabilityMeasure μ] {a b : ℕ} (r : Fin a → ℕ)
    (r' : Fin b → ℕ) : Ex μ r r r' r' ≠ 0 := by
  have hpos : ∀ f, 0 < (tensorEntry f r r r' r').re := fun f => by
    obtain ⟨t, ht, e⟩ := tensorEntry_diag f r r'
    rw [e, Complex.ofReal_re]
    exact ht
  have he : ∀ f, tensorEntry f r r r' r' = ((tensorEntry f r r r' r').re : ℂ) := fun f => by
    obtain ⟨t, ht, e⟩ := tensorEntry_diag f r r'
    rw [e, Complex.ofReal_re]
  have hI : Integrable (fun f => (tensorEntry f r r r' r').re) μ :=
    Integrable.of_bound
      (Complex.measurable_re.comp (measurable_tensorEntry r r r' r')).aestronglyMeasurable 1
      (ae_of_all _ fun f => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (norm_tensorEntry_le_one f r r r' r'))
  have hint : 0 < ∫ f, (tensorEntry f r r r' r').re ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun f => (hpos f).le) hI,
      Set.eq_univ_of_forall fun f => Function.mem_support.2 (hpos f).ne', measure_univ]
    exact one_pos
  have hEx : Ex μ r r r' r' = ∫ f, ((tensorEntry f r r r' r').re : ℂ) ∂μ :=
    integral_congr_ae (ae_of_all μ he)
  rw [hEx, integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.2 hint.ne'

/-- `E U_{F∘G} = (E U_F)(E U_G)` for the composition law (IG.tex 1166-1168). -/
lemma integral_law (μ ν : Measure Self) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℕ}
    (r c : Fin a → ℕ) (r' c' : Fin b → ℕ) :
    Ex (Law μ ν) r c r' c' = ∑ j ∈ cols c, ∑ j' ∈ cols c', Ex μ r j r' j' * Ex ν j c j' c' := by
  unfold Ex Law
  rw [integral_map measurable_comp.aemeasurable
    (measurable_tensorEntry r c r' c').aestronglyMeasurable]
  exact integral_tensorEntry_comp μ ν r c r' c'

lemma sum_sub_le {a : ℕ} {r j c : Fin a → ℕ} (hrj : r ≤ j) :
    ∑ i, (c i - j i) ≤ ∑ i, (c i - r i) :=
  Finset.sum_le_sum fun k _ => Nat.sub_le_sub_left (hrj k) _

lemma sum_sub_lt {a : ℕ} {r j c : Fin a → ℕ} (hrj : r ≤ j) (hjc : j ≤ c) (hne : j ≠ r) :
    ∑ i, (c i - j i) < ∑ i, (c i - r i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_left (hrj k) _) ⟨i, Finset.mem_univ _, ?_⟩
  have h1 : r i < j i := lt_of_le_of_ne (hrj i) (Ne.symm hi)
  have h2 : j i ≤ c i := hjc i
  show c i - j i < c i - r i
  omega

lemma sum_lt_of_le_of_ne {a : ℕ} {j c : Fin a → ℕ} (hjc : j ≤ c) (hne : j ≠ c) :
    ∑ i, j i < ∑ i, c i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  exact Finset.sum_lt_sum (fun k _ => hjc k) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hjc i) hi⟩

/-- The composition law and the outer factor determine the expected entries of the inner one. -/
theorem Ex_right_eq (μ ν ν' : Measure Self) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (h : Law μ ν = Law μ ν') {a b : ℕ}
    (r c : Fin a → ℕ) (r' c' : Fin b → ℕ) : Ex ν r c r' c' = Ex ν' r c r' c' := by
  suffices H : ∀ n, ∀ (r c : Fin a → ℕ) (r' c' : Fin b → ℕ),
      ∑ i, (c i - r i) + ∑ i, (c' i - r' i) = n → Ex ν r c r' c' = Ex ν' r c r' c' from
    H _ r c r' c' rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r c r' c' hn
  by_cases hrc : r ≤ c ∧ r' ≤ c'
  swap
  · rw [Ex_eq_zero ν hrc, Ex_eq_zero ν' hrc]
  have hr : r ∈ cols c := mem_cols hrc.1
  have hr' : r' ∈ cols c' := mem_cols hrc.2
  have hX : ∀ j ∈ cols c, ∀ j' ∈ cols c', (j, j') ≠ (r, r') →
      Ex μ r j r' j' * (Ex ν j c j' c' - Ex ν' j c j' c') = 0 := by
    intro j hj j' hj' hne
    by_cases hrj : r ≤ j ∧ r' ≤ j'
    · have hlt : ∑ i, (c i - j i) + ∑ i, (c' i - j' i) < n := by
        rw [← hn]
        by_cases hjr : j = r
        · have hj'r : j' ≠ r' := fun e => hne (by rw [hjr, e])
          rw [hjr]
          exact Nat.add_lt_add_left (sum_sub_lt hrj.2 (le_of_mem_cols hj') hj'r) _
        · exact Nat.add_lt_add_of_lt_of_le (sum_sub_lt hrj.1 (le_of_mem_cols hj) hjr)
            (sum_sub_le hrj.2)
      rw [ih _ hlt j c j' c' rfl, sub_self, mul_zero]
    · rw [Ex_eq_zero μ hrj, zero_mul]
  have hsum : ∑ j ∈ cols c, ∑ j' ∈ cols c',
      Ex μ r j r' j' * (Ex ν j c j' c' - Ex ν' j c j' c') = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← integral_law μ ν, ← integral_law μ ν', h, sub_self]
  rw [Finset.sum_eq_single_of_mem r hr (fun j hj hne => Finset.sum_eq_zero fun j' hj' =>
    hX j hj j' hj' fun e => hne (Prod.ext_iff.1 e).1)] at hsum
  rw [Finset.sum_eq_single_of_mem r' hr' (fun j' hj' hne =>
    hX r hr j' hj' fun e => hne (Prod.ext_iff.1 e).2)] at hsum
  exact sub_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left (Ex_diag_ne_zero μ r r'))

/-- The composition law and the inner factor determine the expected entries of the outer one. -/
theorem Ex_left_eq (μ μ' ν : Measure Self) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν] (h : Law μ ν = Law μ' ν) {a b : ℕ}
    (r c : Fin a → ℕ) (r' c' : Fin b → ℕ) : Ex μ r c r' c' = Ex μ' r c r' c' := by
  suffices H : ∀ n, ∀ (r c : Fin a → ℕ) (r' c' : Fin b → ℕ),
      ∑ i, c i + ∑ i, c' i = n → Ex μ r c r' c' = Ex μ' r c r' c' from
    H _ r c r' c' rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r c r' c' hn
  have hc : c ∈ cols c := mem_cols le_rfl
  have hc' : c' ∈ cols c' := mem_cols le_rfl
  have hX : ∀ j ∈ cols c, ∀ j' ∈ cols c', (j, j') ≠ (c, c') →
      (Ex μ r j r' j' - Ex μ' r j r' j') * Ex ν j c j' c' = 0 := by
    intro j hj j' hj' hne
    have hlt : ∑ i, j i + ∑ i, j' i < n := by
      rw [← hn]
      by_cases hjc : j = c
      · have hj'c : j' ≠ c' := fun e => hne (by rw [hjc, e])
        rw [hjc]
        exact Nat.add_lt_add_left (sum_lt_of_le_of_ne (le_of_mem_cols hj') hj'c) _
      · exact Nat.add_lt_add_of_lt_of_le (sum_lt_of_le_of_ne (le_of_mem_cols hj) hjc)
          (Finset.sum_le_sum fun k _ => le_of_mem_cols hj' k)
    rw [ih _ hlt r j r' j' rfl, sub_self, zero_mul]
  have hsum : ∑ j ∈ cols c, ∑ j' ∈ cols c',
      (Ex μ r j r' j' - Ex μ' r j r' j') * Ex ν j c j' c' = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← integral_law μ ν, ← integral_law μ' ν, h, sub_self]
  rw [Finset.sum_eq_single_of_mem c hc (fun j hj hne => Finset.sum_eq_zero fun j' hj' =>
    hX j hj j' hj' fun e => hne (Prod.ext_iff.1 e).1)] at hsum
  rw [Finset.sum_eq_single_of_mem c' hc' (fun j' hj' hne =>
    hX c hc j' hj' fun e => hne (Prod.ext_iff.1 e).2)] at hsum
  exact sub_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_right (Ex_diag_ne_zero ν c c'))

/-- Node 3.1 on the restated subtype: the law of `F ∘ G` and the law of either factor determine
the law of the other (IG.tex 1152-1175). -/
theorem cancel (μ ν μ' ν' : Measure Self) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (h : (μ.prod ν).map (fun fg : Self × Self => fg.1.val ∘ fg.2.val) =
      (μ'.prod ν').map (fun fg : Self × Self => fg.1.val ∘ fg.2.val)) :
    (μ = μ' → ν = ν') ∧ (ν = ν' → μ = μ') := by
  have hL : Law μ ν = Law μ' ν' := comp_law_eq h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    exact eq_of_moments ν ν' fun _ _ c c' => Ex_right_eq μ ν ν' hL _ c _ c'
  · subst e
    exact eq_of_moments μ μ' fun _ _ c c' => Ex_left_eq μ μ' ν hL _ c _ c'

end IGBlueprint.Lib.N3_1
