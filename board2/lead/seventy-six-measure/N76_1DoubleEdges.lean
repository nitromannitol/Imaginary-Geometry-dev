import IGBlueprint.Lib.N76_1GaussianEdges

/-! Group all scale/refinement comparisons by their total dyadic level.
This gives one almost-sure finite constant for both indices, as needed
for the simultaneous shrinking-radius bound. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1DoubleEdges

open N76_1GaussianEdges

/-- A common Gaussian edge event over two levels, grouping the finitely
many pairs whose total level is fixed. -/
theorem ae_double_gaussian_edges {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℕ→ℕ→Type*} [∀ n j,Fintype (I n j)] (D : (n j : ℕ)→I n j→Ω→ℝ)
    (hD : ∀ n j i,Measurable (D n j i)) (V : (n j : ℕ)→I n j→ℝ≥0)
    (hlaw : ∀ n j i,P.map (D n j i)=gaussianReal 0 (V n j i)) {C q B : ℝ}
    (hC : 0<C) (hq : 0<q) (hq1 : q<1)
    (hvar : ∀ n j i,(V n j i:ℝ)≤C*(q^4)^(n+j))
    (hcard : ∀ n j,(Fintype.card (I n j):ℝ)≤Real.exp (B*((n:ℝ)+j+1)^2)) :
    ∀ᵐ ω ∂P,∃ M : ℝ,0<M ∧ ∀ n j i,|D n j i ω|≤M*q^(n+j) := by
  let J (l : ℕ) := Σ n : Fin (l+1),I n.val (l-n.val)
  let D' (l : ℕ) (k : J l) := D k.1.val (l-k.1.val) k.2
  let V' (l : ℕ) (k : J l) := V k.1.val (l-k.1.val) k.2
  have he (l : ℕ) (k : Fin (l+1)) : k.val+(l-k.val)=l := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  have hc (l : ℕ) : (Fintype.card (J l):ℝ)≤Real.exp ((B+1)*((l:ℝ)+1)^2) := by
    change (Fintype.card (Σ n : Fin (l+1),I n.val (l-n.val)):ℝ)≤_
    rw [Fintype.card_sigma,Nat.cast_sum]
    have hsum : (∑ n : Fin (l+1),(Fintype.card (I n.val (l-n.val)):ℝ))≤
        ∑ _ : Fin (l+1),Real.exp (B*((l:ℝ)+1)^2) := by
      apply Finset.sum_le_sum
      intro n _
      have h := hcard n.val (l-n.val)
      have he' : (n.val:ℝ)+((l-n.val:ℕ):ℝ)=(l:ℝ) := by exact_mod_cast he l n
      rw [he'] at h
      exact h
    have hb : (l:ℝ)+1≤Real.exp (((l:ℝ)+1)^2) := by
      have hl : (l:ℝ)≤((l:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) l]
      linarith [Real.add_one_le_exp (((l:ℝ)+1)^2)]
    calc
      _ ≤ _ := hsum
      _ = ((l:ℝ)+1)*Real.exp (B*((l:ℝ)+1)^2) := by simp [Finset.sum_const,smul_eq_mul]
      _ ≤ Real.exp (((l:ℝ)+1)^2)*Real.exp (B*((l:ℝ)+1)^2) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have hv (l : ℕ) (k : J l) : (V' l k:ℝ)≤C*(q^4)^l := by
    dsimp [V']
    exact (hvar k.1.val (l-k.1.val) k.2).trans (by rw [he l k.1])
  have hcommon := ae_gaussian_edges (P:=P) D' (fun l k=>hD _ _ _) V' (fun l k=>hlaw _ _ _) hC hq hq1 hv hc
  filter_upwards [hcommon] with ω hω
  obtain ⟨M,hM,hbound⟩ := hω
  refine ⟨M,hM,fun n j i=>?_⟩
  let k : Fin (n+j+1) := ⟨n,Nat.lt_succ_of_le (Nat.le_add_right n j)⟩
  have hh (j' : ℕ) (hj' : n+j-k.val=j') (i' : I n j') : |D n j' i' ω|≤M*q^(n+j) := by
    subst j'
    exact hbound (n+j) (⟨k,i'⟩:J (n+j))
  exact hh j (by simp [k,Nat.add_sub_cancel_left]) i

end IGBlueprint.Lib.N76_1DoubleEdges

#print axioms IGBlueprint.Lib.N76_1DoubleEdges.ae_double_gaussian_edges
