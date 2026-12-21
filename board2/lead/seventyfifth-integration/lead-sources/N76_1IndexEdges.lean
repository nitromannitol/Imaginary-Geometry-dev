import IGBlueprint.Lib.N76_1ScaleExtension

/-! Count the actual finite pairs of comparable analytic indices. The
same-level and next-level nets need only the common quadratic entropy. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N76_1IndexEdges

open N76_1ScaleExtension

variable {X : ℕ→Type*} [∀ n,MetricSpace (X n)] (E : ∀ n j : ℕ,Finset (X n))

/-- Both choices of the second endpoint are admitted indices. -/
theorem rightPoint_mem {A : ∀ n,Set (X n)} (hE : ∀ n j,↑(E n j)⊆A n)
    {n j : ℕ} (p : (E n j) ⊕ (E n (j+1))) : rightPoint E p∈A n := by
  rcases p with p | p
  · exact hE n j p.property
  · exact hE n (j+1) p.property

/-- The number of checked pairs has the same quadratic entropy order. -/
theorem edge_card_bound {C : ℝ} (hC : 0<C)
    (hE : ∀ n j,(E n j).card≤Real.exp (C*((n:ℝ)+j+1)^2))
    (δ : ℕ→ℕ→ℝ) (K : ℝ) (n j : ℕ) :
    (Fintype.card (Edge E δ K n j):ℝ)≤Real.exp ((8*C+1)*((n:ℝ)+j+1)^2) := by
  let L := (n:ℝ)+j+1
  have hL : 1≤L := by dsimp [L];linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) j]
  have h0 : (E n j).card≤Real.exp (4*C*L^2) := (hE n j).trans (Real.exp_le_exp.2 (by dsimp [L];nlinarith [mul_nonneg hC.le (sq_nonneg ((n:ℝ)+j+1))]))
  have h1 : (E n (j+1)).card≤Real.exp (4*C*L^2) := by
    apply (hE n (j+1)).trans (Real.exp_le_exp.2 ?_)
    push_cast
    rw [show (n:ℝ)+((j:ℝ)+1)+1=L+1 by dsimp [L];ring]
    have h := pow_le_pow_left₀ (show 0≤L+1 by linarith) (show L+1≤2*L by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left h hC.le]
  have hcard := Fintype.card_subtype_le (fun p : (E n j)×((E n j)⊕(E n (j+1)))=>dist p.1.val (rightPoint E p.2)≤K*δ n j)
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_coe] at hcard
  refine (Nat.cast_le.2 hcard).trans ?_
  push_cast
  calc
    _ ≤ Real.exp (4*C*L^2)*(2*Real.exp (4*C*L^2)) := by
      apply mul_le_mul h0 (by linarith) (by positivity) (by positivity)
    _ = 2*Real.exp (8*C*L^2) := by rw [←mul_assoc,mul_comm (Real.exp (4*C*L^2)) 2,mul_assoc,←Real.exp_add];ring_nf
    _ ≤ Real.exp (L^2)*Real.exp (8*C*L^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Real.add_one_le_exp (L^2),show 1≤L^2 by nlinarith]
    _ = _ := by rw [←Real.exp_add];congr 1;dsimp [L];ring

end IGBlueprint.Lib.N76_1IndexEdges

#print axioms IGBlueprint.Lib.N76_1IndexEdges.rightPoint_mem
#print axioms IGBlueprint.Lib.N76_1IndexEdges.edge_card_bound
