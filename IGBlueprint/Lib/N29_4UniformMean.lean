import IGBlueprint.Lib.N29_4UniformArg

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- Sum of absolute force weights, counted with multiplicity. -/
def absTotal (w : Word) (s : Side) : ℝ :=
  ∑ i : Fin (w.atSide s).length, |((w.atSide s).get i).2|

theorem absTotal_nonneg (w : Word) (s : Side) : 0 ≤ absTotal w s :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The rescaled contribution of the marks on one side is uniformly bounded. -/
theorem uniform_weightedArgs {a : HalfPath} (ha : a.valid) (t : ℝ≥0) (w : Word) (s : Side)
    {R B r : ℝ} (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    (hB : ∀ i : Fin (w.atSide s).length, |a.mark s ((w.atSide s).get i).1 t| ≤ B)
    (hr : 8*R+4*B+2 < r) :
    |r*(a.weightedArgs w s t (a.g t (r*I))-tot w s*(π/2))| ≤
      absTotal w s*(8*R^2+2*B) := by
  classical
  let l := w.atSide s
  have he : r*(a.weightedArgs w s t (a.g t (r*I))-tot w s*(π/2)) =
      ∑ i : Fin l.length, (l.get i).2*(r*((a.g t (r*I)-a.mark s (l.get i).1 t).arg-π/2)) := by
    unfold HalfPath.weightedArgs tot
    dsimp [l]
    simp only [Finset.sum_mul,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  calc
    |∑ i : Fin l.length, (l.get i).2*(r*((a.g t (r*I)-a.mark s (l.get i).1 t).arg-π/2))| ≤
      ∑ i : Fin l.length, |(l.get i).2*(r*((a.g t (r*I)-a.mark s (l.get i).1 t).arg-π/2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin l.length, |(l.get i).2| *(8*R^2+2*B) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (uniform_high_mark_arg ha t hR hK (hB i) hr) (abs_nonneg _)
    _ = absTotal w s*(8*R^2+2*B) := by rw [absTotal,Finset.sum_mul]

/-- The rescaled high force mean, centered by its limiting height, has a
uniform bound when the physical hull, current marks and height shift are bounded. -/
theorem uniform_force_mean {a : HalfPath} (ha : a.valid) (t : ℝ≥0) (q : ℝ) (w : Word)
    (b W e : ℝ) {R B r E : ℝ} (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    (hW : |W| ≤ B) (hL : |a.edge .left t| ≤ B) (hRt : |a.edge .right t| ≤ B)
    (hB : ∀ s (i : Fin (w.atSide s).length), |a.mark s ((w.atSide s).get i).1 t| ≤ B)
    (he : |e| ≤ E) (hr : 8*R+4*B+2 < r) :
    |r*(a.forceMean q w b t W e (r*I)-
      (b-(Real.sqrt q)⁻¹*(2+tot w .left+tot w .right)*(π/2)))| ≤
      |(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*(8*R^2+2*B)+
        |chi q| *(32*R^2) := by
  have hB0 := (abs_nonneg _).trans hW
  have hr0 : 0 < r := by linarith
  let y := a.g t (r*I)
  let C := 8*R^2+2*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hw := uniform_high_mark_arg ha t hR hK hW hr
  have hl := uniform_weightedArgs ha t w .left hR hK (hB .left) hr
  have hh := uniform_weightedArgs ha t w .right hR hK (hB .right) hr
  have hL' := uniform_high_mark_arg ha t hR hK hL hr
  have hR' := uniform_high_mark_arg ha t hR hK hRt hr
  have hd := uniform_high_arg_decay ha t hR hK (show 8*R < r by linarith)
  have hd' : |r*a.argDeriv t (r*I)| ≤ 32*R^2 := by
    rw [abs_mul,abs_of_pos hr0]
    calc
      r*|a.argDeriv t (r*I)| ≤ r*(32*R^2/r^2) := mul_le_mul_of_nonneg_left hd hr0.le
      _ = 32*R^2/r := by field_simp
      _ ≤ 32*R^2 := div_le_self (by positivity) (by linarith)
  let A := 2*(r*((y-W).arg-π/2))
  let L := r*(a.weightedArgs w .left t y-tot w .left*(π/2))
  let U := r*(a.weightedArgs w .right t y-tot w .right*(π/2))
  let D := r*((y-a.edge .right t).arg-π/2)-r*((y-a.edge .left t).arg-π/2)
  have hA : |A| ≤ 2*C := by
    dsimp [A,C,y]
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  have hD : |D| ≤ 2*C := by
    dsimp [D]
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add hR' hL').trans_eq (by dsimp [C]; ring)
  have hsum : |A+L+U+e*D| ≤ (2+absTotal w .left+absTotal w .right+2*E)*C := by
    calc
      |A+L+U+e*D| ≤ |A| +|L| +|U| +|e*D| :=
        calc
          |A+L+U+e*D| ≤ |A+L+U|+|e*D| := abs_add_le _ _
          _ ≤ |A+L|+|U|+|e*D| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ 2*C+absTotal w .left*C+absTotal w .right*C+E*(2*C) := by
        have hED : |e*D| ≤ E*(2*C) := by
          rw [abs_mul]
          exact mul_le_mul he hD (abs_nonneg _) ((abs_nonneg _).trans he)
        exact add_le_add (add_le_add (add_le_add hA hl) hh) hED
      _ = _ := by ring
  have hEq : r*(a.forceMean q w b t W e (r*I)-
      (b-(Real.sqrt q)⁻¹*(2+tot w .left+tot w .right)*(π/2))) =
      -(Real.sqrt q)⁻¹*(A+L+U+e*D)-chi q*(r*a.argDeriv t (r*I)) := by
    dsimp [HalfPath.forceMean,A,L,U,D,y]
    ring
  rw [hEq]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_mul,abs_neg]
  exact (add_le_add (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)) (mul_le_mul_of_nonneg_left hd' (abs_nonneg _))).trans_eq (by dsimp [C]; ring)

end IGBlueprint.Lib.N29_4
