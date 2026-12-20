import IGBlueprint.Lib.N21_3CenterCrossRate
import IGBlueprint.Lib.SemimartExit

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

def jointNoise (c : ℝ) (e : PlaneRay) (u : ℝ) (i : Option (Fin 2)) : ℝ :=
  i.elim 1 (fun j=>centerCrossDens (![Real.cos,Real.sin] j) c e u)

theorem pairDens_rank_one (c : ℝ) (e : PlaneRay) (u : ℝ) (i j : Fin 2) :
    pairDens c e i j u = jointNoise c e u (some i)*jointNoise c e u (some j) := by
  fin_cases i <;> fin_cases j <;> simp [pairDens,modeDens,crossDens,jointNoise,centerCrossDens] <;> ring

theorem jointDens_rank_one (c : ℝ) (e : PlaneRay) (u : ℝ) (i j : Option (Fin 2)) :
    (match i,j with
      | none,none=>1
      | none,some j=>centerCrossDens (![Real.cos,Real.sin] j) c e u
      | some i,none=>centerCrossDens (![Real.cos,Real.sin] i) c e u
      | some i,some j=>pairDens c e i j u) = jointNoise c e u i*jointNoise c e u j := by
  cases i <;> cases j <;> simp [jointNoise]
  exact pairDens_rank_one c e u _ _

theorem rank_one_psd {ι : Type} [Fintype ι] (b v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, (b i*b j)*(v i*v j) := by
  have he : (∑ i, ∑ j, (b i*b j)*(v i*v j)) = (∑ i,b i*v i)^2 := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  positivity

end IGBlueprint.Lib.N21_3
