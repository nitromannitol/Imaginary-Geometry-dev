import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Finite occupied-cell representatives for a family of bounded scalar
coordinates. The representatives lie inside the given family. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped Classical

namespace IGBlueprint.Lib.N76_1FiniteMesh

/-- A shifted floor code on the bounded interval `[-B,B]`, with
mesh `1/L` and exactly `2*B*L+1` possible values. -/
def code (B L : ℕ) (x : ℝ) (hx : |x|≤B) : Fin (2*B*L+1) :=
  ⟨⌊(x+B)*L⌋₊,by
    have hu : (x+(B:ℝ))*(L:ℝ)≤((2*B*L:ℕ):ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hx).2]) (Nat.cast_nonneg _)
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le hu)⟩

theorem close_of_code_eq (B L : ℕ) (hL : 0<L) {x y : ℝ}
    (hx : |x|≤B) (hy : |y|≤B) (h : code B L x hx=code B L y hy) : |x-y|≤1/(L:ℝ) := by
  have he := congrArg Fin.val h
  change ⌊(x+(B:ℝ))*(L:ℝ)⌋₊=⌊(y+(B:ℝ))*(L:ℝ)⌋₊ at he
  have hhx : 0≤(x+(B:ℝ))*(L:ℝ) := mul_nonneg (by linarith [(abs_le.1 hx).1]) (Nat.cast_nonneg _)
  have hhy : 0≤(y+(B:ℝ))*(L:ℝ) := mul_nonneg (by linarith [(abs_le.1 hy).1]) (Nat.cast_nonneg _)
  have hxl := Nat.floor_le hhx
  have hxu := Nat.lt_floor_add_one ((x+(B:ℝ))*(L:ℝ))
  have hyl := Nat.floor_le hhy
  have hyu := Nat.lt_floor_add_one ((y+(B:ℝ))*(L:ℝ))
  rw [he] at hxl hxu
  have hL' : 0<(L:ℝ) := by exact_mod_cast hL
  apply (le_div_iff₀ hL').2
  rw [←abs_of_nonneg hL'.le,←abs_mul]
  exact abs_le.2 ⟨by linarith,by linarith⟩

/-- One member of each occupied cell covers the whole family in all
coordinates, with the full finite-grid cardinal bound. -/
theorem exists_representatives {A I : Type*} [Fintype I] (B L : ℕ) (hL : 0<L)
    (v : A→I→ℝ) (hv : ∀ x i,|v x i|≤B) :
    ∃ N : Finset A, N.card≤(2*B*L+1)^Fintype.card I ∧
      ∀ x : A,∃ y∈N,∀ i,|v x i-v y i|≤1/(L:ℝ) := by
  classical
  let C := I→Fin (2*B*L+1)
  let c : A→C := fun x i=>code B L (v x i) (hv x i)
  let S : Finset C := Finset.univ.filter (fun k=>k∈range c)
  have hS (k : S) : ∃ x,c x=k.val := (Finset.mem_filter.1 k.property).2
  let f : S→A := fun k=>Classical.choose (hS k)
  have hf (k : S) : c (f k)=k.val := Classical.choose_spec (hS k)
  let N : Finset A := Finset.univ.image f
  refine ⟨N,?_,fun x=>?_⟩
  · calc
      _ ≤ Fintype.card S := Finset.card_image_le
      _ = S.card := Fintype.card_coe S
      _ ≤ Fintype.card C := by simpa [S] using Finset.card_filter_le (Finset.univ : Finset C) (fun k=>k∈range c)
      _ = _ := by simp [C]
  · let k : S := ⟨c x,Finset.mem_filter.2 ⟨Finset.mem_univ _,mem_range_self x⟩⟩
    refine ⟨f k,Finset.mem_image.2 ⟨k,Finset.mem_univ _,rfl⟩,fun i=>?_⟩
    exact close_of_code_eq B L hL (hv x i) (hv (f k) i) (congrFun (hf k).symm i)

end IGBlueprint.Lib.N76_1FiniteMesh

#print axioms IGBlueprint.Lib.N76_1FiniteMesh.code
#print axioms IGBlueprint.Lib.N76_1FiniteMesh.close_of_code_eq
#print axioms IGBlueprint.Lib.N76_1FiniteMesh.exists_representatives
