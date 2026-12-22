import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-! Keep the original labels when transporting the force groups.
Different labels may have the same current position. Only the map
from the common labels to their initial positions must be injective. -/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace IGBlueprint.Lib.N4_1

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sum_by_initial_group (S : Finset ℝ) (g : ℝ → ℝ) (X r P : ι → ℝ)
    (p : ℝ → ℝ) (hi : Set.InjOn g (S : Set ℝ))
    (hp : ∀ x ∈ S, ∀ i, X i = g x → P i = p x) :
    (∑ i ∈ univ.filter (fun i => X i ∈ S.image g), r i * P i) =
      ∑ x ∈ S, (∑ i ∈ univ.filter (fun i => X i = g x), r i) * p x := by
  rw [← sum_fiberwise_eq_sum_filter univ (S.image g) X (fun i => r i * P i),sum_image hi]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => congrArg (r i * ·) (hp x hx i (mem_filter.mp hi).2)

theorem shared_group_bound (S : Finset ℝ) (g h : ℝ → ℝ)
    (X r P : ι → ℝ) (Y s Q : κ → ℝ) (p q : ℝ → ℝ)
    (hg : Set.InjOn g (S : Set ℝ)) (hh : Set.InjOn h (S : Set ℝ))
    (hm : ∀ x ∈ S, (∑ i ∈ univ.filter (fun i => X i = g x), r i) =
      (∑ i ∈ univ.filter (fun i => Y i = h x), s i))
    (hp : ∀ x ∈ S, ∀ i, X i = g x → P i = p x)
    (hq : ∀ x ∈ S, ∀ i, Y i = h x → Q i = q x)
    {D : ℝ} (hb : ∀ x ∈ S, |p x - q x| ≤ D) :
    |(∑ i ∈ univ.filter (fun i => X i ∈ S.image g), r i * P i) -
      (∑ i ∈ univ.filter (fun i => Y i ∈ S.image h), s i * Q i)| ≤
      (∑ x ∈ S, |∑ i ∈ univ.filter (fun i => X i = g x), r i|) * D := by
  rw [sum_by_initial_group S g X r P p hg hp,sum_by_initial_group S h Y s Q q hh hq,
    ← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [← hm x hx,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)

theorem remaining_group_bound (S : Finset ℝ) (g : ℝ → ℝ) (X r P : ι → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ i, X i ∉ S.image g → |P i| ≤ D) :
    |∑ i ∈ univ.filter (fun i => X i ∉ S.image g), r i * P i| ≤ (∑ i, |r i|) * D := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i => |r i| * D) ?_).trans ?_)
  · intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i (mem_filter.mp hi).2) (abs_nonneg _)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      mul_nonneg (abs_nonneg _) hD)

end IGBlueprint.Lib.N4_1
