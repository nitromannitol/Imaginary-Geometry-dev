import IGBlueprint.Lib.N4_1GroupTransport
import Mathlib.Tactic.Linarith

/-! A sum bound uniform in the choice of marks which are still visible. -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace IGBlueprint.Lib.N4_1

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aligned_bank_bound (S : Finset ℝ) (g h : ℝ → ℝ)
    (X r P : ι → ℝ) (Y s Q : κ → ℝ) (p q : ℝ → ℝ)
    (hg : Set.InjOn g (S : Set ℝ)) (hh : Set.InjOn h (S : Set ℝ))
    (hm : ∀ x ∈ S, (∑ i ∈ univ.filter (fun i => X i = g x), r i) =
      (∑ i ∈ univ.filter (fun i => Y i = h x), s i))
    (hp : ∀ x ∈ S, ∀ i, X i = g x → P i = p x)
    (hq : ∀ x ∈ S, ∀ i, Y i = h x → Q i = q x)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ x ∈ S, |p x - q x| ≤ D)
    (hu : ∀ i, X i ∉ S.image g → |P i| ≤ D)
    (hv : ∀ i, Y i ∉ S.image h → |Q i| ≤ D) :
    |(∑ i, r i * P i) - ∑ i, s i * Q i| ≤
      (2 * (∑ i, |r i|) + ∑ i, |s i|) * D := by
  have hmass : (∑ x ∈ S, |∑ i ∈ univ.filter (fun i => X i = g x), r i|) ≤ ∑ i, |r i| := by
    refine (sum_le_sum (fun x _ => abs_sum_le_sum_abs r _)).trans ?_
    rw [← sum_image hg (f := fun y => ∑ i ∈ univ.filter (fun i => X i = y), |r i|),
      sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => abs_nonneg _)
  have ha := (shared_group_bound S g h X r P Y s Q p q hg hh hm hp hq hb).trans
    (mul_le_mul_of_nonneg_right hmass hD)
  have hl := remaining_group_bound S g X r P hD hu
  have hr := remaining_group_bound S h Y s Q hD hv
  conv_lhs =>
    rw [← sum_filter_add_sum_filter_not univ (fun i => X i ∈ S.image g) (fun i => r i * P i),
      ← sum_filter_add_sum_filter_not univ (fun i => Y i ∈ S.image h) (fun i => s i * Q i)]
  rw [abs_le] at ha hl hr ⊢
  constructor <;> linarith

end IGBlueprint.Lib.N4_1
