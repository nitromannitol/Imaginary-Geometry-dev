import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false
noncomputable section

open Set Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Choose nested extensions with scores approaching the supremum
available above each current extension. Any upper bound of the
resulting chain has score at most the supremum of the scores attained
along the chain. -/
theorem exists_maximal_score_chain {α : Type*} [Preorder α] (score : α → ℝ)
    (hbounded : BddAbove (Set.range score)) (x₀ : α) :
    ∃ f : ℕ → α, f 0=x₀ ∧ Monotone f ∧
      ∀ y : α, (∀ n, f n≤y) → score y≤sSup (Set.range (score ∘ f)) := by
  have hb (x : α) : BddAbove (score '' Ici x) :=
    hbounded.mono (image_subset_range _ _)
  have hn (x : α) : (score '' Ici x).Nonempty := ⟨score x,⟨x,le_rfl,rfl⟩⟩
  have he (x : α) (n : ℕ) :
      ∃ y ≥ x, sSup (score '' Ici x)-1/((n:ℝ)+1)<score y := by
    have hpos : 0 < (1:ℝ)/((n:ℝ)+1) := by positivity
    obtain ⟨v,hv,hlt⟩ := exists_lt_of_lt_csSup (hn x) (sub_lt_self _ hpos)
    obtain ⟨y,hy,rfl⟩ := hv
    exact ⟨y,hy,hlt⟩
  choose next hnext hscore using he
  let f : ℕ → α := Nat.rec x₀ (fun n x => next x n)
  have hf₀ : f 0=x₀ := rfl
  have hfstep (n : ℕ) : f n≤f (n+1) := hnext (f n) n
  have hf : Monotone f := monotone_nat_of_le_succ hfstep
  have hfb : BddAbove (Set.range (score ∘ f)) := hbounded.mono (range_comp_subset_range _ _)
  refine ⟨f,hf₀,hf,fun y hy => ?_⟩
  by_contra hn'
  have hd : 0 < score y-sSup (Set.range (score ∘ f)) := sub_pos.2 (lt_of_not_ge hn')
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  have h₁ : score y≤sSup (score '' Ici (f n)) :=
    le_csSup (hb (f n)) ⟨y,hy n,rfl⟩
  have h₂ : sSup (score '' Ici (f n))-1/((n:ℝ)+1)<score (f (n+1)) := hscore (f n) n
  have h₃ : score (f (n+1))≤sSup (Set.range (score ∘ f)) :=
    le_csSup hfb ⟨n+1,rfl⟩
  linarith

end IGBlueprint.Lib.N21_1Pair
