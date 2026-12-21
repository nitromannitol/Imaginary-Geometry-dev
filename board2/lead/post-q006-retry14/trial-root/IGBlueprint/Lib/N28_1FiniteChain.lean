import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! Uniform separation of successive Jordan loop closures on a given
compact time interval turns their repeated local continuation into the
finite chain required by the frozen coversFuture predicate. -/

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Classical

namespace IGBlueprint.Lib.N28_1FiniteChain

/-- A successive continuation whose genuine nonterminal steps advance
by a common positive amount must reach a terminal point in finitely
many steps. Every earlier step retains the exact invariant and relation. -/
theorem finite_chain {s T δ : ℝ} (hsT : s≤T) (hδ : 0<δ)
    (Invariant End : ℝ→Prop) (Step : ℝ→ℝ→Prop) (hs : Invariant s)
    (hnext : ∀ x∈Icc s T,Invariant x→¬End x→
      ∃ y∈Icc s T,Invariant y ∧ Step x y ∧ x+δ≤y) :
    ∃ n : ℕ,∃ c : ℕ→ℝ,c 0=s ∧ c n≤T ∧ (∀ i<n,Step (c i) (c (i+1))) ∧
      (∀ i≤n,Invariant (c i)) ∧ End (c n) := by
  classical
  let next (x : ℝ) := if h : x∈Icc s T ∧ Invariant x ∧ ¬End x then (hnext x h.1 h.2.1 h.2.2).choose else x
  have hstep (x : ℝ) (hx : x∈Icc s T) (hi : Invariant x) (he : ¬End x) :
      next x∈Icc s T ∧ Invariant (next x) ∧ Step x (next x) ∧ x+δ≤next x := by
    unfold next
    rw [dif_pos ⟨hx,hi,he⟩]
    exact (hnext x hx hi he).choose_spec
  let c (n : ℕ) := next^[n] s
  have hc0 : c 0=s := rfl
  have hcS (n : ℕ) : c (n+1)=next (c n) := Function.iterate_succ_apply' _ _ _
  have hI (n : ℕ) : c n∈Icc s T ∧ Invariant (c n) := by
    induction n with
    | zero => exact ⟨⟨le_rfl,hsT⟩,hs⟩
    | succ n ih =>
      rw [hcS]
      by_cases he : End (c n)
      · have hh : next (c n)=c n := by simp [next,he]
        rw [hh]
        exact ih
      · have hh := hstep (c n) ih.1 ih.2 he
        exact ⟨hh.1,hh.2.1⟩
  have hEnd : ∃ n,End (c n) := by
    by_contra hno
    push_neg at hno
    have hbound (n : ℕ) : s+(n:ℝ)*δ≤c n := by
      induction n with
      | zero => simp [hc0]
      | succ n ih =>
        have h := (hstep (c n) (hI n).1 (hI n).2 (hno n)).2.2.2
        rw [hcS]
        push_cast
        linarith
    obtain ⟨N,hN⟩ := exists_nat_gt ((T-s)/δ)
    have hmul := (div_lt_iff₀ hδ).1 hN
    linarith [hbound N,(hI N).1.2]
  let n := Nat.find hEnd
  refine ⟨n,c,hc0,(hI n).1.2,?_,fun i _=>(hI i).2,Nat.find_spec hEnd⟩
  intro i hi
  rw [hcS]
  exact (hstep (c i) (hI i).1 (hI i).2 (Nat.find_min hEnd hi)).2.2.1

end IGBlueprint.Lib.N28_1FiniteChain

#print axioms IGBlueprint.Lib.N28_1FiniteChain.finite_chain
