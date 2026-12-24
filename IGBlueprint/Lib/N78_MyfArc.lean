import IGBlueprint.Lib.N78_MxsArc
import IGBlueprint.Lib.N78_MueTxt
import IGBlueprint.Lib.N79_1RulRaiCht

/-!
# Node 78.1, `HeldSideStep`: lines which share no arc

`no_self`: a path of an ordered pair shares no arc with another lift of itself (the other path lies between). `no_other`: the moving path shares no arc with
the two lifts of the held path beside it. `no_bank`: no arc of a path without a segment of the bank lies on the bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myf

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue IGBlueprint.Lib.N78_Mxs
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below below_deck)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (rail)
open IGBlueprint.Lib.N79_1Rul.Rai (copy rail_eq)

variable {I : AnnularCut} {X : DirectedPair} {A B : Curve}

theorem dk0 (f : ℝ → ℂ) : deck 0 ∘ f = f := by funext t; simp [deck]

theorem dk_cont (n : ℤ) : Continuous (deck n) := by unfold deck; fun_prop

theorem dk_inj (n : ℤ) : Function.Injective (deck n) := fun _ _ h => add_right_cancel h

/-- Shifting a point of a lift. -/
theorem dk_mem {m n : ℤ} {f : ℝ → ℂ} {z : ℂ} (h : z ∈ range (deck n ∘ f)) : deck m z ∈ range (deck (m + n) ∘ f) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, by simp only [Function.comp, deck]; push_cast; ring⟩

theorem no_self_pos (hI : I.marked) (o : I.ordered X) (j : Bool) {n : ℤ} (hn : 1 ≤ n) {γ : ℝ → ℂ} {a b : ℝ} (h : a < b) (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (h1 : ∀ ξ ∈ Icc a b, γ ξ ∈ range (ext (pr X j))) (h2 : ∀ ξ ∈ Icc a b, γ ξ ∈ range (deck n ∘ ext (pr X j))) : False := by
  obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
  have pa := R.one.proper
  have pb := R.two.proper
  have dp : ∀ {f : ℝ → ℂ}, ProperLine f → ∀ k : ℤ, ProperLine (deck k ∘ f) := fun hf k => N29_2.properLine_deck hf k
  have b1 := Below.deck pa pb R.low 1
  cases j
  · have h1 : ∀ ξ ∈ Icc a b, γ ξ ∈ range (ext X.1) := h1
    have h2 : ∀ ξ ∈ Icc a b, γ ξ ∈ range (deck n ∘ ext X.1) := h2
    refine no_arc hI o (Or.inl rfl) h hc hi (fun ξ hξ => ?_) fun ξ hξ => by rw [dk0]; exact h1 ξ hξ
    exact N78_Mxs.squeeze pa pb (dp pa n) R.low (R.high.trans (below_deck pa (R.low.trans R.high) hn)) (h1 ξ hξ) (h2 ξ hξ)
  · have h1 : ∀ ξ ∈ Icc a b, γ ξ ∈ range (ext X.2) := h1
    have h2 : ∀ ξ ∈ Icc a b, γ ξ ∈ range (deck n ∘ ext X.2) := h2
    refine no_arc hI o (Or.inr rfl) h hc hi h1 fun ξ hξ => ?_
    exact N78_Mxs.squeeze pb (dp pa 1) (dp pb n) R.high (b1.trans (below_deck pb (R.high.trans b1) hn)) (h1 ξ hξ) (h2 ξ hξ)

/-- **Two lifts of one path share no arc.** -/
theorem no_self (hI : I.marked) (o : I.ordered X) (j : Bool) {n : ℤ} (hn : n ≠ 0) {γ : ℝ → ℂ} {a b : ℝ} (h : a < b) (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (h1 : ∀ ξ ∈ Icc a b, γ ξ ∈ range (ext (pr X j))) (h2 : ∀ ξ ∈ Icc a b, γ ξ ∈ range (deck n ∘ ext (pr X j))) : False := by
  rcases (show 1 ≤ n ∨ 1 ≤ -n by omega) with h' | h'
  · exact no_self_pos hI o j h' h hc hi h1 h2
  · refine no_self_pos hI o j h' (γ := fun ξ => deck (-n) (γ ξ)) h ((dk_cont _).comp_continuousOn hc) (fun x hx y hy e => hi hx hy (dk_inj _ e))
      (fun ξ hξ => ?_) fun ξ hξ => ?_
    · have := dk_mem (m := -n) (h2 ξ hξ)
      rwa [neg_add_cancel, dk0] at this
    · have := dk_mem (m := -n) (n := 0) (f := ext (pr X j)) (by rw [dk0]; exact h1 ξ hξ)
      rwa [add_zero] at this

/-- **The moving path shares no arc with the lifts beside it.** -/
theorem no_other (hI : I.marked) {second : Bool} (o : I.ordered (if second then (A, B) else (B, A))) (e : Side) {γ : ℝ → ℂ} {a b : ℝ} (h : a < b)
    (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) (h1 : ∀ ξ ∈ Icc a b, γ ξ ∈ range (rail I A second e)) (h2 : ∀ ξ ∈ Icc a b, γ ξ ∈ range (ext B)) :
    False := by
  rw [rail_eq] at h1
  cases second
  · have o : I.ordered (B, A) := o
    cases e
    · exact no_arc hI o (Or.inl rfl) h hc hi (fun ξ hξ => by have := h1 ξ hξ; rwa [show copy false .left = 0 from rfl, dk0] at this)
        fun ξ hξ => by rw [dk0]; exact h2 ξ hξ
    · refine no_arc hI o (n := 1) (Or.inr rfl) (γ := fun ξ => deck 1 (γ ξ)) h ((dk_cont _).comp_continuousOn hc)
        (fun x hx y hy e => hi hx hy (dk_inj _ e)) (fun ξ hξ => ?_) fun ξ hξ => ?_
      · have := dk_mem (m := 1) (h1 ξ hξ)
        rwa [show (1 : ℤ) + copy false .right = 0 from rfl, dk0] at this
      · obtain ⟨t, ht⟩ := h2 ξ hξ
        exact ⟨t, by show deck 1 (ext B t) = _; rw [ht]⟩
  · have o : I.ordered (A, B) := o
    refine no_arc hI o (n := copy true e) (by cases e; exacts [Or.inr rfl, Or.inl rfl]) h hc hi h2 h1

/-- **No arc on the bank.** -/
theorem no_bank (hb : NoBank A) {γ : ℝ → ℂ} {a b : ℝ} (h : a < b) (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (h1 : ∀ ξ ∈ Icc a b, (γ ξ).re = 0) (h2 : ∀ ξ ∈ Icc a b, pt (γ ξ) ∈ A.trace) : False := by
  have l1 := left_mem_Icc.2 h.le
  have l2 := right_mem_Icc.2 h.le
  have ne : (γ a).im ≠ (γ b).im := fun e => h.ne (hi l1 l2 (Complex.ext ((h1 a l1).trans (h1 b l2).symm) e))
  have im : uIcc (γ a).im (γ b).im ⊆ (fun ξ => (γ ξ).im) '' Icc a b := by
    have := intermediate_value_uIcc (f := fun ξ => (γ ξ).im) (a := a) (b := b) (by
      rw [uIcc_of_le h.le]; exact Complex.continuous_im.comp_continuousOn hc)
    rwa [uIcc_of_le h.le] at this
  obtain ⟨y, hy, hn⟩ := hb _ _ (min_lt_max.2 ne)
  obtain ⟨ξ, hξ, e⟩ := im (Ioo_subset_Icc_self hy)
  refine hn ?_
  have : γ ξ = (y : ℂ) * Complex.I := Complex.ext (by simp [h1 ξ hξ]) (by simpa using e)
  rw [← this]; exact h2 ξ hξ

end IGBlueprint.Lib.N78_Myf
