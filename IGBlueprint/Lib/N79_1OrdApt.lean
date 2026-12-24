import IGBlueprint.Lib.N79_1RulOrdAsm
import IGBlueprint.Lib.N79_1OrdDefs

/-!
# Node 79.1: the two lines are ordered when they land at different points

`OrderedLines` (N79_1OrdDefs) fails for some good cuts: `matched` tests the outer datum only on the receivers, and a jump of the datum
outside them can collect both lines at one point. The part which holds for every marked and separated cut is

`ordered_apart_of (hMeet : MeetStep) (hBase : BaseStep) (hMark : MarkStep) : OrderedApart`:

both lines land, their landing points differ modulo turns, then all conditions of a crossing except the places of landing hold.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Ord

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulOrd

/-- Both lines land, and not at the same point of the annulus. -/
def OrderedApart : Prop := InGood fun p I => ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve,
  I.graphAt p h false A → I.graphAt p h true B → (∀ j : ℤ, value A.finish ≠ deck j (value B.finish)) → I.ordered (A, B)

/-- The two lines land at different points of the annulus. -/
theorem ordered_apart_of (hMeet : MeetStep) (hBase : BaseStep) (hMark : MarkStep) : OrderedApart := by
  intro p hp hL I hI hs
  have hM : 0 < I.modulus := hI.2.2.2.1
  filter_upwards [hMeet p hp hL I hI hs, hBase p hp hL I hI hs, hMark p hp hL I hI hs] with h h3 h4 h5 A B g1 g2 h9
  have hap : (∀ j : ℤ, value A.finish ≠ deck j (value B.finish)) ∧ ∀ j : ℤ, value B.finish ≠ deck j (value A.finish) := by
    refine ⟨h9, fun j e => h9 (-j) ?_⟩
    rw [e, deck_deck, add_neg_cancel, deck_zero]
  have m1 := h5 false _ g1
  have m2 := h5 true _ g2
  have P1 := pair_of (s := false) hp hM hs g1 g2 (h3 false _ _ g1 g2) (h4 false _ _ g1 g2) m1.1 m2.1 m1.2.2 hap.1
  have P2 := pair_of (s := true) hp hM hs g2 g1 (h3 true _ _ g2 g1) (h4 true _ _ g2 g1) m2.1 m1.1 m2.2.2 hap.2
  have one : ∀ (s : Bool) (A : Curve), I.graphAt p h s A → (∀ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ∉ A.openTrace) →
      A.Simple ∧ A.start = I.start s ∧ A.finish ∈ I.oneEdge ∧ A.trace ⊆ closure I.strip ∧ A.firstTime I.oneEdge = 1 ∧
        ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ A.openTrace := fun s A g m => by
    refine ⟨g.1, g.2.1, g.2.2.1, ?_, g.2.2.2.1, m⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, e, hz⟩ := graph_trace hM g ht
    rw [e]
    exact (N79_1Cross.mem_closure_strip I.modulus _).2 ⟨hM, Or.inr hz⟩
  refine ⟨fun s => ?_, m1.2.1 rfl, fun j => ?_⟩
  · cases s
    · exact one false _ g1 m1.1
    · exact one true _ g2 m2.1
  · have e0 : ∀ (i : ℤ) (z : ℂ), deck i z = deck i (deck 0 z) := fun i z => by rw [deck_zero]
    obtain ⟨a1, a2⟩ := P1.shift (j := j) (X := (I.extendedLine A).translate j) (Y := (I.extendedLine B).translate j)
      (funext fun t => e0 j _) (funext fun t => e0 j _)
    obtain ⟨b1, b2⟩ := P2.shift (j := j) (X := (I.extendedLine B).translate j) (Y := (I.extendedLine A).translate (j + 1))
      (funext fun t => e0 j _) (funext fun t => by
        show deck (j + 1) _ = deck j (deck 1 _)
        rw [deck_deck, add_comm]; rfl)
    exact ⟨a1, b1, a2, b2⟩

end IGBlueprint.Lib.N79_1Ord
