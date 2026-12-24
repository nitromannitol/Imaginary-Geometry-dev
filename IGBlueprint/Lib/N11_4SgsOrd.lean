import IGBlueprint.Lib.N14_4FinStkWkc
import IGBlueprint.Lib.N14_4FinExKer

/-!
# Node 11.4, `GoodStepW`: a walk beside the middle, as an ordered pair

`shield_iff`: a simple chord lies in the closed pocket on the side `s` of a middle and off its interior exactly when the two are an ordered pair.
`meas_pair`: so this is a Borel condition on both curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sgs

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N14_4FinPr
open IGBlueprint.Lib.N7_3Fin (Side1 Walk)

variable {u v x c : Curve} {s : Side}

/-- A curve in the closed pocket right of a left curve is right of it. -/
theorem ordered_of (hu : Lft u) (hv : halfChord v) (hs : v.Simple) (hd : Disjoint u.openTrace v.openTrace)
    (h : v.trace ⊆ closure (onSphere (incident u Side.right.sign).dom)) : OrderedPair u v := by
  have B := btw_right hu
  have P := pull_of B.emb B.zero hv hs (h.trans (closure_right hu))
  have hR : Rgt (N14_4FinPr.rd (betweenChart u (alongRay .right)) v) := by
    refine ⟨P.chord, P.simple, disjoint_left.2 fun p hp hr => ?_⟩
    have h1 : betweenChart u (alongRay .right) p ∈ v.openTrace := by rw [← P.opn]; exact ⟨p, hp, rfl⟩
    have h2 : betweenChart u (alongRay .right) p ∈ u.openTrace := by rw [← B.left]; exact ⟨p, hr, rfl⟩
    exact disjoint_left.1 hd h2 h1
  have := N14_4FinEx.push_one hu B hR
  rwa [P.back] at this

theorem lft_middle (hx : Middle x) : Lft x := by
  refine ⟨hx.1, hx.2.1, disjoint_left.2 fun p hp hr => ?_⟩
  obtain ⟨z, -, rfl⟩ := hr
  exact N7_3Fin.realPt_not_half z (hx.2.2 hp)

/-- The pair of a middle and a curve beside it, from left to right. -/
def Pair (s : Side) (x c : Curve) : Prop := if s = .right then OrderedPair x c else OrderedPair c x

theorem shield_iff (hx : Middle x) : Shield s x c ↔ Pair s x c := by
  unfold Pair
  have hop : ∀ {c : Curve}, Disjoint c.trace x.openTrace → Disjoint c.openTrace x.openTrace :=
    fun h => h.mono_left (N14_1.openTrace_subset_trace _)
  cases s
  · rw [ite_eq_right (by decide)]
    constructor
    · intro h
      have hw := h.walk hx
      have hc : Lft c := ⟨h.chord, h.simple, hw.off.mono_left (N14_1.openTrace_subset_trace _)⟩
      refine ordered_of hc hx.1 hx.2.1 (hop h.disj) ((?_ : x.trace ⊆ _).trans (h.far hx (side_right hc)))
      have S := middle_side1 hx .left
      rw [S1.closure_dom S, ← N10_7Fin.side_image S]
      exact image_mono (rim_sub _)
    · intro h
      exact ⟨h.1.1, h.1.2.2.1, N14_4FinStk.disj_open h.1.1 hx h.2.1, left_closure h hx⟩
  · rw [ite_eq_left rfl]
    constructor
    · exact fun h => ordered_of (lft_middle hx) h.chord h.simple (hop h.disj).symm h.sub
    · intro h
      exact ⟨h.1.2.1, h.1.2.2.2.1, N14_4FinStk.disj_open h.1.2.1 hx h.2.1.symm, N14_4FinEx.right_closure h hx⟩

theorem meas_pair (s : Side) : MeasurableSet {z : Curve × Curve | Pair s z.1 z.2} := by
  unfold Pair
  cases s
  · simp only [reduceCtorEq, ite_false]
    exact (measurable_snd.prodMk measurable_fst) N14_4FinEx.measurableSet_ordered
  · simp only [ite_true]
    exact N14_4FinEx.measurableSet_ordered

end IGBlueprint.Lib.N11_4Sgs

end
