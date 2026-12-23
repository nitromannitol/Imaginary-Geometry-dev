import IGBlueprint.Lib.N79_1RulHldDet
import IGBlueprint.Lib.N42_1FinOrder

/-!
# Step 1b of 79.1: `HoldStep` from two almost sure properties of the held line

`CopyStep`: the held line does not cross its next copy. `SkipStep`: it misses the forbidden part of the left edge.
`holdStep_of : CopyStep → SkipStep → HoldStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1RulHld

open IGBlueprint N79_1Rul

/-- **Open.** The held line lies below its next copy: they may touch, but they do not cross. -/
def CopyStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, let a := I.extendedLine (held second (I.experiment p h))
  a.lower (a.translate 1)

/-- **Open.** The first line meets the left edge between the heights `force - 2π` and `force` only at its start. The second line meets it
only between `driver` and `driver + 2π`, as far as the neighbouring intervals are concerned. -/
def SkipStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, ∀ y ∈ forbidden I second,
  pt ((y : ℂ) * Complex.I) ∉ (held second (I.experiment p h)).trace

/-- Almost surely, if the held line lands, it is a line of the field. -/
theorem held_graph {p : PairParameters} {I : AnnularCut} (hI : I.marked) (hL : I.linesGiven p) {second : Bool}
    (hB : MeasurableSet (I.receive (!second))) :
    ∀ᵐ h ∂onHeld p I second, I.graphAt p h (!second) (held second (I.experiment p h)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hA, hg⟩ := hL.1
  have hF : AEMeasurable (fun h => (held second (I.experiment p h)).finish) (I.gaussian p) := by
    have h1 : Measurable fun x : DirectedPair => (held second x).finish := by
      cases second
      · exact N1_1.measurable_finish.comp measurable_snd
      · exact N1_1.measurable_finish.comp measurable_fst
    exact h1.comp_aemeasurable hA
  have key : ∀ (s : Bool) (h : Fld I.window) (A : Curve), I.lineOrConst p h s A → A.finish ∈ I.receive s → I.graphAt p h s A := by
    rintro s h A (hl | ⟨rfl, -⟩) hr
    · exact hl
    · rw [N42_1Fin.finish_const] at hr
      exact absurd hr.1 (left_off_edge hm _)
  have hmem : ∀ᵐ h ∂onHeld p I second, (held second (I.experiment p h)).finish ∈ I.receive (!second) :=
    (ae_restrict_iff'₀ (hF.nullMeasurableSet_preimage hB)).2 (Eventually.of_forall fun h hh => hh)
  filter_upwards [ae_restrict_of_ae hg, hmem] with h h1 h2
  cases second
  · exact key true h _ h1.2 h2
  · exact key false h _ h1.1 h2

/-- **`HoldStep` from the two properties.** -/
theorem holdStep_of (hC : CopyStep) (hS : SkipStep) : HoldStep := by
  intro p hp hL I hI hs hm second
  filter_upwards [held_graph hI (hL I hI hs) (receiveStep I hI _), hC p hp hL I hI hs hm second, hS p hp hL I hI hs hm second]
    with h h1 h2 h3
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h1
  exact hold_of_tame hI.2.2.2.1 hs a1 a2 a3 a4 a5 ⟨h2, h3⟩

end IGBlueprint.Lib.N79_1RulHld
