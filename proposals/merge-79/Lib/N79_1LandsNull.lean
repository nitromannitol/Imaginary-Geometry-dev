import IGBlueprint.Lib.N79_1DmCross
import IGBlueprint.Lib.N79_1RulLawOff
import IGBlueprint.Lib.N79_1RulHldEnd
import IGBlueprint.Lib.N79_1DkmTop

/-!
# `landsNull` (part of `BadNull`, 79.1): the event that line 1 lands is null measurable

The pair `I.experiment p h` is a measurable version of the two level lines. Almost surely its first entry lands exactly
when line 1 lands: one direction is `held_graph`, the other the uniqueness of the graph.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul MeasureTheory Set Filter

theorem landsNull (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : Good p I) :
    NullMeasurableSet {h | Root79Transport.Lands p I h false} (I.gaussian p) := by
  have hL : I.linesGiven p := IGBlueprint.Lib.N79_1Dkm.linesGiven hp I hI.1 hI.2.1
  have hm : 0 < I.modulus := hI.1.2.2.2.1
  have hE : NullMeasurableSet {h | (held true (I.experiment p h)).finish ∈ I.receive false} (I.gaussian p) :=
    (Law.aemeasurable_line (p := p) (I := I) (second := true) hL).nullMeasurableSet_preimage
      (N1_1.measurable_finish (receiveStep I hI.1 false))
  have graph : ∀ᵐ h ∂I.gaussian p, (held true (I.experiment p h)).finish ∈ I.receive false →
      I.graphAt p h false (held true (I.experiment p h)) :=
    (ae_restrict_iff'₀ hE).1 (N79_1RulHld.held_graph hI.1 hL (second := true) (receiveStep I hI.1 false))
  refine hE.congr (eventuallyEq_set.2 ?_)
  filter_upwards [graph, hL.1.2, hL.2.2.2.2.1] with h h1 h2 h3
  refine ⟨fun hr => ⟨_, h1 hr, hr⟩, ?_⟩
  rintro ⟨G, hG, hr⟩
  rcases h2.1 with hl | ⟨-, hno⟩
  · have hl' : I.graphAt p h false (held true (I.experiment p h)) := hl
    show (held true (I.experiment p h)).finish ∈ I.receive false
    rwa [h3 false _ _ hl' hG]
  · exact absurd hG (hno G)

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.landsNull
