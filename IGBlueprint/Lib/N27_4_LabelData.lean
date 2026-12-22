import IGBlueprint.Lib.N27_4_LabelSplit
import IGBlueprint.Lib.N27_4_LabelLaw
import IGBlueprint.Lib.N25_3ForwardMain

/-!
# Node 27.4: the field given two slits

For two slits with local means, the field given both windows and the common mean is a Gaussian free field
on the intersection with that mean. A local mean gives containment by the forward direction of node 25.3 for proper backgrounds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem labelled_data {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    (hb : (Background.proper hWin m).valid) (hP : P = (Background.proper hWin m).law)
    {A B : HField → Window} (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ h, A h ≤ hWin) (hb' : ∀ h, B h ≤ hWin)
    (hne : ∀ᵐ h ∂P, (points hWin \ points (A h)).Nonempty)
    (hLA : LocalExperiment (Background.proper hWin m) P id A)
    (hLB : LocalExperiment (Background.proper hWin m) P id B) :
    ∃ M : HField → HField, Measurable M ∧
      SplitMean (Background.proper hWin m) P
        (readSigma P (fun h => ((A h, B h), M h))) id (fun h => A h ⊓ B h) M ∧
      ∀ᵐ h ∂P, let U := A h ⊓ B h
               let R := fun x => ((A x, B x), M x)
               Harmonic (points U) (hvalue (M h)) ∧
                 (condDistrib id R P (R h)).map (restrictField U) = gffLaw U (hvalue (M h)) := by
  have hall : ∀ {C : HField → Window}, (∀ h, C h ≤ hWin) →
      ∀ᵐ h ∂P, (Background.proper hWin m).allowed (C h) := fun hC =>
    ae_of_all _ fun h => ⟨hC h, fun ht => absurd ht hWin_ne_top⟩
  have hcont : ∀ C : HField → Window, AEMeasurable C P →
      (∀ᵐ h ∂P, (Background.proper hWin m).allowed (C h)) →
      LocalExperiment (Background.proper hWin m) P id C →
      Containment (Background.proper hWin m) P id C := fun C hC hal hL => by
    rcases hb with ⟨hG, ht, hm, hg⟩ | ⟨ht, -, -⟩
    · exact N25_3.containment_of_localExperiment_proper _ P id hG ht hm hg
        ⟨aemeasurable_id, Measure.map_id.trans hP⟩ C hC hal hL
    · exact absurd ht hWin_ne_top
  obtain ⟨M, hM, hs⟩ := split_labelled_pair hb hP hA hB ha hne
    (hcont A hA.aemeasurable (hall ha) hLA) (hcont B hB.aemeasurable (hall hb') hLB)
  exact ⟨M, hM, hs, labelled_law hA hB hM ha hs⟩

end IGBlueprint.Lib.N27_4
