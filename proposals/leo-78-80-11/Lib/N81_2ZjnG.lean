import IGBlueprint.Lib.N81_2Zjn
import IGBlueprint.Lib.N78_1FinWrd
import IGBlueprint.Lib.N78_TipSingle

/-!
# The last join in the words of 78.1, and 78.1 itself

`E3.ExperimentsEndWell` is the statement which the other group proves; `Root812.ExperimentsEndWell` has the same words. `node78_1`: the frozen text of
78.1, at the level 0, from the same three texts, since 77.1 then gives the single tips at the level 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_2Zjn

open IGBlueprint

/-- The two copies of `ExperimentsEndWell` have the same words. -/
theorem experiments_same : E3.ExperimentsEndWell = Root812.ExperimentsEndWell := rfl

/-- The text of node 78.1. -/
def Stm78_1 : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (_ : p.good) (_ : OrderedResampling p P),
    ∃ N : ℕ,
      (∃ s t : ℚ, s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 s t}) ∧
      ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 s t
      let J := P.restrict {x | singleEnds x.1 s t}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n) ∧ ∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D) ∧
        ∀ᵐ z ∂J.map F, ∃ n, 0 < L n z {x | x.test = true}

/-- 78.1 at the level 0 from the generic form and 77.1 (as in `n78_1_of_two` of the other group). -/
theorem node78_1_of (h771 : Stm77_1) (h781 : E3.ExperimentsEndWell) : Stm78_1 := by
  intro p P hp hP
  have hu : E3.SingleTips P 0 := ae_all_iff.2 fun r => N78_TipSingle.ae_singleTip hp hP h771 (0 + (r : ℝ))
  obtain ⟨N, hex, h⟩ := h781 p P hp hP 0 hu
  refine ⟨N, ?_, fun s t hs ht => ?_⟩
  · obtain ⟨s, t, hs, ht, hpos⟩ := hex
    exact ⟨s, t, hs, ht, by simpa only [zero_add] using hpos⟩
  · have h' := h s t hs ht
    simp only [zero_add] at h' ⊢
    obtain ⟨R, L, hR, hpos⟩ := h'
    exact ⟨R, L, fun n => ⟨(hR n).1, (hR n).2.1, (hR n).2.2.1, (hR n).2.2.2.1⟩, hpos⟩

/-- **Node 78.1** from 79.1, 80.1 and the generic form. -/
theorem node78_1 (h791 : T791) (h801 : T801) (h781 : E3.ExperimentsEndWell) : Stm78_1 :=
  node78_1_of (node77_1 h791 h801 h781) h781

/-- **Everything** from the four open texts, in the words of the group which proves them. -/
theorem allNodes_of_open (hf : N79_1Dkf.RemainderFullStep true) (h78 : N79_1Dkf.N78_2) (h801 : T801) (h781 : E3.ExperimentsEndWell) :
    T791 ∧ N80_2Fin.Stm80_2 ∧ N80_3Fin.Nod.Stm80_3 ∧ Stm80_4 ∧ Stm80_5 ∧ N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧
      Stm77_1 ∧ Stm78_1 :=
  have h791 := node79_1 hf h78
  have ⟨a, b, c, d, e, f, g, i⟩ := allNodes h791 h801 h781
  ⟨h791, a, b, c, d, e, f, g, i, node78_1_of i h781⟩

end IGBlueprint.Lib.N81_2Zjn
