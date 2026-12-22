import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_FieldLaw
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N21_2SupportRead
import IGBlueprint.Lib.N25_6ProjectionMeasure
import IGBlueprint.Lib.N24_2_FreshFrame
import IGBlueprint.Lib.N14_4Fiber
import IGBlueprint.Lib.N24_2_GivenCode

/-! The conditional law given an earlier history disintegrates further over a later one, for
every recoding of the continuation chosen after the earlier history is fixed. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem nested_kernel {P : Measure Run} [IsProbabilityMeasure P]
    {F H : Run → RadialCode} {D : RadialCode → RadialCode} (hf : Measurable F)
    (hd : Measurable D) (he : H = D ∘ F)
    {Z : Run → RadialCode} (hz : Measurable Z) :
    ∀ᵐ y ∂P.map H, ∀ (T : Run → Run) (A B : RadialCode → RadialCode),
      Measurable T → Measurable A → Measurable B →
      (∀ᵐ x ∂condDistrib id H P y, Z (T x) = A (F x) ∧ B (Z (T x)) = F x) →
      Given ((condDistrib id H P y).map T) Z Prod.snd
        (fun c => (condDistrib id F P (B c)).map (Prod.snd ∘ T)) := by
  subst he
  have h0 : Given P F id (condDistrib id F P) :=
    N21_2.given_condDistrib hf.aemeasurable aemeasurable_id
  filter_upwards [N14_4.ae_given_condDistrib hf measurable_id hd h0] with y hy
  intro T A B hT hA hB hx
  have hS : Measurable (Prod.snd ∘ T) := measurable_snd.comp hT
  have h1 := N29_2.given_comp_output hy hS
  have h2 : Given (condDistrib id (D ∘ F) P y) (B ∘ (Z ∘ T)) (Prod.snd ∘ T)
      (fun x => (condDistrib id F P x).map (Prod.snd ∘ T)) :=
    RMk.given_congr h1 (hx.mono fun x h => h.2.symm) (ae_of_all _ fun _ => rfl)
  have h3 : Given (condDistrib id (D ∘ F) P y) (Z ∘ T) (Prod.snd ∘ T)
      ((fun x => (condDistrib id F P x).map (Prod.snd ∘ T)) ∘ B) :=
    given_code (H := Z ∘ T) (D := B) (F := A) (hz.comp hT) hB hA
      (hx.mono fun x h => (congrArg A h.2).trans h.1.symm) h2
  haveI : IsMarkovKernel ((condDistrib id F P).map (Prod.snd ∘ T)) :=
    Kernel.IsMarkovKernel.map _ hS
  have hK : (fun c => (condDistrib id F P (B c)).map (Prod.snd ∘ T)) =
      ⇑(((condDistrib id F P).map (Prod.snd ∘ T)).comap B hB) := funext fun c => by
    rw [Kernel.comap_apply, Kernel.map_apply _ hS]
  rw [hK]
  refine N21_2.given_pushforward hT.aemeasurable hz.aemeasurable
    measurable_snd.aemeasurable ?_
  rw [← hK]
  exact h3

end IGBlueprint.Lib.N24_2
