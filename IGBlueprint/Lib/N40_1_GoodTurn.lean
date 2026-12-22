import IGBlueprint.Lib.N40_1_KeepRead

/-! The turned strand is a regular sample for almost every field of its word. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

def Good40 (k θ : ℝ) (p : Obs40 × HField) : Prop :=
  (turn40 k θ p.1).ready →
    N42_1GeomCarrier.Good k (turn40 k θ p.1,
      sampleStage (k,turn40 k θ p.1,field40 k θ p))

theorem GoodTurn {k : ℝ} (hk : flowing k) (i : Switch) (hi : OwnTest.valid i.2) :
    MeasurableSet {p | Good40 k i.1 p} ∧
    ∀ r : Obs40, ∀ᵐ g ∂r.2.1.field k, Good40 k i.1 (r,g) := by
  obtain ⟨hturn,hfield,-⟩ := KeepRead k i hi
  have hmeas : MeasurableSet {p | Good40 k i.1 p} := by
    have hV : Measurable fun p : Obs40 × HField =>
        (turn40 k i.1 p.1,sampleStage (k,turn40 k i.1 p.1,field40 k i.1 p)) := by
      have hin : Measurable fun p : Obs40 × HField => (k,turn40 k i.1 p.1,field40 k i.1 p) :=
        measurable_const.prodMk ((hturn.comp measurable_fst).prodMk hfield)
      exact (hturn.comp measurable_fst).prodMk
        (Measurable.comp (g := sampleStage) N42_1Sampler.sampler_sampleStage.1 hin)
    have he : {p | Good40 k i.1 p} = {p : Obs40 × HField | (turn40 k i.1 p.1).ready}ᶜ ∪
        (fun p : Obs40 × HField => (turn40 k i.1 p.1,
          sampleStage (k,turn40 k i.1 p.1,field40 k i.1 p))) ⁻¹'
          {q | N42_1GeomCarrier.Good k q} := by
      ext p
      simp only [Good40,mem_setOf_eq,mem_union,mem_compl_iff,mem_preimage]
      exact imp_iff_not_or
    rw [he]
    exact ((hturn.comp measurable_fst) N62_4.measurableSet_ready_word).compl.union
      (hV (N42_1GeomCarrier.measurableSet_good k))
  refine ⟨hmeas,fun r => ?_⟩
  by_cases hr : (turn40 k i.1 r).ready
  · have hf : (turn40 k i.1 r).field k =
        (r.2.1.field k).map (fun h => shift h ((i.1-r.2.2)*chi k)) :=
      N42_1TurnField.field_turn hk.1 r.2.1 r.2.2 i.1
    have hs := N42_1GeomCarrier.ae_sample_good hk hr
    rw [hf] at hs
    exact (ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable hs).mono fun g hg _ => hg
  · exact ae_of_all _ fun g h => absurd h hr

end IGBlueprint.Lib.N40_1
