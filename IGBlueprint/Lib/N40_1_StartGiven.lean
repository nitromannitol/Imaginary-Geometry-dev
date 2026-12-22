import IGBlueprint.Lib.N40_1_ObsKernel
import IGBlueprint.Lib.N42_1Translation

/-! The starting state carries the word law of its observation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

theorem StartGiven {k : ℝ} (hk : flowing k) (x : ℝ) {b : Steps} (hb : b.valid)
    [IsProbabilityMeasure b.law] :
    let d := fun h => SwitchState.start k b x h
    Given b.law (fun h => obs40 (d h)) (fun h => (input40 k (d h)).2)
      (fun r => r.2.1.field k) := by
  intro d
  let r : Obs40 := ([],b.word k x 0,0)
  let G : HField → HField := fun h => InteractingSLE.Exist.flowField x (0*chi k) h
  have hobs : (fun h => obs40 (d h)) = fun _ => r := rfl
  have hG : (fun h => (input40 k (d h)).2) = G := by
    funext h
    change shift (pullAdd hWin (fun z => z+x) (fun _ => 0) h) (0*chi k) = G h
    rw [zero_mul,N21_2.shift_zero_window,N42_1Translation.pullAdd_translate]
    change _ = InteractingSLE.Exist.flowField x (0*chi k) h
    rw [zero_mul]
  have hlaw : b.law.map G = (b.word k x 0).field k :=
    N42_1WordField.word_flow_field_law hb hk.1 x 0
  have hprob : IsProbabilityMeasure ((b.word k x 0).field k) :=
    N7_3Base.isProbabilityMeasure_word_field hk.1 _
  have hGm : AEMeasurable G b.law := by
    have e : G = fun h => pullAdd hWin (fun z => z+(x:ℂ)) (fun _ => 0) h := by
      rw [← hG]
      funext h
      change shift (pullAdd hWin (fun z => z+x) (fun _ => 0) h) (0*chi k) = _
      rw [zero_mul,N21_2.shift_zero_window]
    rw [e]
    exact (N7_3Base.measurable_translate_field.comp measurable_prodMk_left).aemeasurable
  have hK : Measurable fun r : Obs40 => r.2.1.field k :=
    (N7_3Base.measurable_word_field k hk.1).comp measurable_snd.fst
  rw [hobs,hG]
  refine ⟨aemeasurable_const,hGm,hK.aemeasurable,
    ae_of_all _ fun r => N7_3Base.isProbabilityMeasure_word_field hk.1 r.2.1,
    fun A B hA hB => ?_⟩
  by_cases hr : r ∈ A
  · have e1 : {ω : HField | r ∈ A ∧ G ω ∈ B} = G ⁻¹' B := by
      ext ω
      simp [hr]
    have e2 : (fun _ : HField => r) ⁻¹' A = univ := preimage_const_of_mem hr
    rw [e1,e2,Measure.restrict_univ,lintegral_const,measure_univ,mul_one,
      ← Measure.map_apply_of_aemeasurable hGm hB,hlaw]
  · have e1 : {ω : HField | r ∈ A ∧ G ω ∈ B} = ∅ := by
      ext ω
      simp [hr]
    have e2 : (fun _ : HField => r) ⁻¹' A = ∅ := preimage_const_of_notMem hr
    rw [e1,e2,Measure.restrict_empty,lintegral_zero_measure,measure_empty]

end IGBlueprint.Lib.N40_1
