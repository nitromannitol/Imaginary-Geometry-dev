import IGBlueprint.Lib.N42_1GeometryInduct
import IGBlueprint.Lib.N42_1InitialLaw
import IGBlueprint.Lib.N42_1RefinedKernel

/-! The actual initial field and constant Borel record carry the full
original Gaussian law and the initial normalized word law. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1CodeInitial
open N42_1InitialLaw N42_1InitialInvariant N42_1OutwardCode N42_1Iteration
open N42_1ActiveInduct N42_1RefineObservation N42_1WordField N42_1RefinedKernel N21_2

theorem initial_laws {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {u : BoundaryPlan}
    [IsProbabilityMeasure b.law] :
    ActiveLaw k b u 0 ∧
      ∃ M : HField→HField,GreenGiven b.law (readSigma b.law (fun g=>(atStage k b u g 0).1)) id M
        (fun g=>N4_5K.offTr (atStage k b u g 0).1.2.2.2.1) ∧
        ∀ᵐ g∂b.law,IsHarmonicDistOn (M g) (N4_5K.offTr (atStage k b u g 0).1.2.2.2.1) := by
  let P := b.law
  let r := initialRecord k b
  let K : Kernel RecordCode HField := Kernel.const RecordCode P
  letI : StandardBorelSpace RecordCode := standardBorelSpace_record
  have hGiven : Given P (fun _ : HField=>r) id K := by
    refine ⟨measurable_const.aemeasurable,measurable_id.aemeasurable,K.measurable.aemeasurable,
      ae_of_all _ fun _=>inferInstance,?_⟩
    intro A B hA hB
    by_cases hr : r∈A <;> simp [K,hr,lintegral_const]
  have hR : (fun g : HField=>(atStage k b u g 0).1)=fun _=>r := rfl
  have hAct : (fun g : HField=>normalized k b (r,g))=id := by
    funext g
    unfold normalized
    change shift (N42_1Replay.replay k b (encodeLog [],g)) (0*chi k)=g
    simp [N42_1Replay.replay,encodeLog,N42_1ListCode.decode_code,N21_2.shift_zero_window]
  have hA : (N4_5K.offTr r.2.2.2.1:Set ℂ)=H := initial_open k b 0
  have hMi : LocallyIntegrableOn b.mean H :=
    ContinuousOn.locallyIntegrableOn (fun z hz=>((steps_mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  let m := regular hWin b.mean
  have hMH : IsHarmonicDistOn m H := ⟨b.mean,(steps_mean_spec hb).1,fun φ _=>N25_2.regular_apply hMi φ⟩
  refine ⟨?_,?_⟩
  · unfold ActiveLaw
    rw [hR]
    change Given (P.restrict {g : HField | false=false}) (fun _=>r) (fun g=>normalized k b (r,g)) _
    rw [show {g : HField | false=false}=univ by simp,Measure.restrict_univ,hAct]
    apply N20_0.given_kernel_congr hGiven
    apply AeFactor.ae_map_of_ae (measurable_const : Measurable (fun _ : HField=>r))
    refine ae_of_all _ fun g=>?_
    change P=(decodeWord (encodeWord (b.word k 0 0))).field k
    rw [decode_encodeWord,initial_word_law hb hk.1]
  · rw [hR]
    have hScalar (φ : HTest) : (K r).map (fun g=>g φ)=gaussianReal (m φ) (greenCov H φ φ).toNNReal := initial_scalar hb φ
    have hm : kernelMean hWin K r=m := by
      apply N25_2.fld_ext
      intro φ
      obtain ⟨c,hc⟩ := N21_2.exists_comb_tendsto_all φ
      exact N21_2.kernelMean_test (fun j=>⟨_,_,hScalar _⟩) φ (hScalar φ) c hc (fun n=>⟨_,_,hScalar _⟩)
    have hg := greenGiven_of_kernel (P:=P) (T:=fun _ : HField=>r) measurable_const hGiven
      (ae_of_all _ fun _=>⟨(N4_5K.offTr r.2.2.2.1).isOpen,N4_5K.offTr_sub _⟩)
      (fun φ=>ae_of_all _ fun _=>by rw [hm,hA];exact hScalar φ)
    exact ⟨kernelMean hWin K∘(fun _=>r),hg,ae_of_all _ fun g=>by change IsHarmonicDistOn (kernelMean hWin K r) (N4_5K.offTr r.2.2.2.1);rw [hm,hA];exact hMH⟩

end IGBlueprint.Lib.N42_1CodeInitial

#print axioms IGBlueprint.Lib.N42_1CodeInitial.initial_laws
