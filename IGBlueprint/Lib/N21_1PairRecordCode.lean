import IGBlueprint.Lib.N21_1PairStoppedRead
import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Lib.AeFactor

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (enc)

abbrev RadialRecordCode := ℝ≥0 × RadialCode

def recordCode (r : IGBlueprint.Lib.RMk.Rec) : RadialRecordCode :=
  (r.1,enc r.2.1.1,(fun i => enc (r.2.1.2.1 i)),r.2.1.2.2)

def decodeRecordCode (a : CircleWord) (c : RadialRecordCode) : IGBlueprint.Lib.RMk.Rec :=
  (c.1,decodePast c.2,(decodeRadial c.2).atCut a c.1)

theorem measurable_recordCode : Measurable recordCode :=
  measurable_fst.prodMk ((IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_snd.fst.fst).prodMk
    ((Measurable.of_eval fun i => IGBlueprint.Lib.OneStrong.measurable_enc.comp
      ((measurable_pi_apply i).comp measurable_snd.fst.snd.fst)).prodMk measurable_snd.fst.snd.snd))

theorem measurable_decodeRecordCode (a : CircleWord) : Measurable (decodeRecordCode a) :=
  measurable_fst.prodMk ((measurable_decodePast.comp measurable_snd).prodMk
    ((measurable_cutWord_eval a).comp (measurable_snd.prodMk measurable_fst)))

theorem decodeRecordCode_record {a : CircleWord} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (t : ℝ≥0) :
    decodeRecordCode a (recordCode (r.record a t))=r.record a t := by
  let R : Radial := ⟨(r.past t).1,(r.past t).2.1,(r.past t).2.2⟩
  have hr : Continuous R.W ∧ ∀ i,Continuous (R.V i) :=
    ⟨hc.1.comp (continuous_const.min continuous_id),fun i => (hc.2 i).comp (continuous_const.min continuous_id)⟩
  have he : (recordCode (r.record a t)).2=encodeRadial R := rfl
  have hR : decodeRadial (recordCode (r.record a t)).2=R := he ▸ decodeRadial_encode hr
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change decodePast (recordCode (r.record a t)).2=r.past t
    unfold decodePast
    rw [hR]
  · change (decodeRadial (recordCode (r.record a t)).2).atCut a t=r.atCut a t
    rw [hR]
    exact cutWord_eq_of_state_eq (by simp [R,Radial.past]) (fun i => by simp [R,Radial.past])

theorem measurable_radialRecord_cutState (a : CircleWord) :
    Measurable (fun c : RadialRecordCode => radialRawState a (decodeRadial c.2) c.1) :=
  (measurable_decodeRadial_W.comp (measurable_snd.prodMk measurable_fst)).prodMk
    (Measurable.of_eval fun i => (measurable_decodeRadial_V i.val).comp (measurable_snd.prodMk measurable_fst))

def optionMarkCode (o : Option (ℝ × ℝ × ℤ)) : ℝ × ℝ × ℝ × ℝ :=
  (o.elim 0 (fun _ => 1),o.elim 0 Prod.fst,o.elim 0 (fun p => p.2.1),o.elim 0 (fun p => (p.2.2:ℝ)))

theorem measurable_optionMarkCode : Measurable optionMarkCode := by
  unfold optionMarkCode
  exact (IGBlueprint.Lib.RMk.measurable_elim measurable_const 0).prodMk
    ((IGBlueprint.Lib.RMk.measurable_elim measurable_fst 0).prodMk
      ((IGBlueprint.Lib.RMk.measurable_elim measurable_snd.fst 0).prodMk
        (IGBlueprint.Lib.RMk.measurable_elim ((measurable_of_countable (f := fun z : ℤ => (z:ℝ))).comp measurable_snd.snd) 0)))

theorem injective_optionMarkCode : Function.Injective optionMarkCode := by
  intro x y h
  cases x with
  | none => cases y <;> simp [optionMarkCode] at h ⊢
  | some x =>
    cases y with
    | none => simp [optionMarkCode] at h
    | some y => simpa [optionMarkCode,Prod.ext_iff] using h

theorem measurableSet_word_eq {Ω : Type} [MeasurableSpace Ω]
    {U V : Ω → CircleWord} (hU : Measurable U) (hV : Measurable V) :
    MeasurableSet {ω | U ω=V ω} := by
  have he : {ω | U ω=V ω}={ω | (U ω).w=(V ω).w} ∩ ⋂ n : ℕ,{ω | (U ω).data[n]?=(V ω).data[n]?} := by
    ext ω
    simp only [mem_setOf_eq,mem_inter_iff,mem_iInter]
    refine ⟨fun h => ⟨congrArg CircleWord.w h,fun n => congrArg (fun a : CircleWord => a.data[n]?) h⟩,fun h => ?_⟩
    have hd : (U ω).data=(V ω).data := List.ext_getElem? fun n => h.2 n
    cases hu : U ω
    cases hv : V ω
    simp_all only [CircleWord.mk.injEq]
  rw [he]
  exact (measurableSet_eq_fun (IGBlueprint.Lib.RMk.measurable_cw.comp hU) (IGBlueprint.Lib.RMk.measurable_cw.comp hV)).inter
    (MeasurableSet.iInter fun n => by
      have hh := measurableSet_eq_fun (measurable_optionMarkCode.comp ((IGBlueprint.Lib.RMk.measurable_getElem n).comp hU))
        (measurable_optionMarkCode.comp ((IGBlueprint.Lib.RMk.measurable_getElem n).comp hV))
      simpa only [Function.comp_apply,injective_optionMarkCode.eq_iff] using hh)

/-- Equality with the ordinary conditional code law on a single
full-measure set follows from agreement on a countable generating
π-system. -/
theorem condDistrib_id_eq_condExpKernel {Ω C : Type} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace C]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → C} (hH : Measurable H) :
    ∀ᵐ ω ∂P, condDistrib (id : Ω → Ω) H P (H ω)=condExpKernel P (observed H) ω := by
  have h (s : Finset ℕ) : ∀ᵐ ω ∂P, condDistrib (id : Ω → Ω) H P (H ω)
      (IGBlueprint.Lib.AeFactor.piGen Ω s)=condExpKernel P (observed H) ω (IGBlueprint.Lib.AeFactor.piGen Ω s) := by
    have hh := condDistrib_apply_ae_eq_condExpKernel_map (μ := P)
      (measurable_id : Measurable (id : Ω → Ω)) hH (IGBlueprint.Lib.AeFactor.measurableSet_piGen s)
    rw [Kernel.map_id] at hh
    exact hh
  filter_upwards [ae_all_iff.2 h] with ω hw
  exact IGBlueprint.Lib.AeFactor.ext_piGen hw

/-- Conditional radial laws identified on the underlying experiment
give the requested conditional kernel on the entire frozen record,
whose continuous history is read through a standard Borel code. -/
theorem given_radial_of_condExpKernel {Ω : Type} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q μ : ℝ} (hq : 0 < q) (a : CircleWord) {H : Ω → IGBlueprint.Lib.RMk.Rec}
    (hH : Measurable H) (hDec : ∀ ω,decodeRecordCode a (recordCode (H ω))=H ω)
    {Y : Ω → Radial} (hY : Measurable Y)
    (hLaw : ∀ᵐ ω ∂P,RadialLaw q μ (H ω).2.2
      ((condExpKernel P (observed (recordCode ∘ H)) ω).map Y)) :
    Given P H Y (fun r => radial q μ r.2.2) := by
  letI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let C := recordCode ∘ H
  have hC : Measurable C := measurable_recordCode.comp hH
  let κ := condDistrib (id : Ω → Ω) C P
  let K (c : RadialRecordCode) := (κ c).map Y
  have hKm : Measurable K := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have he : (fun c => K c A)=fun c => κ c (Y ⁻¹' A) := by
      funext c
      exact Measure.map_apply hY hA
    rw [he]
    exact κ.measurable_coe (hY hA)
  have hKp (c : RadialRecordCode) : IsProbabilityMeasure (K c) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hGiven : Given P H Y (K ∘ recordCode) := by
    refine ⟨hH.aemeasurable,hY.aemeasurable,(hKm.comp measurable_recordCode).aemeasurable,
      ae_of_all _ fun r => hKp (recordCode r),fun A B hA hB => ?_⟩
    have he : H ⁻¹' A=C ⁻¹' ((decodeRecordCode a) ⁻¹' A) := by
      ext ω
      change H ω∈A ↔ decodeRecordCode a (recordCode (H ω))∈A
      rw [hDec]
    have hi := setLIntegral_preimage_condDistrib (μ := P) hC
      (measurable_id : Measurable (id : Ω → Ω)).aemeasurable (hY hB) ((measurable_decodeRecordCode a) hA)
    change P (H ⁻¹' A ∩ Y ⁻¹' B) = _
    rw [he]
    simp only [preimage_id] at hi
    rw [← hi]
    apply lintegral_congr
    intro ω
    exact (Measure.map_apply hY hB).symm
  have he : ∀ᵐ ω ∂P,K (C ω)=radial q μ (decodeRecordCode a (C ω)).2.2 := by
    filter_upwards [condDistrib_id_eq_condExpKernel hC,hLaw] with ω hκ hL
    have hL' : RadialLaw q μ (H ω).2.2 (K (C ω)) := by
      dsimp [K,κ]
      rw [hκ]
      exact hL
    have h : K (C ω)=radial q μ (H ω).2.2 := radialLaw_unique hq hL' (Classical.epsilon_spec ⟨_,hL'⟩)
    rw [show decodeRecordCode a (C ω)=H ω from hDec ω]
    exact h
  have hae : ∀ᵐ c ∂P.map C,K c=radial q μ (decodeRecordCode a c).2.2 :=
    IGBlueprint.Lib.AeFactor.ae_map_of_ae hC he
  have hm : (P.map H).map recordCode=P.map C := Measure.map_map measurable_recordCode hH
  have hfac := ae_of_ae_map measurable_recordCode.aemeasurable (hm.symm ▸ hae)
  have hcut : ∀ᵐ r ∂P.map H,(decodeRecordCode a (recordCode r)).2.2=r.2.2 :=
    (ae_map_iff hH.aemeasurable (measurableSet_word_eq
      (measurable_snd.snd.comp ((measurable_decodeRecordCode a).comp measurable_recordCode)) measurable_snd.snd)).2
      (ae_of_all _ fun ω => by change (decodeRecordCode a (recordCode (H ω))).2.2=(H ω).2.2; rw [hDec])
  apply IGBlueprint.Lib.N20_0.given_kernel_congr hGiven
  filter_upwards [hfac,hcut] with r he hc
  simpa only [Function.comp_apply,hc] using he

end IGBlueprint.Lib.N21_1Pair
