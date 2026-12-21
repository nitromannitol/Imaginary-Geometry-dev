import IGBlueprint.OutwardAssertions
import IGBlueprint.Lib.N42_1InfoCode
import IGBlueprint.Lib.N42_1CutProjection
import IGBlueprint.Lib.N20_0Given

/-! A full conditional Gaussian law under a Borel outward code gives the
literal frozen cut law, including its safe-event observation. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N42_1CutLawOfCode

open N42_1OutwardCode N42_1ChartRead N42_1RecordAgreement N42_1InfoCode
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- A mutually readable observation on the actual probability space can
replace the conditioning data, with its actual kernel on that support. -/
theorem given_read_ae {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω→X} {G : Ω→Z}
    {K : X→Measure Z} (h : Given P F G K) {r : X→Y} {s : Y→X}
    (hr : Measurable r) (hs : Measurable s) (he : s∘(r∘F)=ᵐ[P] F) :
    Given P (r∘F) G (K∘s) := by
  have hm : AEMeasurable (r∘F) P := hr.comp_aemeasurable h.1
  have hmap : (P.map (r∘F)).map s=P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hs.aemeasurable hm]
    exact Measure.map_congr he
  refine ⟨hm,h.2.1,?_,?_,fun A B hA hB=>?_⟩
  · have hk := h.2.2.1
    rw [←hmap] at hk
    exact hk.comp_aemeasurable hs.aemeasurable
  · have hp := h.2.2.2.1
    rw [←hmap] at hp
    exact ae_of_ae_map hs.aemeasurable hp
  · have hAB := h.2.2.2.2 (r ⁻¹' A) B (hr hA) hB
    change P {ω | (r∘F) ω∈A ∧ G ω∈B} = _ at hAB
    rw [hAB]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with ω hω
    change K (F ω) B=K (s (r (F ω))) B
    rw [show s (r (F ω))=F ω from hω]

/-- The retained code, physical chart and literal cursor all describe the
same event and field at the cut. -/
theorem cutLaw_of_code (k : ℝ) {b : Steps} (hb : b.valid) [IsProbabilityMeasure b.law]
    {f : HField→Outward} {R : HField→RecordCode} (hRm : Measurable R)
    (hMatch : ∀ᵐ g ∂b.law,Matches (R g) (f g) ∧ ContinuousOn (f g).state.chart (closure half) ∧
      ∀ e∈(f g).log,continuousEvent e)
    (hGiven : Given (b.law.restrict {g | (R g).2.2.2.2.2.1=false}) R
      (fun g=>shift (f g).state.h ((f g).state.last*chi k))
      (fun r=>(decodeWord r.2.2.2.2.1).field k))
    {M : HField→HField}
    (hG : GreenGiven b.law (readSigma b.law R) id M (fun g=>H \ (R g).2.2.2.1.finiteTrace))
    (hH : ∀ᵐ g ∂b.law,HarmonicDist (M g) (H \ (R g).2.2.2.1.finiteTrace)) :
    Outward.cutLaw k b f := by
  let P := b.law
  let Z := Outward.info∘f
  let A (g : HField) := H \ (R g).2.2.2.1.finiteTrace
  let E : Set HField := {g | (R g).2.2.2.2.2.1=false}
  have hZ : decodeInfo∘R=ᵐ[P] Z := hMatch.mono fun g hg=>info_eq hg.1 hg.2.2
  have hA : A=ᵐ[P] (fun g=>H \ (f g).state.past.finiteTrace) := hMatch.mono fun g hg=>by
    change H \ (R g).2.2.2.1.finiteTrace = H \ (f g).state.past.finiteTrace
    rw [hg.1.2.2.2.1]
  have hE : E=ᵐ[P] {g | (f g).state.done=false} := hMatch.mono fun g hg=>by simp only [E,mem_setOf_eq,hg.1.2.2.2.2.2.1]
  have hQ := Measure.restrict_congr_set hE
  have hσ := readSigma_eq hMatch
  refine ⟨⟨measurable_id.aemeasurable,decodeInfo∘R,measurable_decodeInfo.comp hRm,hZ⟩,?_,⟨M,?_,?_⟩,?_⟩
  · let Q := P.restrict E
    let read (r : RecordCode) : Info × Word × ℝ := (decodeInfo r,decodeWord r.2.2.2.2.1,r.2.2.1)
    let back (y : Info × Word × ℝ) : RecordCode := encodeInfo y.1
    let Y (g : HField) := (Z g,(f g).state.w,(f g).state.last)
    have hread : Measurable read := measurable_decodeInfo.prodMk
      ((measurable_decodeWord.comp measurable_snd.snd.snd.snd.fst).prodMk measurable_snd.snd.fst)
    have hback : Measurable back := measurable_encodeInfo.comp measurable_fst
    have hy : read∘R=ᵐ[Q] Y := ae_restrict_of_ae (hMatch.mono fun g hg=>by
      change (decodeInfo (R g),decodeWord (R g).2.2.2.2.1,(R g).2.2.1)=_
      rw [info_eq hg.1 hg.2.2,hg.1.2.2.2.2.1,decode_encodeWord,hg.1.2.2.1]
      rfl)
    have hback' : back∘(read∘R)=ᵐ[Q] R := ae_restrict_of_ae (hMatch.mono fun g hg=>by
      change encodeInfo (decodeInfo (R g))=R g
      rw [info_eq hg.1 hg.2.2,encodeInfo_eq hg.1 hg.2.1])
    have hRead := RMk.given_congr (given_read_ae hGiven hread hback hback') hy (EventuallyEq.rfl)
    have hW : ∀ᵐ y ∂Q.map Y, decodeWord (back y).2.2.2.2.1=y.2.1 := by
      have hm : MeasurableSet {y : Info × Word × ℝ | decodeWord (back y).2.2.2.2.1=y.2.1} := by
        have he : {y : Info × Word × ℝ | decodeWord (back y).2.2.2.2.1=y.2.1} =
            {y : Info × Word × ℝ | encodeWord (decodeWord (back y).2.2.2.2.1)=encodeWord y.2.1} := by
          ext y
          constructor
          · exact fun h=>congrArg encodeWord h
          · intro h
            change decodeWord (back y).2.2.2.2.1 = y.2.1
            simpa only [decode_encodeWord] using congrArg decodeWord h
        rw [he]
        exact measurableSet_eq_fun (measurable_encodeWord.comp (measurable_decodeWord.comp hback.snd.snd.snd.snd.fst))
          (measurable_encodeWord.comp measurable_snd.fst)
      exact (ae_map_iff hRead.1 hm).2 (ae_restrict_of_ae (hMatch.mono fun g hg=>by
        change decodeWord (encodeInfo (f g).info).2.2.2.2.1=(f g).state.w
        rw [encodeInfo_eq hg.1 hg.2.1,hg.1.2.2.2.2.1,decode_encodeWord]))
    have hRead' := N20_0.given_kernel_congr hRead (hW.mono fun y hy=>congrArg (fun w : Word=>w.field k) hy)
    rw [←hQ]
    exact hRead'
  · rw [←hσ]
    exact ⟨hG.1,hG.2.1,fun φ=>(hG.2.2 φ).trans (hA.mono fun g hg=>by
      change charGaussian (M g φ) (greenCov (A g) φ φ) = _
      rw [hg])⟩
  · filter_upwards [hH,hA] with g hg ha
    simpa only [←ha] using hg
  · intro n v hv
    letI : StandardBorelSpace RecordCode := standardBorelSpace_record
    have hrec := N42_1CutProjection.recovers_of_greenGiven hb hRm
      (measurable_snd.snd.snd.fst : Measurable fun r : RecordCode=>r.2.2.2.1) hG hH v hv
    let Safe (g : HField) : Prop := ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A g
    have hsafe : Recovers P (remainder v b.mean) (fun g => if Safe g then some (R g) else none) := by
      convert hrec using 1
    have hsafe' : Recovers P (remainder v b.mean) (fun g => @ite (Option RecordCode) (Safe g) (Classical.propDecidable (Safe g)) (some (R g)) none) := by
      convert hsafe using 1 <;> (funext g;by_cases hs : Safe g <;> simp [hs])
    have hrec' := recover_safe_info (S:=Safe) hsafe' (hMatch.mono fun g hg=>⟨hg.1,hg.2.2⟩)
    obtain ⟨hm,g,hg,he⟩ := hrec'
    refine ⟨hm,g,hg,?_⟩
    filter_upwards [he,hA] with x hx ha
    exact hx.trans (by
      have heSafe : Safe x ↔ ∀ i, tsupport (v i : ℂ → ℝ) ⊆ H \ (f x).state.past.finiteTrace := by
        unfold Safe
        rw [ha]
      by_cases hs : Safe x
      · simp only [if_pos hs,if_pos (heSafe.1 hs),Function.comp_apply]
      · simp only [if_neg hs,if_neg (mt heSafe.2 hs)])

end IGBlueprint.Lib.N42_1CutLawOfCode

#print axioms IGBlueprint.Lib.N42_1CutLawOfCode.given_read_ae
#print axioms IGBlueprint.Lib.N42_1CutLawOfCode.cutLaw_of_code
