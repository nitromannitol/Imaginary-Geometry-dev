import IGBlueprint.Lib.N27_5CommonBankMeans
import IGBlueprint.Lib.N27_5FamilyCode

/-! The actual proper all-disclosure report has a standard Borel
code: fixed labels, positive real cut clocks and the full continuous
absolute ray sequences. Adding the actual union mean gives the
precise smaller observation of its second GermMean clause. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N27_5UnionCode
open N27_5FamilyCode N27_5ClippedSchedule N20_0 N42_1ListCode

abbrev RecordCode (n : ℕ) := Fin n→ℝ×SequenceCode

def readCut (c : RayCut) : ℝ := (c.encode.getD none).getD 0

theorem measurable_readCut : Measurable readCut :=
  (N21_1Pair.measurable_option_getD 0).comp
    ((N21_1Pair.measurable_option_getD none).comp (comap_measurable RayCut.encode))

def encode {n : ℕ} [NeZero n] (L : Reports n) : RecordCode n :=
  fun i=>let e := L.getD i default
    (readCut e.2.1,encodeSequence e.2.2.2)

def decode {n : ℕ} (r : RecordCode n) : Reports n :=
  List.ofFn fun i=>(i,.cut (r i).1,true,decodeSequence (r i).2)

theorem measurable_encode {n : ℕ} [NeZero n] : Measurable (encode : Reports n→RecordCode n) := by
  apply measurable_pi_iff.2
  intro i
  exact ((measurable_readCut.comp measurable_snd.fst).prodMk
    (measurable_encodeSequence.comp measurable_snd.snd.snd)).comp (measurable_getD default i)

theorem measurable_decode {n : ℕ} [NeZero n] : Measurable (decode : RecordCode n→Reports n) :=
  measurable_ofFn.comp (measurable_pi_iff.2 fun i=>measurable_const.prodMk
    ((measurable_cut.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
      (measurable_const.prodMk (measurable_decodeSequence.comp
        (measurable_snd.comp (measurable_pi_apply i))))))

/-- Every proper actual clipped schedule is recovered literally,
including every mark and every earlier exhaustion coordinate. -/
theorem decode_encode_clipped {U : Window} (hU : U≠⊤) {n : ℕ} [NeZero n]
    (z : Fin n→ℂ) (γ : Fin n→Ray) (q : Fin n→ℝ) (N : Fin n→ℕ)
    (hc : ∀ i l,γ i l∈planeCont) :
    let Z := Schedule.record U z γ (schedule U z γ q N) .all
    decode (encode Z)=Z := by
  intro Z
  have hEntry (i : Fin n) : Z.getD i default=
      (i,.cut (clipTime U z γ q N i),true,fun l=>(γ i l).absolute (clipTime U z γ q N i)) := by
    simpa [Z,schedule,RayCut.sample] using N27_5ProperRecords.proper_entry_absolute hU z γ
      (schedule U z γ q N) i
  have hCode (i : Fin n) : (encode Z) i=(clipTime U z γ q N i,
      encodeSequence (fun l=>(γ i l).absolute (clipTime U z γ q N i))) := by
    unfold encode
    rw [hEntry]
    rfl
  have hCont (i : Fin n) (l : ℕ) : (γ i l).absolute (clipTime U z γ q N i)∈planeCont :=
    ⟨⟨(hc i l).1.1.comp (continuous_const.min continuous_id),
      (hc i l).1.2.comp (continuous_const.min continuous_id)⟩,
      (hc i l).2.comp (continuous_const.min continuous_id)⟩
  have hList : Z=List.ofFn (fun i=>Z.getD i default) := by
    unfold Z Schedule.record
    rw [N27_5ProperRecords.proper_report_absolute hU,List.map_ofFn]
    congr 1
    funext i
    simp [List.getD_eq_getElem?_getD,i.2]
  conv_rhs => rw [hList]
  unfold decode
  congr 1
  funext i
  rw [hCode,hEntry,decode_encodeSequence (hCont i)]

/-- The decoded code and the original report with mean generate exactly
the same completed observation sigma algebra on the original law. -/
theorem readSigma_code_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {U : Window} {Z : Ω→Reports n} {M : Ω→Fld U}
    (hc : ∀ᵐ x∂P,decode (encode (Z x))=Z x) :
    readSigma P (fun x=>(encode (Z x),M x))=readSigma P (fun x=>(Z x,M x)) := by
  let E (r : Reports n×Fld U) := (encode r.1,r.2)
  let D (r : RecordCode n×Fld U) := (decode r.1,r.2)
  have hE : Measurable E := (measurable_encode.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decode.comp measurable_fst).prodMk measurable_snd
  refine le_antisymm (N21_3.readSigma_mono P (N21_3.observed_comp_le hE)) ?_
  have he : D∘(fun x=>(encode (Z x),M x))=ᵐ[P] fun x=>(Z x,M x) :=
    hc.mono fun x hx=>Prod.ext hx rfl
  rw [←N21_1Pair.disk_readSigma_congr he]
  exact N21_3.readSigma_mono P (N21_3.observed_comp_le hD)

end IGBlueprint.Lib.N27_5UnionCode

#print axioms IGBlueprint.Lib.N27_5UnionCode.decode_encode_clipped
#print axioms IGBlueprint.Lib.N27_5UnionCode.readSigma_code_mean
