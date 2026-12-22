import IGBlueprint.Lib.N42_1AdvanceField
import IGBlueprint.Lib.N42_1SampleActive
import IGBlueprint.Lib.N42_1RecordReplay
import IGBlueprint.Lib.N42_1CutLawOfCode
import IGBlueprint.Lib.N14_4

/-! For a fixed prior record and a ready instruction, the finite
sampled closed law is exactly the new active field law with its
actual appended record, including the supplied stopping test. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1AdvanceFlow

open N42_1OutwardCode N42_1EventRead N42_1RecordUpdate
open N42_1AdvanceField N42_1RecordReplay N42_1ActiveClosedLaw

abbrev E := N42_1LaunchClosedLaw.Event

/-- Read the complete closed sampled event in the format used by the
outward record. Its duration is the life of the stopped-stage code. -/
def embed (i : BoundaryTurn) (e : E) : EventCode :=
  (i.θ,(true,e.1),0,(N42_1LaunchClosedLaw.stage e).life,e.2.1,e.2.2)

theorem measurable_embed (i : BoundaryTurn) : Measurable (embed i) :=
  measurable_const.prodMk ((measurable_const.prodMk measurable_fst).prodMk
    (measurable_const.prodMk ((PathMeasurable.measurable_life.comp
      N42_1LaunchClosedLaw.measurable_stage).prodMk (measurable_snd.fst.prodMk measurable_snd.snd))))

def unembed (e : EventCode) : E := (e.2.1.2,e.2.2.2.2.1,e.2.2.2.2.2)

theorem measurable_unembed : Measurable unembed :=
  measurable_snd.fst.snd.prodMk (measurable_snd.snd.snd.snd.fst.prodMk measurable_snd.snd.snd.snd.snd)

theorem unembed_embed (i : BoundaryTurn) (e : E) : unembed (embed i e)=e := rfl

theorem sampled_stage_eq (k : ℝ) (w : Word) (test : Stage→ℝ≥0∞) (g : HField) :
    N42_1LaunchClosedLaw.stage (N42_1SampleClosed.event k w test g) =
      N42_1SampleClosed.retained k w test g := by
  obtain ⟨⟨hW,hV⟩,hη⟩ := N42_1SampleClosed.sample_cont k w g
  change N42_1StageCode.decode (N42_1StageCode.encode (N42_1SampleClosed.retained k w test g)) = _
  unfold N42_1SampleClosed.retained
  split_ifs
  · exact N42_1StageCode.decode_encode hW hV hη
  · obtain ⟨hWs,hVs,hηs⟩ := N42_1StoppedRecord.continuous_stopped hW hV hη
      (N42_1SampleClosed.cap k w test g).toNNReal
    exact N42_1StageCode.decode_encode hWs hVs hηs

theorem sampled_life_eq (k : ℝ) (w : Word) (test : Stage→ℝ≥0∞) (g : HField) :
    (N42_1LaunchClosedLaw.stage (N42_1SampleClosed.event k w test g)).life =
      N42_1SampleClosed.cap k w test g := by
  rw [sampled_stage_eq]
  unfold N42_1SampleClosed.retained
  split_ifs with ht
  · have h1 : N42_1SampleClosed.cap k w test g ≤ (N42_1SampleClosed.sample k w g).life :=
      min_le_right _ _
    rw [ht] at h1 ⊢
    exact top_unique h1
  · exact ENNReal.coe_toNNReal ht

theorem embed_sampled (k : ℝ) (i : BoundaryTurn) (r : RecordCode) (g : HField) :
    embed i (N42_1SampleClosed.event k (turnWord k i r) (i.test (decodeLog r.1)) g) =
      flowEvent k i (r,shift g (- (i.θ*chi k))) := by
  have hs : shift (shift g (-(i.θ*chi k))) (i.θ*chi k)=g := by
    rw [N21_2.shift_shift_window,neg_add_cancel,N21_2.shift_zero_window]
  have ha : launch k i (r,shift g (-(i.θ*chi k))) =
      N42_1SampleClosed.sample k (turnWord k i r) g := by
    unfold launch N42_1SampleClosed.sample
    rw [hs]
  have hcap : cap k i (r,shift g (-(i.θ*chi k))) =
      N42_1SampleClosed.cap k (turnWord k i r) (i.test (decodeLog r.1)) g := by
    unfold cap testTime N42_1SampleClosed.cap
    rw [ha]
  unfold embed flowEvent retained testTime
  rw [sampled_life_eq,hcap,ha]
  rfl

theorem word_embed {k : ℝ} (i : BoundaryTurn) (r : RecordCode) (e : E)
    (hfin : (N42_1LaunchClosedLaw.stage e).life≠⊤) :
    nextWord k (r,embed i e)=wordRead (turnWord k i r) e := by
  unfold nextWord
  have hd : duration (r,embed i e)≠⊤ := hfin
  rw [if_neg hd]
  rfl

/-- Two measurable word codes agree on a measurable set. -/
theorem measurableSet_eq_wordCode {X : Type} [MeasurableSpace X] {A B : X→WordCode}
    (hA : Measurable A) (hB : Measurable B) : MeasurableSet {x | A x=B x} := by
  have hside : ∀ C D : X→ℕ×(ℕ→ℝ×ℝ), Measurable C → Measurable D →
      MeasurableSet {x | C x=D x} := by
    intro C D hC hD
    have he : {x | C x=D x} =
        {x | (C x).1=(D x).1} ∩ ⋂ n,({x | ((C x).2 n).1=((D x).2 n).1} ∩
          {x | ((C x).2 n).2=((D x).2 n).2}) := by
      ext x
      simp only [mem_setOf_eq,mem_inter_iff,mem_iInter,Prod.ext_iff,funext_iff,forall_and]
    rw [he]
    refine (measurableSet_eq_fun hC.fst hD.fst).inter (MeasurableSet.iInter fun n=>?_)
    have hC' : Measurable fun x=>(C x).2 n := (measurable_pi_apply n).comp hC.snd
    have hD' : Measurable fun x=>(D x).2 n := (measurable_pi_apply n).comp hD.snd
    exact (measurableSet_eq_fun hC'.fst hD'.fst).inter (measurableSet_eq_fun hC'.snd hD'.snd)
  have he : {x | A x=B x} = {x | (A x).1=(B x).1} ∩ {x | (A x).2=(B x).2} := by
    ext x
    exact Prod.ext_iff
  rw [he]
  exact (hside _ _ hA.fst hB.fst).inter (hside _ _ hA.snd hB.snd)

/-- The freshly encoded finite event and the actual prior record yield
the prescribed active conditional law on the same turned sample. -/
theorem active_fiber_given {k : ℝ} (hk : ordinary k) (b : Steps) (i : BoundaryTurn)
    (hi : i.valid) (r : RecordCode) (hr : r=replayList k b (N42_1ListCode.decode r.1))
    (hw : (turnWord k i r).ready) :
    let w := turnWord k i r
    let J := w.field k
    let Z := N42_1SampleClosed.event k w (i.test (decodeLog r.1))
    let Q := J.restrict {g | N42_1SampleClosed.cap k w (i.test (decodeLog r.1)) g≠⊤}
    let C := fun g=>update k (r,embed i (Z g))
    Given Q C
      (fun g=>shift (N42_1FieldUpdate.field k ((r,embed i (Z g)),shift g (-(i.θ*chi k)))) (i.θ*chi k))
      (fun r'=>(decodeWord r'.2.2.2.2.1).field k) := by
  let w := turnWord k i r
  let test := i.test (decodeLog r.1)
  let Z := N42_1SampleClosed.event k w test
  let Q := (w.field k).restrict {g | N42_1SampleClosed.cap k w test g≠⊤}
  have ht : Measurable test := hi.1.comp measurable_prodMk_left
  have hRule := hi.2.2 (decodeLog r.1)
  have hZ : Measurable Z := N42_1SampleClosed.measurable_event k w ht
  obtain ⟨hG,-⟩ := N42_1SampleActive.sampled_active_given hk hw ht hRule
  let f : E→RecordCode := fun e=>update k (r,embed i e)
  let back : RecordCode→E := unembed ∘ Prod.snd ∘ priorAndEvent k b
  have hf : Measurable f := (measurable_update k).comp (measurable_const.prodMk (measurable_embed i))
  have hb : Measurable back := measurable_unembed.comp (measurable_snd.comp (measurable_priorAndEvent k b))
  have he : ∀ e,back (f e)=e := by
    intro e
    unfold back f
    rw [Function.comp_apply,Function.comp_apply,priorAndEvent_update hr,unembed_embed]
  have hG' := (N14_4.given_comp_iff hf hb he).2 hG
  have hfin : ∀ᵐ g ∂Q, (N42_1LaunchClosedLaw.stage (Z g)).life≠⊤ := by
    filter_upwards [ae_restrict_mem ((N42_1SampleClosed.measurable_cap k w ht)
      (measurableSet_singleton ⊤)).compl] with g hg
    rwa [sampled_life_eq]
  have hF : (fun g=>N42_1SampleActive.readActive k (Z g,g)) =ᵐ[Q]
      (fun g=>shift (N42_1FieldUpdate.field k ((r,embed i (Z g)),shift g (-(i.θ*chi k)))) (i.θ*chi k)) := by
    filter_upwards [hfin] with g hg
    have hd : duration (r,embed i (Z g))≠⊤ := hg
    rw [←field_shift_finite k (i.θ*chi k) _ _ hd,
      N21_2.shift_shift_window,neg_add_cancel,N21_2.shift_zero_window]
    have htm : (time (r,embed i (Z g)) : ℝ≥0∞)=(N42_1LaunchClosedLaw.stage (Z g)).life :=
      ENNReal.coe_toNNReal hg
    have hst : N42_1RecordUpdate.stage (embed i (Z g))=N42_1LaunchClosedLaw.stage (Z g) := rfl
    have hkd : (embed i (Z g)).2.1.1=true := rfl
    simp only [N42_1FieldUpdate.field,if_neg hd,N42_1SampleActive.readActive]
    rw [if_pos hkd,htm,hst]
  have hW : ∀ᵐ q∂Q.map (f∘Z), wordRead w (back q)=decodeWord q.2.2.2.2.1 := by
    have hmeas : MeasurableSet {q | wordRead w (back q)=decodeWord q.2.2.2.2.1} := by
      have heq : {q | wordRead w (back q)=decodeWord q.2.2.2.2.1} =
          {q | encodeWord (wordRead w (back q))=encodeWord (decodeWord q.2.2.2.2.1)} := by
        ext q
        simp only [mem_setOf_eq]
        constructor
        · exact fun h=>congrArg encodeWord h
        · intro h
          simpa only [decode_encodeWord] using congrArg decodeWord h
      rw [heq]
      exact measurableSet_eq_wordCode (measurable_encodeWord.comp ((measurable_wordRead w).comp hb))
        (measurable_encodeWord.comp (measurable_decodeWord.comp measurable_snd.snd.snd.snd.fst))
    apply (ae_map_iff (hf.comp hZ).aemeasurable hmeas).2
    filter_upwards [hfin] with g hg
    change wordRead w (back (f (Z g)))=decodeWord (f (Z g)).2.2.2.2.1
    rw [he,show (f (Z g)).2.2.2.2.1=encodeWord (nextWord k (r,embed i (Z g))) from rfl,
      decode_encodeWord,word_embed i r (Z g) hg]
  exact N20_0.given_kernel_congr (RMk.given_congr hG' EventuallyEq.rfl hF)
    (hW.mono fun q hq=>congrArg (fun w : Word=>w.field k) hq)

end IGBlueprint.Lib.N42_1AdvanceFlow

