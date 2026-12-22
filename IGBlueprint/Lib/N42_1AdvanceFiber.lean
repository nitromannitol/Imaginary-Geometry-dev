import IGBlueprint.Lib.N42_1AdvanceFlow
import IGBlueprint.Lib.N42_1Iteration
import IGBlueprint.Lib.N14_4

/-! Identify the next normalized active distribution on each fixed
prior-record fiber. The old normalized field is unshifted exactly once
and the new angle is used in the literal event and chart; the same
record is used for each law and its finite branch restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1AdvanceFiber

open N42_1OutwardCode N42_1RecordUpdate N42_1EventRead
open N42_1AdvanceField N42_1AdvanceFlow N42_1RecordReplay N42_1Iteration

def unshifted (r : RecordCode) (k : ℝ) (g : HField) : State :=
  (r,shift g (-r.2.2.1*chi k))

def next (k : ℝ) (i : BoundaryTurn) (r : RecordCode) (g : HField) : State :=
  execute k i (unshifted r k g)

def nextActive (k : ℝ) (i : BoundaryTurn) (r : RecordCode) (g : HField) : HField :=
  shift (next k i r g).2 (i.θ*chi k)

theorem measurable_unshifted (r : RecordCode) (k : ℝ) : Measurable (unshifted r k) :=
  measurable_const.prodMk (N25_2.measurable_add_fld _)

theorem measurable_next (k : ℝ) (i : BoundaryTurn) (hi : i.valid) (r : RecordCode) :
    Measurable (next k i r) :=
  (measurable_execute k i hi).comp (measurable_unshifted r k)

theorem measurable_nextActive (k : ℝ) (i : BoundaryTurn) (hi : i.valid) (r : RecordCode) :
    Measurable (nextActive k i r) :=
  (N25_2.measurable_add_fld _).comp (measurable_next k i hi r).snd

/-- Translation of the entire distribution is a Borel bijection. -/
def shiftEquiv (c : ℝ) : HField ≃ᵐ HField where
  toFun g := shift g c
  invFun g := shift g (-c)
  left_inv g := by dsimp only; rw [N21_2.shift_shift_window,add_neg_cancel,N21_2.shift_zero_window]
  right_inv g := by dsimp only; rw [N21_2.shift_shift_window,neg_add_cancel,N21_2.shift_zero_window]
  measurable_toFun := N25_2.measurable_add_fld _
  measurable_invFun := N25_2.measurable_add_fld _

/-- Constant conditioning after a deterministic advance is its actual
pushforward distribution. -/
theorem given_const_map {A X Y : Type} [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (a : A) {F : X→Y} (hF : Measurable F)
    (K : A→Measure Y) (hK : K a=P.map F) :
    Given P (fun _=>a) F K := by
  have hmp : P.map (fun _ : X=>a)=Measure.dirac a := by simp
  have he : K=ᵐ[P.map (fun _ : X=>a)] fun _=>P.map F := by
    rw [hmp,ae_dirac_eq]
    exact eventually_pure.2 hK
  apply N20_0.given_kernel_congr (K := fun _=>P.map F) ?_ he.symm
  refine ⟨measurable_const.aemeasurable,hF.aemeasurable,measurable_const.aemeasurable,
    ae_of_all _ fun _=>(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance,?_⟩
  intro A B hA hB
  by_cases ha : a∈A
  · simp [ha,Measure.map_apply hF hB]
    rfl
  · simp [ha]

/-- A ready fiber is the actual stopped launch in the turned field.
The shift is transported through the closed active chart and through
the restricting event, retaining its genuine appended record. -/
theorem ready_fiber {k : ℝ} (hk : ordinary k) (b : Steps) (i : BoundaryTurn) (hi : i.valid)
    (r : RecordCode) (hr : r=replayList k b (N42_1ListCode.decode r.1))
    (hw : (turnWord k i r).ready) :
    let P := (previous r).2.1.field k
    let Q := P.restrict {g | (next k i r g).1.2.2.2.2.2.1=false}
    Given Q (fun g=>(next k i r g).1) (nextActive k i r)
      (fun q=>(decodeWord q.2.2.2.2.1).field k) := by
  let P := (previous r).2.1.field k
  let w := turnWord k i r
  let test := i.test (decodeLog r.1)
  let E := {g | N42_1SampleClosed.cap k w test g≠⊤}
  have ht : Measurable test := hi.1.comp measurable_prodMk_left
  have hE : MeasurableSet E := ((N42_1SampleClosed.measurable_cap k w ht) (measurableSet_singleton ⊤)).compl
  let e := shiftEquiv ((i.θ-r.2.2.1)*chi k)
  have hmap : P.map e=w.field k := turned_field_map hk.1 i r
  have hmapQ : (P.restrict (e ⁻¹' E)).map e=(w.field k).restrict E := by
    rw [←Measure.restrict_map e.measurable hE,hmap]
  have hG := active_fiber_given hk b i hi r hr hw
  dsimp only at hG
  change Given ((w.field k).restrict E) _ _ _ at hG
  rw [←hmapQ] at hG
  have hG' := (N14_4.given_map_equiv e).1 hG
  have heq (g : HField) : shift (e g) (-(i.θ*chi k))=shift g (-r.2.2.1*chi k) := by
    change shift (shift g ((i.θ-r.2.2.1)*chi k)) (-(i.θ*chi k))=_
    rw [N21_2.shift_shift_window]
    congr 1
    ring
  have hEvent (g : HField) : event k i (unshifted r k g) =
      embed i (N42_1SampleClosed.event k w test (e g)) := by
    unfold event unshifted
    rw [if_pos ((ready_eq hw.1).2 hw),embed_sampled,heq]
  have hQ : {g | (next k i r g).1.2.2.2.2.2.1=false}=e ⁻¹' E := by
    ext g
    change (decide (duration (r,event k i (unshifted r k g))=⊤)=false) ↔ e g∈E
    rw [hEvent]
    change (decide ((N42_1LaunchClosedLaw.stage (N42_1SampleClosed.event k w test (e g))).life=⊤)=false) ↔ _
    rw [sampled_life_eq]
    simp [E]
  change Given (P.restrict {g | (next k i r g).1.2.2.2.2.2.1=false})
    (fun g=>(next k i r g).1) (nextActive k i r) _
  rw [hQ]
  apply RMk.given_congr hG' <;> apply ae_of_all <;> intro g
  · change update k (r,embed i (N42_1SampleClosed.event k w test (e g))) =
      update k (r,event k i (unshifted r k g))
    rw [hEvent]
  · change shift (N42_1FieldUpdate.field k ((r,embed i (N42_1SampleClosed.event k w test (e g))),
      shift (e g) (-(i.θ*chi k)))) (i.θ*chi k)=
      shift (N42_1FieldUpdate.field k ((r,event k i (unshifted r k g)),shift g (-r.2.2.1*chi k))) (i.θ*chi k)
    rw [heq,hEvent]

/-- The inactive finite fiber discloses a deterministic boundary step
and exactly the re-rooted word of the same distribution. -/
theorem walk_fiber {k : ℝ} (hk : 0<k) (i : BoundaryTurn) (hi : i.valid) (r : RecordCode)
    (hw : (turnWord k i r).ordered) (hn : ¬(turnWord k i r).ready) :
    let P := (previous r).2.1.field k
    let Q := P.restrict {g | (next k i r g).1.2.2.2.2.2.1=false}
    Given Q (fun g=>(next k i r g).1) (nextActive k i r)
      (fun q=>(decodeWord q.2.2.2.2.1).field k) := by
  letI : StandardBorelSpace RecordCode := standardBorelSpace_record
  let P := (previous r).2.1.field k
  let p : Input := (r,walkEvent k i r)
  have hEvent (g : HField) : event k i (unshifted r k g)=p.2 := by
    unfold event unshifted p
    rw [if_neg (fun h=>hn ((ready_eq hw).1 h))]
  have hR (g : HField) : (next k i r g).1=update k p := by
    change update k (r,event k i (unshifted r k g))=_
    rw [hEvent]
  have hA (g : HField) : nextActive k i r g =
      shift (N42_1FieldUpdate.field k (p,shift g (-r.2.2.1*chi k))) (i.θ*chi k) := by
    unfold nextActive next execute
    dsimp only
    rw [hEvent]
    rfl
  have hQ : {g | (next k i r g).1.2.2.2.2.2.1=false} =
      {g : HField | duration p≠⊤} := by
    ext g
    rw [mem_setOf_eq,hR]
    change decide (duration p=⊤)=false ↔ duration p≠⊤
    simp
  change Given (P.restrict {g | (next k i r g).1.2.2.2.2.2.1=false})
    (fun g=>(next k i r g).1) (nextActive k i r) _
  rw [hQ]
  by_cases hfin : duration p≠⊤
  · rw [show {g : HField | duration p≠⊤}=univ from by simp [hfin],Measure.restrict_univ]
    haveI : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw N4_1.hWin_adm'
      (N4_1.locInt_mean' k (previous r).2.1)
    have hm : P.map (nextActive k i r)=(nextWord k p).field k := by
      rw [funext hA]
      exact walk_fiber_map hk i r hw hfin
    have hK : (decodeWord (update k p).2.2.2.2.1).field k=P.map (nextActive k i r) := by
      rw [hm]
      change (decodeWord (encodeWord (nextWord k p))).field k=_
      rw [decode_encodeWord]
    exact RMk.given_congr (given_const_map P (update k p) (measurable_nextActive k i hi r) _ hK)
      (ae_of_all _ fun g=>(hR g).symm) EventuallyEq.rfl
  · rw [show {g : HField | duration p≠⊤}=∅ from by simp [hfin],Measure.restrict_empty]
    simp [Given]

end IGBlueprint.Lib.N42_1AdvanceFiber

