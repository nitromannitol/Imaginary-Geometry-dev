import IGBlueprint.Lib.N42_1AdvanceFiber
import IGBlueprint.Lib.N42_1RestrictedMix
import IGBlueprint.Lib.N21_2GivenPull
import IGBlueprint.Lib.N5_3MarkedWordKernel
import IGBlueprint.Lib.N25_2Plane

/-! The normalized active field law is stable through the next
disclosed outward step. The mixture is over the actual prior record,
with the finite/active restriction taken on the new record. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N42_1AdvanceMix

open N42_1OutwardCode N42_1RecordUpdate N42_1EventRead N42_1Iteration
open N42_1AdvanceFiber N42_1RecordReplay

theorem measurableSet_word_ordered : MeasurableSet {w : Word | w.ordered} := by
  have he : {w : Word | w.ordered} =
      ⋃ n : ℕ,⋃ m : ℕ,
        {w : Word | w.left.length=n ∧ w.right.length=m} ∩
          N2_3KK.encN n m ⁻¹' {v : InteractingSLE.Exist.Staged.WordData n m |
            InteractingSLE.IsOrderedForceWord v.1.1 v.1.2} := by
    ext w
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
    constructor
    · intro hw
      refine ⟨w.left.length,w.right.length,⟨rfl,rfl⟩,?_⟩
      rw [N2_3KK.encN_self]
      exact hw
    · rintro ⟨n,m,⟨hn,hm⟩,hw⟩
      subst n m
      rw [N2_3KK.encN_self] at hw
      exact hw
  rw [he]
  exact MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun m=>
    ((measurableSet_eq_fun (N2_3KK.measurable_length N2_3KK.measurable_left_get) measurable_const).inter
      (measurableSet_eq_fun (N2_3KK.measurable_length N2_3KK.measurable_right_get) measurable_const)).inter
      (N2_3KK.measurable_encN n m (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord n m))

/-- One Borel kernel suffices for all ordered words of all finite sizes. -/
theorem exists_record_kernel (k : ℝ) (hk : 0<k) :
    ∃ K : Kernel RecordCode HField, IsMarkovKernel K ∧
      ∀ r,(decodeWord r.2.2.2.2.1).ordered→K r=(decodeWord r.2.2.2.2.1).field k := by
  obtain ⟨L,hL,hLe⟩ := N5_3.exists_word_field_kernel k hk
  let W (r : RecordCode) := decodeWord r.2.2.2.2.1
  have hW : Measurable W := measurable_decodeWord.comp measurable_snd.snd.snd.snd.fst
  have hPr : MeasurableSet {r : RecordCode | IsProbabilityMeasure (L (W r))} := by
    simp only [isProbabilityMeasure_iff]
    exact measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp (hL.comp hW))
      measurable_const
  let K : Kernel RecordCode HField := ⟨fun r=>if IsProbabilityMeasure (L (W r)) then L (W r) else Measure.dirac 0,
    Measurable.ite hPr (hL.comp hW) measurable_const⟩
  have hK : IsMarkovKernel K := ⟨fun r=>by
    change IsProbabilityMeasure (if IsProbabilityMeasure (L (W r)) then L (W r) else Measure.dirac 0)
    split_ifs with h
    · exact h
    · infer_instance⟩
  refine ⟨K,hK,fun r hr=>?_⟩
  have hP : IsProbabilityMeasure ((W r).field k) :=
    N25_2.isProbabilityMeasure_gffLaw N4_1.hWin_adm' (N4_1.locInt_mean' k (W r))
  change (if IsProbabilityMeasure (L (W r)) then L (W r) else Measure.dirac 0)=_
  rw [hLe _ hr,if_pos hP]

/-- Feed the previously normalized field into the actual coded step,
then read the normalized new field using the actual recorded angle. -/
def advance (k : ℝ) (u : BoundaryPlan) (p : RecordCode×HField) : State :=
  step k u (unshifted p.1 k p.2)

def newRecord (k : ℝ) (u : BoundaryPlan) (p : RecordCode×HField) : RecordCode :=
  (advance k u p).1

def newActive (k : ℝ) (u : BoundaryPlan) (p : RecordCode×HField) : HField :=
  shift (advance k u p).2 ((newRecord k u p).2.2.1*chi k)

theorem measurable_advance (k : ℝ) (u : BoundaryPlan) (hu : u.valid) :
    Measurable (advance k u) := by
  apply (measurable_step k u hu).comp
  exact measurable_fst.prodMk (N25_2.measurable_shiftMap.comp
    (measurable_snd.prodMk ((measurable_fst.snd.snd.fst.neg.mul_const (chi k)))))

theorem measurable_newRecord (k : ℝ) (u : BoundaryPlan) (hu : u.valid) :
    Measurable (newRecord k u) := (measurable_advance k u hu).fst

theorem measurable_newActive (k : ℝ) (u : BoundaryPlan) (hu : u.valid) :
    Measurable (newActive k u) :=
  N25_2.measurable_shiftMap.comp ((measurable_advance k u hu).snd.prodMk
    ((measurable_newRecord k u hu).snd.snd.fst.mul_const (chi k)))

/-- Fixed prior-record conditional law, including no instruction (the
already-ended state is unchanged) and both types of new event. -/
theorem advance_fiber {k : ℝ} (hk : ordinary k) (b : Steps) (u : BoundaryPlan) (hu : u.valid)
    (r : RecordCode) (hr : r=replayList k b (N42_1ListCode.decode r.1))
    (ho : ∀ i,u[r.2.1]?=some i→(turnWord k i r).ordered)
    (hlive : r.2.2.2.2.2.1=false) :
    let P := (previous r).2.1.field k
    let Q := P.restrict {g | (newRecord k u (r,g)).2.2.2.2.2.1=false}
    Given Q (fun g=>newRecord k u (r,g)) (fun g=>newActive k u (r,g))
      (fun q=>(decodeWord q.2.2.2.2.1).field k) := by
  letI : StandardBorelSpace RecordCode := standardBorelSpace_record
  let P := (previous r).2.1.field k
  haveI : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw N4_1.hWin_adm'
    (N4_1.locInt_mean' k (previous r).2.1)
  have hhold (h : ∀ g : HField,advance k u (r,g)=unshifted r k g) :
      Given (P.restrict {g | (newRecord k u (r,g)).2.2.2.2.2.1=false})
        (fun g=>newRecord k u (r,g)) (fun g=>newActive k u (r,g))
        (fun q=>(decodeWord q.2.2.2.2.1).field k) := by
    have hR : (fun g=>newRecord k u (r,g))=fun _=>r := by
      funext g
      simp only [newRecord,h,unshifted]
    have hA : (fun g=>newActive k u (r,g))=id := by
      funext g
      unfold newActive newRecord
      rw [h]
      change shift (shift g (-r.2.2.1*chi k)) (r.2.2.1*chi k)=g
      rw [N21_2.shift_shift_window,neg_mul,neg_add_cancel,N21_2.shift_zero_window]
    have hS : {g : HField | (newRecord k u (r,g)).2.2.2.2.2.1=false}=univ :=
      eq_univ_of_forall fun g => by
        change (newRecord k u (r,g)).2.2.2.2.2.1=false
        rw [congrFun hR g]
        exact hlive
    rw [hS,hR,hA,Measure.restrict_univ]
    exact given_const_map P r measurable_id _ (by rw [Measure.map_id];rfl)
  by_cases hEnd : ended u r
  · exact hhold (fun g=>if_pos hEnd)
  cases hi : u[r.2.1]? with
  | none =>
    apply hhold
    intro g
    change step k u (unshifted r k g)=_
    unfold step
    rw [if_neg (show ¬ended u (unshifted r k g).1 from hEnd)]
    change atIndex k u (unshifted r k g) r.2.1=_
    unfold atIndex
    rw [hi]
  | some i =>
    have hvalid := hu.2.1 i (List.mem_of_getElem? hi)
    have hR (g : HField) : advance k u (r,g)=next k i r g := by
      change step k u (unshifted r k g)=_
      unfold step
      rw [if_neg (show ¬ended u (unshifted r k g).1 from hEnd)]
      change atIndex k u (unshifted r k g) r.2.1=_
      unfold atIndex
      rw [hi]
      rfl
    have hA : (fun g=>newActive k u (r,g))=nextActive k i r := by
      funext g
      have hθ : (next k i r g).1.2.2.1=i.θ := by
        change (event k i (unshifted r k g)).1=i.θ
        unfold event
        split_ifs <;> rfl
      unfold newActive newRecord nextActive
      rw [hR,hθ]
    change Given (P.restrict {g | (newRecord k u (r,g)).2.2.2.2.2.1=false})
      (fun g=>newRecord k u (r,g)) (fun g=>newActive k u (r,g)) _
    have hR' : (fun g=>newRecord k u (r,g))=fun g=>(next k i r g).1 := funext fun g=>congrArg Prod.fst (hR g)
    have hS : {g : HField | (newRecord k u (r,g)).2.2.2.2.2.1=false}=
        {g | (next k i r g).1.2.2.2.2.2.1=false} := by
      ext g
      rw [mem_setOf_eq,mem_setOf_eq,congrFun hR' g]
    rw [hS,hR',hA]
    by_cases hw : (turnWord k i r).ready
    · exact ready_fiber hk b i hvalid r hr hw
    · exact walk_fiber hk.1 i hvalid r (ho i hi) hw

end IGBlueprint.Lib.N42_1AdvanceMix

