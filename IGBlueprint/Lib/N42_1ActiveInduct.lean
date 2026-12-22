import IGBlueprint.Lib.N42_1AdvanceTransfer
import IGBlueprint.Lib.N42_1RefineObservation
import IGBlueprint.Lib.N42_1StateInvariant

/-! The actual finite normalized active law is carried through the
same coded iteration. The only discarded old fibers are completed
infinite states, which can never become live again. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ActiveInduct
open N42_1RefineObservation N42_1AdvanceTransfer N42_1AdvanceMix N42_1AdvanceFiber
open N42_1OutwardCode N42_1RecordUpdate N42_1RecordReplay N42_1Iteration
open N42_1StateInvariant N42_1LaunchSpec

def ActiveLaw (k : ℝ) (b : Steps) (u : BoundaryPlan) (n : ℕ) : Prop :=
  let R := fun g=>(atStage k b u g n).1
  Given (b.law.restrict {g | (R g).2.2.2.2.2.1=false}) R
    (fun g=>normalized k b (R g,g)) (fun r=>(decodeWord r.2.2.2.2.1).field k)

theorem next_active {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    (hu : u.valid) [IsProbabilityMeasure b.law] {n : ℕ}
    (hState : ∀ᵐ g∂b.law,GoodState k b u (atStage k b u g n) (Outward.atStage k b u g n))
    (hState' : ∀ᵐ g∂b.law,GoodState k b u (atStage k b u g (n+1)) (Outward.atStage k b u g (n+1)))
    (hOld : ActiveLaw k b u n) : ActiveLaw k b u (n+1) := by
  let P := b.law
  let R (g : HField) := (atStage k b u g n).1
  let R' (g : HField) := (atStage k b u g (n+1)).1
  let G (g : HField) := normalized k b (R g,g)
  let A := {g : HField | (R g).2.2.2.2.2.1=false}
  let A' := {g : HField | (R' g).2.2.2.2.2.1=false}
  let Q := P.restrict A
  letI : StandardBorelSpace RecordCode := standardBorelSpace_record
  have hR : Measurable R := (measurable_atStage k b u hu n).fst
  have hR' : Measurable R' := (measurable_atStage k b u hu (n+1)).fst
  have hG : Measurable G := (measurable_normalized k b).comp (hR.prodMk measurable_id)
  have hA : MeasurableSet A := hR.snd.snd.snd.snd.snd.fst (measurableSet_singleton false)
  have hA' : MeasurableSet A' := hR'.snd.snd.snd.snd.snd.fst (measurableSet_singleton false)
  have hStep (g : HField) : step k u (atStage k b u g n)=atStage k b u g (n+1) := by
    unfold atStage
    rw [Function.iterate_succ_apply']
  have hUnshift (g : HField) : unshifted (R g) k (G g)=atStage k b u g n := by
    refine Prod.ext rfl ?_
    change shift (shift (N42_1Replay.replay k b ((R g).1,g)) ((R g).2.2.1*chi k)) (-(R g).2.2.1*chi k)=_
    rw [N21_2.shift_shift_window,show (R g).2.2.1*chi k+ -(R g).2.2.1*chi k=0 by ring,
      N21_2.shift_zero_window,←N42_1Replay.atStage_replay k b u g n]
  have hC (g : HField) : newRecord k u (R g,G g)=R' g := by unfold newRecord advance;rw [hUnshift,hStep]
  have hGA (g : HField) : newActive k u (R g,G g)=normalized k b (R' g,g) := by
    unfold newActive advance normalized
    rw [hUnshift,hStep,hC,N42_1Replay.atStage_replay k b u g (n+1)]
  have hSub : A'⊆A := by
    intro g hg
    by_contra hn
    have hd : (R g).2.2.2.2.2.1=true := by cases h : (R g).2.2.2.2.2.1 <;> simp_all [A]
    have hEnd : ended u (R g) := Or.inl hd
    have he : R' g=R g := by
      rw [←hC]
      unfold newRecord advance
      rw [hUnshift,step,if_pos hEnd]
    change (R' g).2.2.2.2.2.1=false at hg
    rw [he] at hg
    exact hn hg
  have hLive : ∀ᵐ g∂Q,(R g).2.2.2.2.2.1=false := ae_restrict_mem hA
  have hReplay : ∀ᵐ r∂Q.map R,r=replayList k b (N42_1ListCode.decode r.1) :=
    AeFactor.ae_map_of_ae hR (ae_of_all _ fun g=>atStage_replay k b u g n)
  have hOrder : ∀ᵐ r∂Q.map R,∀ i,u[r.2.1]?=some i→(N42_1EventRead.turnWord k i r).ordered := by
    apply AeFactor.ae_map_of_ae hR
    filter_upwards [ae_restrict_of_ae hState,hLive] with g hg hl i hi
    have hm := hg.matched.1
    have h := (hg.geometry.live (hm.2.2.2.2.2.1.symm.trans hl)).2.2.2.1
    rw [turn_matches (k:=k) (i:=i) hm]
    exact N42_1Angle.turn_ordered h _
  have hNewOrder : ∀ᵐ g∂Q,(newRecord k u (R g,G g)).2.2.2.2.2.1=false→
      (decodeWord (newRecord k u (R g,G g)).2.2.2.2.1).ordered := by
    filter_upwards [ae_restrict_of_ae hState'] with g hg hl
    rw [hC] at hl ⊢
    have hm := hg.matched.1
    rw [hm.2.2.2.2.1,decode_encodeWord]
    exact (hg.geometry.live (hm.2.2.2.2.2.1.symm.trans hl)).2.2.2.1
  have hNext := given_next_active ⟨hk.1,hk.2.le⟩ b u hu hR hG hOld hLive hReplay hOrder hNewOrder
  have hEq : Q.restrict {g | (newRecord k u (R g,G g)).2.2.2.2.2.1=false}=P.restrict A' := by
    rw [show {g | (newRecord k u (R g,G g)).2.2.2.2.2.1=false}=A' by ext g;simp only [A',mem_setOf_eq,hC]]
    rw [show Q=P.restrict A from rfl,Measure.restrict_restrict hA',inter_eq_left.2 hSub]
  change Given (Q.restrict {g | (newRecord k u (R g,G g)).2.2.2.2.2.1=false}) _ _ _ at hNext
  rw [hEq] at hNext
  change Given (P.restrict A') R' (fun g=>normalized k b (R' g,g)) _
  exact RMk.given_congr hNext (ae_of_all _ hC) (ae_of_all _ hGA)

end IGBlueprint.Lib.N42_1ActiveInduct

#print axioms IGBlueprint.Lib.N42_1ActiveInduct.next_active
