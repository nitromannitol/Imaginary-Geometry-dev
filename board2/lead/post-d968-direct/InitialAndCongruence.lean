import IGBlueprint.S42Continuation
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_1Proj
import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Lib.N21_2GivenPull
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N21_1DiskJointStop
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Outward
import Mathlib.Data.Finset.Card


/-! Before any instruction the retained history is deterministic and
its surviving open set is the original half-plane. The actual unshifted
field and all its scalar Gaussian laws are the prescribed ones. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1InitialLaw

open N42_1WordField N21_2 InteractingSLE

private theorem given_const {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Y) [IsProbabilityMeasure P] (x : X) :
    Given P (fun _ => x) id (fun _ => P) := by
  refine ⟨measurable_const.aemeasurable,measurable_id.aemeasurable,
    measurable_const.aemeasurable,ae_of_all _ fun _ => inferInstance,?_⟩
  intro A B hA hB
  by_cases hx : x∈A
  · simp [hx,lintegral_const]
  · simp [hx]

/-- The actual initialized field is the original field. -/
theorem initial_field (k : ℝ) (b : Steps) (g : HField) :
    (Outward.initial k b g).state.h = g := by
  change pullAdd hWin (fun z : ℂ => z+0) (fun _ => 0) g = g
  rw [show (fun z : ℂ => z+0)=id from funext fun z=>add_zero z,
    N21_2.pullAdd_id_restrict le_rfl,N21_2.restrictField_self]

/-- No point of the open half-plane lies in the initial singleton trace. -/
theorem initial_open (k : ℝ) (b : Steps) (g : HField) :
    H \ (Outward.initial k b g).state.past.finiteTrace = H := by
  apply sdiff_eq_left.2
  apply Set.disjoint_left.2
  intro z hz htrace
  change pt z ∈ (Curve.ofFun fun _ => realPt 0).trace at htrace
  rw [N5_2.trace_ofFun continuous_const.continuousOn] at htrace
  obtain ⟨t,ht,he⟩ := htrace
  have hz0 : z=0 := N9_2Path.pt_injective he.symm
  simpa [hz0,H] using hz

/-- All scalar laws of the actual original field, including nonzero mean. -/
theorem initial_scalar {b : Steps} (hb : b.valid) (φ : HTest) :
    b.law.map (fun g => g φ) = gaussianReal (regular hWin b.mean φ) (greenCov H φ φ).toNNReal := by
  have hmi : LocallyIntegrableOn b.mean H :=
    ContinuousOn.locallyIntegrableOn (fun z hz => ((steps_mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hG := N25_2.gff_gffLaw (zbAdmissible_of_subset_H (U:=hWin) subset_rfl) hmi
  let P := b.law
  let X (g : HField) := g φ-∫ z,b.mean z*φ z
  have hX : HasGaussianLaw X P := hG.2.2.gaussian.hasGaussianLaw_eval φ
  have hXm : Measurable X := hG.2.2.measurable φ
  have h0 : ∫ g,X g∂P=0 := hG.2.2.centered φ
  have hv : Var[X;P]=greenCov H φ φ := by
    rw [← covariance_self hXm.aemeasurable]
    exact hG.2.2.covariance_eq φ φ
  have hmap : P.map X=gaussianReal 0 (greenCov H φ φ).toNNReal := by
    rw [hX.map_eq_gaussianReal,h0,hv]
  have he : (fun g : HField => g φ) = (fun v : ℝ => v+∫ z,b.mean z*φ z) ∘ X := by
    funext g
    dsimp [X]
    ring
  rw [he,←Measure.map_map (by fun_prop : Measurable fun v : ℝ => v+∫ z,b.mean z*φ z) hXm,
    hmap,gaussianReal_map_add_const,zero_add,N25_2.regular_apply hmi]

/-- The complete frozen cut law at the deterministic initial record. -/
theorem initial_cutLaw {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) :
    Outward.cutLaw k b (Outward.initial k b) := by
  let P := b.law
  have hmi : LocallyIntegrableOn b.mean H :=
    ContinuousOn.locallyIntegrableOn (fun z hz => ((steps_mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  haveI : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw
    (zbAdmissible_of_subset_H (U:=hWin) subset_rfl) hmi
  let Z := Outward.info ∘ Outward.initial k b
  let z := Z 0
  have hZ : Z = fun _ => z := rfl
  have hZm : Measurable Z := by rw [hZ]; exact measurable_const
  have hA : ∀ g, H \ (Outward.initial k b g).state.past.finiteTrace = H := initial_open k b
  have hY : (fun g : HField => (Z g,(Outward.initial k b g).state.w,(Outward.initial k b g).state.last)) =
      fun _ => (z,b.word k 0 0,(0:ℝ)) := rfl
  have hactive : (fun g : HField => shift (Outward.initial k b g).state.h
      ((Outward.initial k b g).state.last*chi k)) = id := by
    funext g
    rw [initial_field]
    change shift g (0*chi k)=g
    rw [zero_mul,shift_zero_window]
  unfold Outward.cutLaw
  dsimp only
  change Recovers P id Z ∧ _
  refine ⟨⟨measurable_id.aemeasurable,fun _=>z,measurable_const,ae_of_all _ fun g=>congrFun hZ g |>.symm⟩,?_,?_,?_⟩
  · change Given (P.restrict {g : HField | false=false}) _ _ _
    rw [show {g : HField | false=false}=univ by simp,Measure.restrict_univ,hY,hactive]
    -- The conditional word reader is only evaluated at the constant record.
    apply N20_0.given_kernel_congr (given_const P (z,b.word k 0 0,(0:ℝ)))
    have hm : MeasurableSet {w : Word | w=b.word k 0 0} := by
      have he : {w : Word | w=b.word k 0 0} =
          N42_1OutwardCode.encodeWord ⁻¹' {N42_1OutwardCode.encodeWord (b.word k 0 0)} := by
        ext w
        constructor
        · intro h
          change w=b.word k 0 0 at h
          simp [h]
        · intro h
          have hd := congrArg N42_1OutwardCode.decodeWord (mem_singleton_iff.1 h)
          simpa only [N42_1OutwardCode.decode_encodeWord] using hd
      rw [he]
      exact N42_1OutwardCode.measurable_encodeWord (measurableSet_singleton _)
    have he : ∀ᵐ x ∂P.map (fun _ : HField => (z,b.word k 0 0,(0:ℝ))), x.2.1=b.word k 0 0 := by
      exact (ae_map_iff measurable_const.aemeasurable (measurable_snd.fst hm)).2
        (ae_of_all _ fun _=>rfl)
    filter_upwards [he] with x hx
    change P=(x.2.1).field k
    rw [hx,initial_word_law hb hk.1]
  · refine ⟨fun _=>regular hWin b.mean,⟨measurable_const.aemeasurable,?_ ,?_⟩,?_⟩
    · intro B hB
      by_cases h : regular hWin b.mean∈B
      · exact ⟨univ,MeasurableSet.univ,ae_of_all _ fun _=>by simp [h]⟩
      · exact ⟨∅,MeasurableSet.empty,ae_of_all _ fun _=>by simp [h]⟩
    · intro φ
      let K : Kernel _ HField := Kernel.const _ P
      have hGiven : Given P Z id K := by
        rw [hZ]
        exact given_const P z
      have hχ := condExp_readSigma_given hZm hGiven
        ((show Continuous cis by unfold cis;fun_prop).measurable.comp (measurable_distOn_apply φ))
        (fun g => (norm_cis (g φ)).le)
      filter_upwards [hχ] with g hg
      rw [hA g]
      change P[fun g => cis (g φ)|readSigma P Z] g = _
      rw [hg,show K (Z g)=P from Kernel.const_apply _ _]
      simpa only [Rat.cast_one,one_mul,one_pow] using
        gaussian_eval_char (InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg QuantumZipper.isOpen_H subset_rfl φ)
          (initial_scalar hb φ) (1:ℝ)
    · exact ae_of_all _ fun g=>by
        rw [hA g]
        exact ⟨b.mean,(steps_mean_spec hb).1,fun φ _=>N25_2.regular_apply hmi φ⟩
  · intro n v hv
    refine ⟨(N4_1.measurable_remainder v b.mean).aemeasurable,fun _=>some z,measurable_const,?_⟩
    apply ae_of_all
    intro g
    have hs : ∀ i, tsupport (v i)⊆H \ (Outward.initial k b g).state.past.finiteTrace := by
      rw [hA g]
      exact fun i=>(v i).tsupport_subset
    simp [hs,show Z g=z from congrFun hZ g]

end IGBlueprint.Lib.N42_1InitialLaw

#print axioms IGBlueprint.Lib.N42_1InitialLaw.initial_field
#print axioms IGBlueprint.Lib.N42_1InitialLaw.initial_open
#print axioms IGBlueprint.Lib.N42_1InitialLaw.initial_scalar
#print axioms IGBlueprint.Lib.N42_1InitialLaw.initial_cutLaw



/-! Almost-sure equality of outward cursors preserves the entire frozen
cut law, including its live restriction, completed read sigma field,
and safe-event observation with its unsafe outcome. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1CutLawCongr

private theorem recover_congr {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {R : X → HField} {A B : X → Y} (h : Recovers P R A)
    (he : A=ᵐ[P] B) : Recovers P R B := by
  obtain ⟨hm,F,hF,hEq⟩ := h
  exact ⟨hm,F,hF,hEq.trans he⟩

/-- All four clauses are invariant under equality under the original
full law; the restriction is changed by measure congruence. -/
theorem cutLaw_congr (k : ℝ) (b : Steps) {f g : HField → Outward}
    (he : f=ᵐ[b.law] g) (h : Outward.cutLaw k b f) : Outward.cutLaw k b g := by
  let P := b.law
  let Z (f : HField → Outward) := Outward.info ∘ f
  let Y (f : HField → Outward) := fun x => (Z f x,(f x).state.w,(f x).state.last)
  let X (f : HField → Outward) := fun x => shift (f x).state.h ((f x).state.last*chi k)
  let A (f : HField → Outward) := fun x => H \ (f x).state.past.finiteTrace
  let E (f : HField → Outward) : Set HField := {x | (f x).state.done=false}
  have hZ : Z f=ᵐ[P] Z g := he.mono fun x hx => congrArg Outward.info hx
  have hE : E f=ᵐ[P] E g := he.mono fun x hx => by simp only [E,mem_setOf_eq,hx]
  have hQ : P.restrict (E f)=P.restrict (E g) := Measure.restrict_congr_set hE
  have hY : Y f=ᵐ[P.restrict (E f)] Y g := ae_restrict_of_ae
    (he.mono fun x hx => by simp only [Y,Z,Function.comp_apply,hx])
  have hX : X f=ᵐ[P.restrict (E f)] X g := ae_restrict_of_ae
    (he.mono fun x hx => by simp only [X,hx])
  have hA : A f=ᵐ[P] A g := he.mono fun x hx => by simp only [A,hx]
  have hG := N21_1Pair.disk_readSigma_congr hZ
  obtain ⟨hRec,hGiven,⟨M,hMean,hHarm⟩,hProj⟩ := h
  refine ⟨recover_congr hRec hZ,?_,⟨M,?_,?_⟩,?_⟩
  · change Given (P.restrict (E g)) (Y g) (X g) (fun z=>z.2.1.field k)
    rw [←hQ]
    exact RMk.given_congr hGiven hY hX
  · change GreenGiven P (readSigma P (Z g)) id M (A g)
    rw [←hG]
    refine ⟨hMean.1,hMean.2.1,fun φ=>?_⟩
    exact (hMean.2.2 φ).trans (hA.mono fun x hx=>by rw [hx])
  · filter_upwards [hHarm,hA] with x hx hEq
    simpa only [←hEq] using hx
  · intro n v hv
    apply recover_congr (hProj n v hv)
    filter_upwards [hZ,hA] with x hz ha
    change (if ∀ i, tsupport (v i)⊆A f x then some (Z f x) else none) =
      if ∀ i, tsupport (v i)⊆A g x then some (Z g x) else none
    rw [ha,hz]

end IGBlueprint.Lib.N42_1CutLawCongr

#print axioms IGBlueprint.Lib.N42_1CutLawCongr.cutLaw_congr



/-! The final through instruction cannot be used at a finite threshold.
Hence the end of a complete program always has the actual done flag,
independently of all stochastic or boundary regularity arguments. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N42_1CompleteFlag

private theorem live_push_index {u : BoundaryPlan} {c : Outward} (hc : c.index<u.length)
    (d : SwitchState) (i : BoundaryTurn) (a : Option Stage) (s : Option Side) (τ L : ℝ≥0∞)
    (hLast : c.index+1=u.length → τ=⊤)
    (hd : (c.push d i a s τ L).state.done=false) : (c.push d i a s τ L).index<u.length := by
  change decide (min τ L=⊤)=false at hd
  change (if τ≤L then c.index+1 else c.index)<u.length
  by_cases ht : τ≤L
  · rw [if_pos ht]
    by_contra! hn
    have he : c.index+1=u.length := by omega
    have hτ := hLast he
    have hL : L=⊤ := top_le_iff.mp (hτ ▸ ht)
    simp [hτ,hL] at hd
  · rwa [if_neg ht]

/-- A complete instruction list has positive length. -/
theorem complete_nonempty {u : BoundaryPlan} (hu : u.complete) : 0<u.length := by
  obtain ⟨i,hi,hthrough⟩ := hu
  obtain ⟨v,rfl⟩ := List.getLast?_eq_some_iff.1 hi
  simp

/-- At the last index the chosen instruction is the literal through one. -/
theorem through_of_last {u : BoundaryPlan} (hu : u.complete) {n : ℕ} (hn : n+1=u.length)
    {i : BoundaryTurn} (hi : u[n]?=some i) : i.through := by
  obtain ⟨j,hj,ht⟩ := hu
  rw [List.getLast?_eq_getElem?,show u.length-1=n by omega,hi] at hj
  have he : i=j := Option.some.inj hj
  exact he.symm ▸ ht

/-- For a complete program, an unfinished new state still indexes a
remaining instruction. This uses the same literal push and test rules. -/
theorem live_step_index {k : ℝ} {u : BoundaryPlan} (hu : u.complete) {c : Outward}
    (hc : c.state.done=false → c.index<u.length)
    (hd : (Outward.step k u c).state.done=false) : (Outward.step k u c).index<u.length := by
  by_cases he : c.ended u
  · rw [Outward.step,if_pos he] at hd ⊢
    exact hc hd
  have hci : c.index<u.length := lt_of_not_ge (fun h=>he (Or.inr h))
  have hget : ∃ i, u[c.index]?=some i := ⟨u[c.index],List.getElem?_eq_getElem hci⟩
  obtain ⟨i,hi⟩ := hget
  have ht : c.index+1=u.length → i.through := fun h=>through_of_last hu h hi
  rw [Outward.step,if_neg he,hi] at hd ⊢
  by_cases hr : c.state.runs k i.θ
  · rw [if_pos hr] at hd ⊢
    unfold Outward.flow at hd ⊢
    exact live_push_index hci _ i _ _ _ _ (fun h=>(ht h).1 _ _) hd
  · rw [if_neg hr] at hd ⊢
    unfold Outward.goAlong at hd ⊢
    exact live_push_index hci _ i _ _ _ _ (fun h=>(ht h).2 _ _) hd

/-- Every unfinished stage still has an instruction to execute. -/
theorem live_atStage {k : ℝ} {b : Steps} {u : BoundaryPlan} (hu : u.complete) (h : HField) (n : ℕ) :
    (Outward.atStage k b u h n).state.done=false → (Outward.atStage k b u h n).index<u.length := by
  induction n with
  | zero => exact fun _=>complete_nonempty hu
  | succ n ih =>
    rw [Outward.atStage,Function.iterate_succ_apply']
    exact live_step_index hu ih

/-- In particular, a completed through program cannot terminate merely
by exhausting the instruction list while it is still live. -/
theorem done_of_ended {k : ℝ} {b : Steps} {u : BoundaryPlan} (hu : u.complete) (h : HField) (n : ℕ)
    (he : (Outward.atStage k b u h n).ended u) : (Outward.atStage k b u h n).state.done=true := by
  rcases he with he|he
  · exact he
  · by_contra hn
    have hf : (Outward.atStage k b u h n).state.done=false := by
      cases hdone : (Outward.atStage k b u h n).state.done <;> simp_all
    exact (not_le_of_gt (live_atStage hu h n hf)) he

end IGBlueprint.Lib.N42_1CompleteFlag

#print axioms IGBlueprint.Lib.N42_1CompleteFlag.done_of_ended



/-! The first completed index agrees with any later completed stage.
A finite rank for a geometric progress argument counts the remaining
instructions together with the unvisited original boundary vertices. -/

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Classical

namespace IGBlueprint.Lib.N42_1Result

/-- The literal program step is fixed after the recorded end. -/
theorem step_of_ended {k : ℝ} {u : BoundaryPlan} {c : Outward} (h : c.ended u) :
    c.step k u = c := by simp [Outward.step,h]

/-- A sufficiently late deterministic stage equals the frozen result,
provided it has ended. -/
theorem result_eq_atStage {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {n : ℕ}
    (hn : (Outward.atStage k b u h n).ended u) :
    Outward.result k b u h = Outward.atStage k b u h n := by
  let S : Set ℕ := {m | (Outward.atStage k b u h m).ended u}
  let m := Outward.count k b u h
  have hm : m∈S := Nat.sInf_mem ⟨n,hn⟩
  have hmn : m≤n := Nat.sInf_le (s:=S) hn
  have hfixed : (Outward.step k u) (Outward.atStage k b u h m) =
      Outward.atStage k b u h m := step_of_ended hm
  unfold Outward.result
  change Outward.atStage k b u h m = Outward.atStage k b u h n
  conv_rhs => rw [←Nat.sub_add_cancel hmn]
  unfold Outward.atStage
  rw [Function.iterate_add_apply]
  exact (Function.iterate_fixed hfixed (n-m)).symm

/-- Unvisited original vertices are read from the accumulated trace. -/
def unvisited (b : Steps) (c : Outward) : Finset ℝ :=
  b.changes.filter fun x => realPt x ∉ c.state.past.trace

/-- The rank counts only original vertices and the remaining instructions. -/
def rank (b : Steps) (u : BoundaryPlan) (c : Outward) : ℕ :=
  u.length-c.index+(unvisited b c).card

theorem unvisited_subset {b : Steps} {c d : Outward}
    (hcd : c.state.past.trace ⊆ d.state.past.trace) :
    unvisited b d ⊆ unvisited b c := by
  intro x hx
  have he := Finset.mem_filter.1 hx
  exact Finset.mem_filter.2 ⟨he.1,fun h => he.2 (hcd h)⟩

theorem rank_le {b : Steps} {u : BoundaryPlan} {c d : Outward}
    (hi : c.index≤d.index) (hcd : c.state.past.trace ⊆ d.state.past.trace) :
    rank b u d ≤ rank b u c :=
  Nat.add_le_add (Nat.sub_le_sub_left hi _) (Finset.card_le_card (unvisited_subset hcd))

/-- Using an instruction reduces the rank before the end of the program. -/
theorem rank_lt_of_index {b : Steps} {u : BoundaryPlan} {c d : Outward}
    (hc : c.index<u.length) (hi : c.index<d.index)
    (hcd : c.state.past.trace ⊆ d.state.past.trace) : rank b u d < rank b u c := by
  have hcard := Finset.card_le_card (unvisited_subset (b:=b) hcd)
  unfold rank
  omega

/-- An automatic boundary advance to an untouched original vertex
strictly reduces the rank, even if the current instruction is retained. -/
theorem rank_lt_of_vertex {b : Steps} {u : BoundaryPlan} {c d : Outward}
    (hi : c.index≤d.index) (hcd : c.state.past.trace ⊆ d.state.past.trace)
    {x : ℝ} (hx : x∈b.changes) (hc : realPt x∉c.state.past.trace)
    (hd : realPt x∈d.state.past.trace) : rank b u d < rank b u c := by
  have hsub := unvisited_subset (b:=b) hcd
  have hxc : x∈unvisited b c := Finset.mem_filter.2 ⟨hx,hc⟩
  have hxd : x∉unvisited b d := fun hx => (Finset.mem_filter.1 hx).2 hd
  have hstrict : unvisited b d ⊂ unvisited b c :=
    Finset.ssubset_iff_subset_ne.2 ⟨hsub,fun he => hxd (he.symm ▸ hxc)⟩
  exact Nat.add_lt_add_of_le_of_lt (Nat.sub_le_sub_left hi _) (Finset.card_lt_card hstrict)

theorem rank_bound (b : Steps) (u : BoundaryPlan) (c : Outward) :
    rank b u c ≤ u.length+b.changes.card := by
  exact Nat.add_le_add (Nat.sub_le _ _) (Finset.card_le_card (Finset.filter_subset _ _))

end IGBlueprint.Lib.N42_1Result

#print axioms IGBlueprint.Lib.N42_1Result.result_eq_atStage
#print axioms IGBlueprint.Lib.N42_1Result.rank_le
#print axioms IGBlueprint.Lib.N42_1Result.rank_lt_of_index
#print axioms IGBlueprint.Lib.N42_1Result.rank_lt_of_vertex
#print axioms IGBlueprint.Lib.N42_1Result.rank_bound



/-! A single deterministic bound on the length of the outward program
follows from the two-step progress condition along its actual stages.
The same deterministic stage then supplies the full result cut law. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1UniformTermination

open N42_1Result

/-- Progress along the actual sequence suffices for the termination
bound, including a step that holds an instruction through a threshold. -/
theorem uniform_end {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField}
    (hp : ∀ n, let c := Outward.atStage k b u h n
      let d := Outward.atStage k b u h (n+1)
      let e := Outward.atStage k b u h (n+2)
      ¬c.ended u → d.ended u ∨ rank b u d<rank b u c ∨ e.ended u ∨ rank b u e<rank b u c) :
    (Outward.atStage k b u h (2*(u.length+b.changes.card+1))).ended u := by
  let c := Outward.atStage k b u h
  let r (n : ℕ) := rank b u (c n)
  have hex (R : ℕ) : ∀ n, r n=R → ∃ m, m≤2*(R+1) ∧ (c (n+m)).ended u := by
    induction R using Nat.strong_induction_on with
    | h R ih =>
      intro n hn
      by_cases hdone : (c n).ended u
      · exact ⟨0,Nat.zero_le _,by simpa using hdone⟩
      rcases hp n hdone with hd|hd|he|he
      · exact ⟨1,by omega,hd⟩
      · have hlt : r (n+1)<R := by change rank b u (c (n+1))<R;simpa only [←hn] using hd
        obtain ⟨m,hm,hEnd⟩ := ih (r (n+1)) hlt (n+1) rfl
        refine ⟨1+m,by omega,?_⟩
        simpa only [Nat.add_assoc] using hEnd
      · exact ⟨2,by omega,he⟩
      · have hlt : r (n+2)<R := by change rank b u (c (n+2))<R;simpa only [←hn] using he
        obtain ⟨m,hm,hEnd⟩ := ih (r (n+2)) hlt (n+2) rfl
        refine ⟨2+m,by omega,?_⟩
        simpa only [Nat.add_assoc] using hEnd
  obtain ⟨m,hm,hEnd⟩ := hex (r 0) 0 rfl
  have hEnd' : (c m).ended u := by simpa only [zero_add] using hEnd
  let N := 2*(u.length+b.changes.card+1)
  have hmN : m≤N := by
    have hr : r 0≤u.length+b.changes.card := rank_bound b u (c 0)
    dsimp [N]
    omega
  have hf : Outward.step k u (c m)=c m := step_of_ended hEnd'
  have he : c N=c m := by
    conv_lhs => rw [←Nat.sub_add_cancel hmN]
    unfold c Outward.atStage
    rw [Function.iterate_add_apply]
    exact Function.iterate_fixed hf (N-m)
  change (c N).ended u
  rw [he]
  exact hEnd'

/-- The frozen result equals that one uniformly bounded stage almost
surely, so the cut law for all finite stages includes the final law. -/
theorem result_cutLaw {k : ℝ} {b : Steps} {u : BoundaryPlan}
    (hEnd : ∀ᵐ h ∂b.law, (Outward.atStage k b u h (2*(u.length+b.changes.card+1))).ended u)
    (hStage : ∀ n,Outward.cutLaw k b (fun h => Outward.atStage k b u h n)) :
    Outward.cutLaw k b (Outward.result k b u) := by
  let N := 2*(u.length+b.changes.card+1)
  have he : (fun h => Outward.atStage k b u h N)=ᵐ[b.law] Outward.result k b u :=
    hEnd.mono fun h hh=>(result_eq_atStage hh).symm
  exact N42_1CutLawCongr.cutLaw_congr k b he (hStage N)

end IGBlueprint.Lib.N42_1UniformTermination

#print axioms IGBlueprint.Lib.N42_1UniformTermination.uniform_end
#print axioms IGBlueprint.Lib.N42_1UniformTermination.result_cutLaw
