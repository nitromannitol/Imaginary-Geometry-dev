import IGBlueprint.Lib.N78_MxdCor
import IGBlueprint.Lib.N78_MudDif

/-!
# Node 78.1: the assembly over `corr_cell`, repaired

ADAPTED COPIES of `corr_int`, `slice_diff` (N78_MhdInt), `sample_diff`, `held_diff_of` (N78_MhdDif), `DiffParts`, `held_diff_laws`, `held_diff_parts`
(N78_MudDif). The hypothesis `CorrCell` is gone: `corr_int` uses the theorem `corr_cell`, whose order of the pair comes from `slice_ok`. Nothing else is
changed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxd

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

section Moving

variable {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) {δ : Decor}
  (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) {J : Measure DirectedPair} (hJ : J = P) {e : Exp}
  {S : Source p J e} {D : ℝ} (hae : AEMeasurable (S.trial δ u D) S.μ) {j : Bool} {ρ : Measure Seen}
  {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ)

include hp hP hu hm ht hJ hae hML in
/-- **The correction by the moving path is locally integrable.** -/
theorem corr_int (hC1 : ChambersExist) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq) (hC6 : HeldTrace) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (cellCorr p z.1 z.2.2 (!j) B) := by
  have hT := succ_rho hae hML (fun z => z.2.1.trace ∩ z.1.region = inRegion z.1 z.2.2 ∩ z.1.region) (hC6 p P hp hP u hu δ hm ht J hJ e S D j)
  filter_upwards [rho_facts hae hML, hT, hC1 p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML, slice_ok hae hML] with z hz hF hc hok hpos
  obtain ⟨hI, hA⟩ := hz hpos
  have hF := hF hpos
  obtain ⟨C, ch, hC⟩ := hc hpos
  have := C.countable
  have := hML.2.1 (z.1, z.2.2)
  obtain ⟨M, hM⟩ := hC4 p hp z.1 hI z.2.2 (!j) hA.1
  obtain ⟨K, hK⟩ := hC5 p.q hp.1 M
  have hN := fun i => hK (C.w i) (C.ready i) (hM _ (hC i).1 _ (hC i).2.2.2.2.1) (C.S i) (C.closed i)
  choose N hNm hNae hNb using hN
  refine cells_locallyIntegrable C _ N hNm K (fun i w hw => by rw [C.law i]; exact hNb i w hw) ?_
  have hXa : ∀ᵐ B ∂κ (z.1, z.2.2), ∀ i, C.X i B = cellPiece z.1 (ch i) B := ae_all_iff.2 fun i => (hC i).2.2.2.2.2
  have hNB : ∀ᵐ B ∂κ (z.1, z.2.2), ∀ i, ∀ᵐ w ∂volume.restrict QuantumZipper.H,
      N i (C.X i B, w) = flowMean p.q (C.w i) (C.X i B) w - (C.w i).mean p.q w :=
    ae_all_iff.2 fun i => ae_of_ae_map (C.meas i).aemeasurable (by rw [C.law i]; exact hNae i)
  have hB : ∀ᵐ B ∂κ (z.1, z.2.2), z.1.ordered (if !j then (z.2.2, B) else (B, z.2.2)) := by
    filter_upwards [hok hpos] with B o
    have o' := o.2.1
    cases j <;> exact o'
  filter_upwards [corr_cell p hp _ hI _ _ hA.1 C ch hC hB, hC3 p hp _ hI j _ _ hA hF z.1.outer C ch hC, hXa, hNB] with B hcell hoff hX hNB
  refine ⟨fun i => ?_, hoff⟩
  filter_upwards [hcell i, ae_chart C i _ (hNB i)] with x h1 h2
  rw [h1, h2, hX i]

include hp hP hu hm ht hJ hae hML in
/-- **In almost every slice the mean off both paths differs from the held one by a locally integrable function.** -/
theorem slice_diff (hC1 : ChambersExist) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq) (hC6 : HeldTrace)
    (hA1 : AgreeOff) (hA2 : AgreeBoundary) (hA3 : PairHarmonic) (hA4 : PairHarmonicSecond) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2),
      LocallyIntegrable fun x => pairValue p z.1 false (pairAt j z.2.2 B) x - heldValue p z.1 z.2.2 (!j) x := by
  filter_upwards [corr_int hp hP hu hm ht hJ hae hML hC1 hC3 hC4 hC5 hC6, pair_same hp hP hu hm ht hJ hae hML hA1 hA2 hA3 hA4] with z h1 h2 hpos
  filter_upwards [h1 hpos, h2 hpos] with B h3 h4
  refine local_congr ?_ h3
  cases j
  · exact Eventually.of_forall fun x => (add_sub_cancel_left (heldValue p z.1 z.2.2 true x) _).symm
  · filter_upwards [h4] with x hx
    rw [hx]
    exact (add_sub_cancel_left (heldValue p z.1 z.2.2 false x) _).symm

include hp hP hu hm ht hJ hae in
/-- On almost every success the mean off both paths differs from the held one by a locally integrable function. -/
theorem sample_diff (hC1 : ChambersExist) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq) (hC6 : HeldTrace)
    (hA1 : AgreeOff) (hA2 : AgreeBoundary) (hA3 : PairHarmonic) (hA4 : PairHarmonicSecond) (hM : HeldMeasurable) (hM' : PairMeasurable)
    (hS : SeenSuccess) {j : Bool} {ρ : Measure Seen} {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Near p j (seenOf j (S.trial δ u D ω)) (pr (S.trial δ u D ω).crossing (!j)) :=
  sample_ae hae hML (Near p j) (near_meas hp hP hu hm ht hJ hae hM hM' hS j)
    (slice_diff hp hP hu hm ht hJ hae hML hC1 hC3 hC4 hC5 hC6 hA1 hA2 hA3 hA4)

end Moving

/-- **The words of `held_diff`**, from open statements in their exact words. -/
theorem held_diff_of (hG : CrossLaw) (hF : HeldFree) (hC1 : ChambersExist) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq)
    (hC6 : HeldTrace) (hA1 : AgreeOff) (hA2 : AgreeBoundary) (hA3 : PairHarmonic) (hA4 : PairHarmonicSecond) (hM : HeldMeasurable) (hM' : PairMeasurable)
    (hS : SeenSuccess) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (fun x =>
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) := by
  have hm' : ∀ e, Measurable (plain δ e) := hm
  have ht' : TrueData p P (plain δ) := ht
  have hf : Measurable (plain δ).field := measurable_const
  have hae : AEMeasurable (S.trial (plain δ) u D) S.μ := trial_measurable p P J hp hP u hu hJ e S (plain δ) hm' hf D
  have hR : IsFiniteMeasure (S.R (plain δ) u D) := by unfold Source.R; infer_instance
  have hML : ∀ j : Bool, ∃ ρ κ, MovingLaw p (S.R (plain δ) u D) j ρ κ := fun j => by
    obtain ⟨ρ0, κ, hρ, hκ, hκm, hlaw, hflow⟩ := hG p P hp hP u hu (plain δ) hm' hf ht' J hJ e S D hae j
    obtain ⟨h, hh, ha, hfree⟩ := hF p P hp hP u hu (plain δ) hm' hf ht' J hJ e S D hae j
    obtain ⟨ρ, h'⟩ := movingLaw_of_cross p (S.R (plain δ) u D) j ρ0 κ hκ hκm hlaw hflow h hh ha hfree
    exact ⟨ρ, κ, h'⟩
  have key : ∀ j : Bool, ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → LocallyIntegrable fun x =>
      pairValue p (S.trial δ u D ω).data false (S.trial δ u D ω).crossing x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x := fun j => by
    obtain ⟨ρ, κ, h⟩ := hML j
    filter_upwards [sample_diff hp hP hu hm' ht' hJ hae hC1 hC3 hC4 hC5 hC6 hA1 hA2 hA3 hA4 hM hM' hS h] with ω h1
    have h2 : S.trial (plain δ) u D ω = withField (S.trial (plain δ) u D ω).field (S.trial δ u D ω) := plain_trial e δ u D _ _ _
    rw [near_trial, h2] at h1
    exact h1
  filter_upwards [key j, key (!j)] with ω h1 h2 h3
  have h4 := (h2 h3).sub (h1 h3)
  have e1 : (fun x => heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) =
      (fun x => pairValue p (S.trial δ u D ω).data false (S.trial δ u D ω).crossing x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) (!!j) x) -
      fun x => pairValue p (S.trial δ u D ω).data false (S.trial δ u D ω).crossing x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x := by
    funext x
    rw [Bool.not_not]
    exact (sub_sub_sub_cancel_left _ _ _).symm
  rw [e1]; exact h4

/-- What `held_diff` still takes from the node. -/
structure DiffParts : Prop where
  chambers : ChambersExist
  off : CorrOff
  cum : CumBound
  trace : HeldTrace
  boundary : AgreeBoundary
  harm : PairHarmonic
  harm' : PairHarmonicSecond
  meas : HeldMeasurable
  meas' : PairMeasurable
  seen : SeenSuccess

/-- **`held_diff`** from the open parts and the two moving laws of the trial. -/
theorem held_diff_laws (H : DiffParts) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hML : ∀ j : Bool, ∃ ρ κ, MovingLaw p (S.R (plain δ) u D) j ρ κ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (fun x =>
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) := by
  have hm' : ∀ e, Measurable (plain δ e) := hm
  have ht' : TrueData p P (plain δ) := ht
  have hae : AEMeasurable (S.trial (plain δ) u D) S.μ := trial_measurable p P J hp hP u hu hJ e S (plain δ) hm' measurable_const D
  have key : ∀ j : Bool, ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → LocallyIntegrable fun x =>
      pairValue p (S.trial δ u D ω).data false (S.trial δ u D ω).crossing x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x := fun j => by
    obtain ⟨ρ, κ, h⟩ := hML j
    filter_upwards [sample_diff hp hP hu hm' ht' hJ hae H.chambers H.off H.cum N78_Mud.flowSq H.trace N78_Mud.agreeOff H.boundary H.harm H.harm'
      H.meas H.meas' H.seen h] with ω h1
    have h2 : S.trial (plain δ) u D ω = withField (S.trial (plain δ) u D ω).field (S.trial δ u D ω) := plain_trial e δ u D _ _ _
    rw [near_trial, h2] at h1
    exact h1
  filter_upwards [key j, key (!j)] with ω h1 h2 h3
  have h4 := (h2 h3).sub (h1 h3)
  have e1 : (fun x => heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) =
      (fun x => pairValue p (S.trial δ u D ω).data false (S.trial δ u D ω).crossing x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) (!!j) x) -
      fun x => pairValue p (S.trial δ u D ω).data false (S.trial δ u D ω).crossing x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x := by
    funext x
    rw [Bool.not_not]
    exact (sub_sub_sub_cancel_left _ _ _).symm
  rw [e1]; exact h4

/-- The same from `CrossLaw` and `HeldFree`. -/
theorem held_diff_parts (H : DiffParts) (hG : CrossLaw) (hF : HeldFree) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (fun x =>
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) :=
  held_diff_of hG hF H.chambers H.off H.cum N78_Mud.flowSq H.trace N78_Mud.agreeOff H.boundary H.harm H.harm' H.meas H.meas' H.seen
    p P hp hP u hu δ hm ht J hJ e S D j

end IGBlueprint.Lib.N78_Mxd
