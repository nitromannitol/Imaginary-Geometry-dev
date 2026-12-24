import IGBlueprint.Lib.N78_MxdAsm
import IGBlueprint.Lib.N78_MxaDif

/-!
# Node 78.1: the assembly of FR78M over `corr_cell`, repaired

ADAPTED COPIES of `slice_diffM`, `sample_diffM`, `held_diff_of'` (N78_MxaDif) without the hypothesis `CorrCell`. Nothing else is changed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxd

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mxa

section Moving

variable {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) {δ : Decor}
  (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) {J : Measure DirectedPair} (hJ : J = P) {e : Exp}
  {S : Source p J e} {D : ℝ} (hae : AEMeasurable (S.trial δ u D) S.μ) {j : Bool} {ρ : Measure Seen}
  {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ)

include hp hP hu hm ht hJ hae hML in
/-- In almost every slice, for almost EVERY moving path, the mean by cases differs from the held one by a locally integrable function. -/
theorem slice_diffM (hC1 : ChambersExist) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq) (hC6 : HeldTrace)
    (hsym : PairSymmTests) (hmatch : MatchAe) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2), NearM p j z B := by
  filter_upwards [corr_int hp hP hu hm ht hJ hae hML hC1 hC3 hC4 hC5 hC6,
    pairMean_split hp hP hu hm ht hJ S D hae j hML hsym hmatch] with z h1 h2 hpos
  filter_upwards [h1 hpos, h2 hpos] with B h3 h4
  refine local_congr ?_ h3
  filter_upwards [h4] with x hx
  rw [hx]
  exact (add_sub_cancel_left (heldValue p z.1 z.2.2 (!j) x) _).symm

include hp hP hu hm ht hJ hae in
/-- `N78_Mhd.sample_diff`, from the symmetry on the tests. -/
theorem sample_diffM (hC1 : ChambersExist) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq) (hC6 : HeldTrace)
    (hsym : PairSymmTests) (hmatch : MatchAe) (hM : HeldMeasurable) (hM' : PairMeasurable)
    (hS : SeenSuccess) {j : Bool} {ρ : Measure Seen} {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Near p j (seenOf j (S.trial δ u D ω)) (pr (S.trial δ u D ω).crossing (!j)) := by
  have h := sample_ae hae hML (NearM p j) (nearM_meas hp hP hu hm ht hJ hae hM hM' hS j)
    (slice_diffM hp hP hu hm ht hJ hae hML hC1 hC3 hC4 hC5 hC6 hsym hmatch)
  filter_upwards [h] with ω h1 h2
  have hc : (S.trial δ u D ω).data.crossing (S.trial δ u D ω).crossing := trial_crossing h2
  exact (nearM_trial p j (S.trial δ u D ω) hc) ▸ h1 h2

end Moving

/-- **The words of `held_diff`**, from `pair_symm` on the tests. -/
theorem held_diff_of' (hG : CrossLaw) (hF : HeldFree) (hC1 : ChambersExist) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq)
    (hC6 : HeldTrace) (hsym : PairSymmTests) (hmatch : MatchAe) (hM : HeldMeasurable) (hM' : PairMeasurable)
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
    filter_upwards [sample_diffM hp hP hu hm' ht' hJ hae hC1 hC3 hC4 hC5 hC6 hsym hmatch hM hM' hS h] with ω h1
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

end IGBlueprint.Lib.N78_Mxd
