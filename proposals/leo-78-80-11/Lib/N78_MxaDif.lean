import IGBlueprint.Lib.N78_MxaSym
import IGBlueprint.Lib.N78_MhdDif

/-!
# Node 78.1: `held_diff` from `pair_symm` on the tests only (FR78M)

`held_diff_of'`: the words of `held_diff`, with `PairSymmTests` and `MatchAe` in the place of `AgreeOff`, `AgreeBoundary`, `PairHarmonic`,
`PairHarmonicSecond` of `N78_Mhd.held_diff_of`. The proof is that of `N78_MhdDif` with the mean by cases `pairMean p Landed`; on a success both
crossings land in their receivers, so there the mean by cases is `pairValue p I false` and the measurability of `N78_Mhd.near_meas` is used unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxa

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

/-- The crossings of a success cross. -/
theorem trial_crossing {e : Exp} {δ : Decor} {u D : ℝ} {x : DirectedPair} {γ : Ray × Ray} {v : ℝ} (h : (trialMap e δ u D x γ v).test = true) :
    (trialMap e δ u D x γ v).data.crossing (trialMap e δ u D x γ v).crossing := by
  have hS := (trial_test δ u D x γ v).1 h
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ v := by
    unfold trialMap; rw [dite_eq_left hS]
  obtain ⟨-, ⟨-, -, hex, -, -⟩, -⟩ := hS.2
  obtain ⟨-, -, -, -, -, -, hB₀⟩ : cutProp (obs e δ x γ) x _ (cut (obs e δ x γ) x _) := Classical.epsilon_spec hex
  rw [hT]
  exact (Classical.epsilon_spec hB₀).1

/-- `N78_Mhd.Near` for the mean by cases. -/
def NearM (p : PairParameters) (j : Bool) (z : Seen) (B : Curve) : Prop :=
  LocallyIntegrable fun x => pairMean p Landed (z.1, pairAt j z.2.2 B) x - heldValue p z.1 z.2.2 (!j) x

/-- On a trial whose crossings cross the two are the same. -/
theorem nearM_trial (p : PairParameters) (j : Bool) (T : OuterTrial) (hc : T.data.crossing T.crossing) :
    NearM p j (seenOf j T) (pr T.crossing (!j)) = Near p j (seenOf j T) (pr T.crossing (!j)) := by
  have hT : (T.data, T.crossing) ∈ Landed := hc.2.1
  show (LocallyIntegrable fun x => pairMean p Landed (T.data, pairAt j (pr T.crossing j) (pr T.crossing (!j))) x - _) =
    (LocallyIntegrable fun x => pairValue p T.data false (pairAt j (pr T.crossing j) (pr T.crossing (!j))) x - _)
  rw [pairAt_pr]
  simp only [pairMean, hT, ↓reduceIte]

section Moving

variable {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) {δ : Decor}
  (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) {J : Measure DirectedPair} (hJ : J = P) {e : Exp}
  {S : Source p J e} {D : ℝ} (hae : AEMeasurable (S.trial δ u D) S.μ) {j : Bool} {ρ : Measure Seen}
  {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ)

include hp hP hu hm ht hJ hae hML in
/-- In almost every slice, for almost EVERY moving path, the mean by cases differs from the held one by a locally integrable function. -/
theorem slice_diffM (hC1 : ChambersExist) (hC2 : CorrCell) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq) (hC6 : HeldTrace)
    (hsym : PairSymmTests) (hmatch : MatchAe) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2), NearM p j z B := by
  filter_upwards [corr_int hp hP hu hm ht hJ hae hML hC1 hC2 hC3 hC4 hC5 hC6,
    pairMean_split hp hP hu hm ht hJ S D hae j hML hsym hmatch] with z h1 h2 hpos
  filter_upwards [h1 hpos, h2 hpos] with B h3 h4
  refine local_congr ?_ h3
  filter_upwards [h4] with x hx
  rw [hx]
  exact (add_sub_cancel_left (heldValue p z.1 z.2.2 (!j) x) _).symm

include hp hP hu hm ht hJ hae in
theorem nearM_meas (hM : HeldMeasurable) (hM' : PairMeasurable) (hS : SeenSuccess) (j : Bool) :
    NullMeasurableSet {ω | NearM p j (shown hae j ω).1 (shown hae j ω).2} (S.μ.restrict (won hae)) := by
  refine (near_meas hp hP hu hm ht hJ hae hM hM' hS j).congr ?_
  have h : ∀ᵐ ω ∂S.μ.restrict (won hae), (hae.mk _ ω).data.crossing (hae.mk _ ω).crossing := by
    rw [ae_restrict_iff' (won_meas hae)]
    filter_upwards [hae.ae_eq_mk] with ω h1 h2
    rw [← h1]
    exact trial_crossing (by show (S.trial δ u D ω).test = true; rw [h1]; exact h2)
  filter_upwards [h] with ω hω
  exact (nearM_trial p j _ hω).symm

include hp hP hu hm ht hJ hae in
/-- `N78_Mhd.sample_diff`, from the symmetry on the tests. -/
theorem sample_diffM (hC1 : ChambersExist) (hC2 : CorrCell) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq) (hC6 : HeldTrace)
    (hsym : PairSymmTests) (hmatch : MatchAe) (hM : HeldMeasurable) (hM' : PairMeasurable)
    (hS : SeenSuccess) {j : Bool} {ρ : Measure Seen} {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Near p j (seenOf j (S.trial δ u D ω)) (pr (S.trial δ u D ω).crossing (!j)) := by
  have h := sample_ae hae hML (NearM p j) (nearM_meas hp hP hu hm ht hJ hae hM hM' hS j)
    (slice_diffM hp hP hu hm ht hJ hae hML hC1 hC2 hC3 hC4 hC5 hC6 hsym hmatch)
  filter_upwards [h] with ω h1 h2
  have hc : (S.trial δ u D ω).data.crossing (S.trial δ u D ω).crossing := trial_crossing h2
  exact (nearM_trial p j (S.trial δ u D ω) hc) ▸ h1 h2

end Moving

/-- **The words of `held_diff`**, from `pair_symm` on the tests. -/
theorem held_diff_of' (hG : CrossLaw) (hF : HeldFree) (hC1 : ChambersExist) (hC2 : CorrCell) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq)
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
    filter_upwards [sample_diffM hp hP hu hm' ht' hJ hae hC1 hC2 hC3 hC4 hC5 hC6 hsym hmatch hM hM' hS h] with ω h1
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

end IGBlueprint.Lib.N78_Mxa
