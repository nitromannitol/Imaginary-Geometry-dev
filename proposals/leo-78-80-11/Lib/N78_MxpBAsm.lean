import IGBlueprint.Lib.N78_MxdAsmM
import IGBlueprint.Lib.N78_MxpCLaw
import IGBlueprint.Lib.N78_MxpBOff
import IGBlueprint.Lib.N78_MxpBHtr
import IGBlueprint.Lib.N78_MxcCum
import IGBlueprint.Lib.N78_MuaEnd
import IGBlueprint.Lib.N78_MucEnd

/-!
# Node 78.1: `held_diff` with everything put in which is proved

`HeldMeasurable` is not used: `held_aemeasurable` is proved with two more clauses (`stubMark`, a proper full path), which hold on every success (`trial_clauses`).
So `held_joint`, `near_meas` (N78_MhdDif) and `nearM_meas` (N78_MxaDif) are repeated here from that theorem, with their proofs unchanged otherwise.
The cell correction is the earlier ones `corr_cell` with the order of the pair (N78_MxdAsm, N78_MxdAsmM).

* `held_diff_boundary`: from `AgreeBoundary` and the two moving laws of the trial.
* `held_diff_tests`: from `PairSymmTests`, `MatchAe` (FR78M) and the two moving laws, without `AgreeOff`, `AgreeBoundary` and the harmonic parts.
Both have the hypothesis `SeenSuccess`, which is proved (`N78_Muc.seenSuccess`); it is put in in `N78_MxpBEnd`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

/-- **`chamberWord_cum_bound`** in the words of `N78_MhdWrd`. -/
theorem cumBound : CumBound := fun p hp I hI A second hA => chamberWord_cum_bound p hp I hI A second hA

/-- **`pair_harmonic`** in the words of `N78_MhdWrd`. -/
theorem pairHarmonic : PairHarmonic := fun _ hp I hI X hX h1 h2 => N78_Mua.pair_harmonic_end hp I hI X hX h1 h2

/-- **`pair_harmonic_second`** in the words of `N78_MhdWrd`. -/
theorem pairHarmonicSecond : PairHarmonicSecond := fun _ hp I hI X hX h1 h2 => N78_Mua.pair_harmonic_second_end hp I hI X hX h1 h2

/-- **`pair_aemeasurable`** in the words of `N78_MhdWrd`. -/
theorem pairMeas : PairMeasurable := fun _ hp M _ h => N78_Muc.pair_aemeasurable_all hp M h

/-- The two clauses which `held_aemeasurable` asks beside those of `trial_facts`. -/
theorem trial_clauses {e : Exp} {δ : Decor} {u D : ℝ} {x : DirectedPair} {γ : Ray × Ray} {v : ℝ} (h : (trialMap e δ u D x γ v).test = true) (j : Bool) :
    (trialMap e δ u D x γ v).data.stubMark ∧ pr (trialMap e δ u D x γ v).full j ∈ properCurves := by
  have hS := (trial_test δ u D x γ v).1 h
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ v := by
    unfold trialMap; rw [dite_eq_left hS]
  obtain ⟨-, ⟨-, -, hex, -, -⟩, -⟩ := hS.2
  obtain ⟨-, -, -, -, -, hs, -⟩ : cutProp (obs e δ x γ) x _ (cut (obs e δ x γ) x _) := Classical.epsilon_spec hex
  rw [hT]
  refine ⟨hs, ?_⟩
  cases j
  · exact hS.1.1
  · exact hS.1.2.1

section Moving

variable {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) {δ : Decor}
  (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) {J : Measure DirectedPair} (hJ : J = P) {e : Exp}
  {S : Source p J e} {D : ℝ} (hae : AEMeasurable (S.trial δ u D) S.μ)

theorem won_clauses (j : Bool) : ∀ᵐ ω ∂S.μ.restrict (won hae), (hae.mk _ ω).data.stubMark ∧ pr (hae.mk _ ω).full j ∈ properCurves := by
  rw [ae_restrict_iff' (won_meas hae)]
  filter_upwards [hae.ae_eq_mk] with ω h1 h2
  rw [← h1]
  exact trial_clauses (by show (S.trial δ u D ω).test = true; rw [h1]; exact h2) j

include hp hP hu hm ht hJ hae in
/-- The held mean of the crossing is jointly measurable on the sample. -/
theorem held_joint (hS : SeenSuccess) (j : Bool) :
    AEMeasurable (fun a : S.Ω × ℂ => heldValue p (hae.mk _ a.1).data (pr (hae.mk _ a.1).crossing j) (!j) a.2)
      ((S.μ.restrict (won hae)).prod volume) := by
  have := cut_standard
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace OuterObservation := Root802.outer_standard
  have : StandardBorelSpace Held := inferInstanceAs (StandardBorelSpace (OuterObservation × AnnularCut × Curve))
  have hc : Measurable fun ω => heldOf j (hae.mk _ ω) := (measurable_heldOf j).comp hae.measurable_mk
  have h1 := N78_Muc.held_aemeasurable_all hp j ((S.μ.restrict (won hae)).map fun ω => heldOf j (hae.mk _ ω))
    (ae_map_of_ae _ hc (fun z => (z.2.1.marked ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2)) ∧ z.2.1.stubMark ∧ z.2.2 ∈ properCurves)
      (((won_facts hae j).and (won_clauses hae j)).mono fun ω h => ⟨⟨h.1.1, Classical.epsilon_spec (p := HeldCross _ j _) ⟨_, h.1.2⟩⟩, h.2⟩))
  refine (read_sample hc h1).congr ?_
  have h2 : ∀ᵐ ω ∂S.μ.restrict (won hae), heldCross (hae.mk _ ω).data j (pr (hae.mk _ ω).full j) = pr (hae.mk _ ω).crossing j := by
    have h := hS p P hp hP u hu δ hm ht J hJ e S D hae j
    have h2 : ∀ᵐ x ∂onSuccess (S.R δ u D), heldCross (seenOf j x).1 j (seenOf j x).2.1 = (seenOf j x).2.2 :=
      (ae_of_ae_map (measurable_seenOf j).aemeasurable h).mono fun _ h => h.2.2
    have h3 := ae_of_ae_map hae ((ae_restrict_iff' measurableSet_trial_test).1 h2)
    rw [ae_restrict_iff' (won_meas hae)]
    filter_upwards [h3, hae.ae_eq_mk] with ω h4 h5 h6
    rw [h5] at h4; exact h4 h6
  have h3 : ∀ᵐ a ∂(S.μ.restrict (won hae)).prod (volume : Measure ℂ),
      heldCross (hae.mk _ a.1).data j (pr (hae.mk _ a.1).full j) = pr (hae.mk _ a.1).crossing j :=
    Measure.quasiMeasurePreserving_fst.ae h2
  filter_upwards [h3] with a ha
  exact congrArg (fun c => heldValue p (hae.mk _ a.1).data c (!j) a.2) ha

include hp hP hu hm ht hJ hae in
theorem near_meas (hS : SeenSuccess) (j : Bool) :
    NullMeasurableSet {ω | Near p j (shown hae j ω).1 (shown hae j ω).2} (S.μ.restrict (won hae)) := by
  have hj := (pair_joint hp hae pairMeas).sub (held_joint hp hP hu hm ht hJ hae hS j)
  have hn := local_null (S.μ.restrict (won hae)) (h := fun ω x => pairValue p (hae.mk _ ω).data false (hae.mk _ ω).crossing x -
    heldValue p (hae.mk _ ω).data (pr (hae.mk _ ω).crossing j) (!j) x) hj
  refine hn.congr (Eventually.of_forall fun ω => ?_)
  exact (near_trial p j (hae.mk _ ω)).symm

include hp hP hu hm ht hJ hae in
theorem nearM_meas (hS : SeenSuccess) (j : Bool) :
    NullMeasurableSet {ω | N78_Mxa.NearM p j (shown hae j ω).1 (shown hae j ω).2} (S.μ.restrict (won hae)) := by
  refine (near_meas hp hP hu hm ht hJ hae hS j).congr ?_
  have h : ∀ᵐ ω ∂S.μ.restrict (won hae), (hae.mk _ ω).data.crossing (hae.mk _ ω).crossing := by
    rw [ae_restrict_iff' (won_meas hae)]
    filter_upwards [hae.ae_eq_mk] with ω h1 h2
    rw [← h1]
    exact N78_Mxa.trial_crossing (by show (S.trial δ u D ω).test = true; rw [h1]; exact h2)
  filter_upwards [h] with ω hω
  exact (N78_Mxa.nearM_trial p j _ hω).symm

include hp hP hu hm ht hJ hae in
/-- On almost every success the mean off both paths differs from the held one by a locally integrable function. -/
theorem sample_boundary (hB : AgreeBoundary) (hS : SeenSuccess) {j : Bool} {ρ : Measure Seen} {κ : AnnularCut × Curve → Measure Curve}
    (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Near p j (seenOf j (S.trial δ u D ω)) (pr (S.trial δ u D ω).crossing (!j)) :=
  sample_ae hae hML (Near p j) (near_meas hp hP hu hm ht hJ hae hS j)
    (N78_Mxd.slice_diff hp hP hu hm ht hJ hae hML chambersExist corrOff cumBound N78_Mud.flowSq heldTrace N78_Mud.agreeOff hB pairHarmonic pairHarmonicSecond)

include hp hP hu hm ht hJ hae in
/-- The same from the symmetry on the tests. -/
theorem sample_tests (hsym : N78_Mxa.PairSymmTests) (hmatch : N78_Mxa.MatchAe) (hS : SeenSuccess) {j : Bool} {ρ : Measure Seen}
    {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Near p j (seenOf j (S.trial δ u D ω)) (pr (S.trial δ u D ω).crossing (!j)) := by
  have h := sample_ae hae hML (N78_Mxa.NearM p j) (nearM_meas hp hP hu hm ht hJ hae hS j)
    (N78_Mxd.slice_diffM hp hP hu hm ht hJ hae hML chambersExist corrOff cumBound N78_Mud.flowSq heldTrace hsym hmatch)
  filter_upwards [h] with ω h1 h2
  have hc : (S.trial δ u D ω).data.crossing (S.trial δ u D ω).crossing := N78_Mxa.trial_crossing h2
  exact (N78_Mxa.nearM_trial p j (S.trial δ u D ω) hc) ▸ h1 h2

end Moving

/-- **`held_diff`** from `AgreeBoundary` and the two moving laws of the trial. -/
theorem held_diff_boundary (hB : AgreeBoundary) (hS : SeenSuccess) (p : PairParameters) (P : Measure DirectedPair)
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
    filter_upwards [sample_boundary hp hP hu hm' ht' hJ hae hB hS h] with ω h1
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

/-- **`held_diff`** from the symmetry on the tests and the two moving laws of the trial. -/
theorem held_diff_tests (hsym : N78_Mxa.PairSymmTests) (hmatch : N78_Mxa.MatchAe) (hS : SeenSuccess) (p : PairParameters) (P : Measure DirectedPair)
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
    filter_upwards [sample_tests hp hP hu hm' ht' hJ hae hsym hmatch hS h] with ω h1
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

end IGBlueprint.Lib.N78_MxpB
