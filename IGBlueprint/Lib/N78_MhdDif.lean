import IGBlueprint.Lib.N78_MhdInt
import IGBlueprint.Lib.N78_TrlFin

/-!
# Node 78.1: `held_diff` from open statements of the same node, without the circle

`held_diff_of`: the words of `held_diff`. The mean off both paths differs from each of the two held means by a locally integrable function
(`slice_diff`, in the slices of the two moving laws); both statements are carried to the sample (`sample_ae`) and subtracted there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint IGBlueprint.E3

/-- The decoration with the field 0. -/
def plain (δ : Decor) : Decor := ⟨δ.dec, fun _ => 0⟩

theorem plain_trial (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) :
    trialMap e (plain δ) u D x γ v = withField (trialMap e (plain δ) u D x γ v).field (trialMap e δ u D x γ v) := by
  unfold trialMap
  have h : Succeeds e (plain δ) u D x γ ↔ Succeeds e δ u D x γ := Iff.rfl
  by_cases h1 : Succeeds e δ u D x γ
  · rw [dite_eq_left h1, dite_eq_left (h.2 h1)]; rfl
  · rw [dite_eq_right h1, dite_eq_right (fun h2 => h1 (h.1 h2))]; rfl

/-- The crossings of a success are ordered. -/
theorem trial_ordered {e : Exp} {δ : Decor} {u D : ℝ} {x : DirectedPair} {γ : Ray × Ray} {v : ℝ} (h : (trialMap e δ u D x γ v).test = true) :
    (trialMap e δ u D x γ v).data.ordered (trialMap e δ u D x γ v).crossing := by
  have hS := (trial_test δ u D x γ v).1 h
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ v := by
    unfold trialMap; rw [dite_eq_left hS]
  obtain ⟨-, ⟨-, -, hex, -, -⟩, -⟩ := hS.2
  obtain ⟨-, -, -, -, -, -, hB₀⟩ : cutProp (obs e δ x γ) x _ (cut (obs e δ x γ) x _) := Classical.epsilon_spec hex
  rw [hT]
  exact (Classical.epsilon_spec hB₀).1.1

variable {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) {δ : Decor}
  (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) {J : Measure DirectedPair} (hJ : J = P) {e : Exp}
  {S : Source p J e} {D : ℝ} (hae : AEMeasurable (S.trial δ u D) S.μ)

/-- A function of a law read on the sample. -/
theorem read_sample {X : Type} [MeasurableSpace X] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {c : Ω → X} (hc : Measurable c)
    {f : X × ℂ → ℝ} (hf : AEMeasurable f ((μ.map c).prod volume)) : AEMeasurable (fun a : Ω × ℂ => f (c a.1, a.2)) (μ.prod volume) := by
  have h1 : MeasurePreserving c μ (μ.map c) := ⟨hc, rfl⟩
  have h2 : MeasurePreserving (Prod.map c (id : ℂ → ℂ)) (μ.prod volume) ((μ.map c).prod volume) := h1.prod (MeasurePreserving.id volume)
  exact hf.comp_quasiMeasurePreserving h2.quasiMeasurePreserving

/-- The held facts for almost every success of the measurable version. -/
theorem won_facts (j : Bool) : ∀ᵐ ω ∂S.μ.restrict (won hae), (hae.mk _ ω).data.marked ∧
    HeldCross (hae.mk _ ω).data j (pr (hae.mk _ ω).full j) (pr (hae.mk _ ω).crossing j) := by
  rw [ae_restrict_iff' (won_meas hae)]
  filter_upwards [hae.ae_eq_mk] with ω h1 h2
  rw [← h1]
  exact trial_facts (by show (S.trial δ u D ω).test = true; rw [h1]; exact h2) j

include hp hP hu hm ht hJ hae in
/-- The held mean of the crossing is jointly measurable on the sample. -/
theorem held_joint (hM : HeldMeasurable) (hS : SeenSuccess) (j : Bool) :
    AEMeasurable (fun a : S.Ω × ℂ => heldValue p (hae.mk _ a.1).data (pr (hae.mk _ a.1).crossing j) (!j) a.2)
      ((S.μ.restrict (won hae)).prod volume) := by
  have := cut_standard
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace OuterObservation := Root802.outer_standard
  have : StandardBorelSpace Held := inferInstanceAs (StandardBorelSpace (OuterObservation × AnnularCut × Curve))
  have hc : Measurable fun ω => heldOf j (hae.mk _ ω) := (measurable_heldOf j).comp hae.measurable_mk
  have h1 := hM p hp j ((S.μ.restrict (won hae)).map fun ω => heldOf j (hae.mk _ ω))
    (ae_map_of_ae _ hc (fun z => z.2.1.marked ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2))
      ((won_facts hae j).mono fun ω h => ⟨h.1, Classical.epsilon_spec (p := HeldCross _ j _) ⟨_, h.2⟩⟩))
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

include hp in
/-- The mean off both crossings is jointly measurable on the sample. -/
theorem pair_joint (hM : PairMeasurable) :
    AEMeasurable (fun a : S.Ω × ℂ => pairValue p (hae.mk _ a.1).data false (hae.mk _ a.1).crossing a.2) ((S.μ.restrict (won hae)).prod volume) := by
  have := cut_standard
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hc : Measurable fun ω => ((hae.mk _ ω).data, (hae.mk _ ω).crossing) :=
    (measurable_trial_data.comp hae.measurable_mk).prodMk (measurable_trial_crossing.comp hae.measurable_mk)
  have h1 := hM p hp ((S.μ.restrict (won hae)).map fun ω => ((hae.mk _ ω).data, (hae.mk _ ω).crossing))
    (ae_map_of_ae _ hc (fun w => w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) ?_)
  · exact read_sample hc h1
  · rw [ae_restrict_iff' (won_meas hae)]
    filter_upwards [hae.ae_eq_mk] with ω h1 h2
    have h3 : (S.trial δ u D ω).test = true := by rw [h1]; exact h2
    have h4 := trial_ordered h3
    have hI := (trial_facts h3 false).1
    show (hae.mk _ ω).data.marked ∧ (hae.mk _ ω).data.ordered (hae.mk _ ω).crossing ∧ _
    rw [← h1]
    obtain ⟨P1, P2⟩ := arms_of (X := (S.trial δ u D ω).crossing.1) (A := (S.trial δ u D ω).crossing.2) hI.2.2.2.1 h4
    exact ⟨hI, h4, P1.pole, P2.pole⟩

/-- The difference of the mean off both paths and the held one, on the held side and the moving crossing. -/
def Near (p : PairParameters) (j : Bool) (z : Seen) (B : Curve) : Prop :=
  LocallyIntegrable fun x => pairValue p z.1 false (pairAt j z.2.2 B) x - heldValue p z.1 z.2.2 (!j) x

/-- The same on a trial. -/
theorem near_trial (p : PairParameters) (j : Bool) (T : OuterTrial) : Near p j (seenOf j T) (pr T.crossing (!j)) =
    LocallyIntegrable fun x => pairValue p T.data false T.crossing x - heldValue p T.data (pr T.crossing j) (!j) x := by
  show (LocallyIntegrable fun x => pairValue p T.data false (pairAt j (pr T.crossing j) (pr T.crossing (!j))) x - _) = _
  rw [pairAt_pr]; rfl

include hp hP hu hm ht hJ hae in
theorem near_meas (hM : HeldMeasurable) (hM' : PairMeasurable) (hS : SeenSuccess) (j : Bool) :
    NullMeasurableSet {ω | Near p j (shown hae j ω).1 (shown hae j ω).2} (S.μ.restrict (won hae)) := by
  have hj := (pair_joint hp hae hM').sub (held_joint hp hP hu hm ht hJ hae hM hS j)
  have hn := local_null (S.μ.restrict (won hae)) (h := fun ω x => pairValue p (hae.mk _ ω).data false (hae.mk _ ω).crossing x -
    heldValue p (hae.mk _ ω).data (pr (hae.mk _ ω).crossing j) (!j) x) hj
  refine hn.congr (Eventually.of_forall fun ω => ?_)
  exact (near_trial p j (hae.mk _ ω)).symm

include hp hP hu hm ht hJ hae in
/-- On almost every success the mean off both paths differs from the held one by a locally integrable function. -/
theorem sample_diff (hC1 : ChambersExist) (hC2 : CorrCell) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq) (hC6 : HeldTrace)
    (hA1 : AgreeOff) (hA2 : AgreeBoundary) (hA3 : PairHarmonic) (hA4 : PairHarmonicSecond) (hM : HeldMeasurable) (hM' : PairMeasurable)
    (hS : SeenSuccess) {j : Bool} {ρ : Measure Seen} {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Near p j (seenOf j (S.trial δ u D ω)) (pr (S.trial δ u D ω).crossing (!j)) :=
  sample_ae hae hML (Near p j) (near_meas hp hP hu hm ht hJ hae hM hM' hS j)
    (slice_diff hp hP hu hm ht hJ hae hML hC1 hC2 hC3 hC4 hC5 hC6 hA1 hA2 hA3 hA4)

/-- **The words of `held_diff`**, from open statements in their exact words. -/
theorem held_diff_of (hG : CrossLaw) (hF : HeldFree) (hC1 : ChambersExist) (hC2 : CorrCell) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq)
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
    filter_upwards [sample_diff hp hP hu hm' ht' hJ hae hC1 hC2 hC3 hC4 hC5 hC6 hA1 hA2 hA3 hA4 hM hM' hS h] with ω h1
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

end IGBlueprint.Lib.N78_Mhd
