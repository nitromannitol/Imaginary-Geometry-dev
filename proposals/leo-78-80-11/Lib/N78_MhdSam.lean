import IGBlueprint.Lib.N78_MhdTrn

/-!
# Node 78.1, `held_diff`: a moving law and the sample

For a `MovingLaw` of a source: `law_rect` (the law of the held side and the moving crossing on a success), `succ_rho` (what holds for almost every
success holds for almost every held side), `sample_ae` (what holds in almost every slice holds for almost every success, if the event is measurable).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint IGBlueprint.E3

theorem seen_standard : StandardBorelSpace Seen := by
  have := cut_standard
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  exact inferInstanceAs (StandardBorelSpace (AnnularCut × Curve × Curve))

variable {p : PairParameters} {J : Measure DirectedPair} {e : Exp} {S : Source p J e} {δ : Decor} {u D : ℝ} {j : Bool} {ρ : Measure Seen}
  {κ : AnnularCut × Curve → Measure Curve}

/-- The law of the moving crossing with the tests. -/
def tested (κ : AnnularCut × Curve → Measure Curve) (j : Bool) (z : Seen) : Measure Curve := (κ (z.1, z.2.2)).restrict (Tests z.1 z.2.2 (!j))

/-- The successes of a measurable version of the trial. -/
def won (hae : AEMeasurable (S.trial δ u D) S.μ) : Set S.Ω := hae.mk _ ⁻¹' {x | x.test = true}

theorem won_meas (hae : AEMeasurable (S.trial δ u D) S.μ) : MeasurableSet (won hae) := hae.measurable_mk measurableSet_trial_test

/-- The held side and the moving crossing of the sample. -/
def shown (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ω : S.Ω) : Seen × Curve :=
  (seenOf j (hae.mk _ ω), pr (hae.mk _ ω).crossing (!j))

theorem shown_meas (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) : Measurable (shown hae j) :=
  ((measurable_seenOf j).comp hae.measurable_mk).prodMk (((measurable_pr (!j)).comp measurable_trial_crossing).comp hae.measurable_mk)

theorem tested_meas (hML : MovingLaw p (S.R δ u D) j ρ κ) : AEMeasurable (tested κ j) ρ := by
  have hm : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
  exact hML.2.2.1.comp_measurable hm

theorem tested_le (hML : MovingLaw p (S.R δ u D) j ρ κ) (z : Seen) : tested κ j z univ ≤ 1 := by
  have := hML.2.1 (z.1, z.2.2)
  exact (Measure.restrict_apply_le _ _).trans prob_le_one

/-- **The law on rectangles.** -/
theorem law_rect (hae : AEMeasurable (S.trial δ u D) S.μ) (hML : MovingLaw p (S.R δ u D) j ρ κ) (A : Set Seen) (B : Set Curve)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (S.μ.restrict (won hae)) (shown hae j ⁻¹' (A ×ˢ B)) = ∫⁻ z in A, tested κ j z B ∂ρ := by
  have h1 := hML.2.2.2.1 A B hA hB
  have hs : MeasurableSet {x : OuterTrial | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} :=
    ((measurable_seenOf j hA).inter (((measurable_pr (!j)).comp measurable_trial_crossing) hB)).inter measurableSet_trial_test
  have h2 : (S.R δ u D) {x : OuterTrial | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
      (S.μ.restrict (won hae)) (shown hae j ⁻¹' (A ×ˢ B)) := by
    unfold Source.R
    rw [Measure.map_congr hae.ae_eq_mk, Measure.map_apply hae.measurable_mk hs, Measure.restrict_apply (shown_meas hae j (hA.prod hB))]
    rfl
  rw [← h2, h1]
  exact lintegral_congr fun z => (Measure.restrict_apply hB).symm

/-- **From the successes to the held side.** -/
theorem succ_rho (hae : AEMeasurable (S.trial δ u D) S.μ) (hML : MovingLaw p (S.R δ u D) j ρ κ) (Q : Seen → Prop)
    (h : ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Q (seenOf j (S.trial δ u D ω))) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → Q z := by
  have := seen_standard
  have h1 : ∀ᵐ ω ∂S.μ.restrict (won hae), Q (seenOf j (hae.mk _ ω)) := by
    rw [ae_restrict_iff' (won_meas hae)]
    filter_upwards [h, hae.ae_eq_mk] with ω h1 h2 h3
    rw [← h2]; refine h1 ?_
    rw [h2]; exact h3
  have h2 := ae_map_of_ae _ ((measurable_seenOf j).comp hae.measurable_mk) Q h1
  obtain ⟨t, hsub, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have h3 := law_rect hae hML t univ htm MeasurableSet.univ
  have h4 : (S.μ.restrict (won hae)) (shown hae j ⁻¹' (t ×ˢ univ)) = 0 := by
    rw [Measure.map_apply ((measurable_seenOf j).comp hae.measurable_mk) htm] at ht0
    exact measure_mono_null (fun ω hω => hω.1) ht0
  rw [h4] at h3
  have h5 : AEMeasurable (fun z => tested κ j z univ) (ρ.restrict t) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable (tested_meas hML)).restrict
  have h6 := (ae_restrict_iff' htm).1 ((lintegral_eq_zero_iff' h5).1 h3.symm)
  filter_upwards [h6] with z hz hpos
  by_contra hQ
  have h7 : tested κ j z univ = 0 := hz (hsub hQ)
  unfold tested at h7
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at h7
  exact hpos.ne' h7

/-- **From the slices to the successes.** -/
theorem sample_ae (hae : AEMeasurable (S.trial δ u D) S.μ) (hML : MovingLaw p (S.R δ u D) j ρ κ) (Q : Seen → Curve → Prop)
    (hQ : NullMeasurableSet {ω | Q (shown hae j ω).1 (shown hae j ω).2} (S.μ.restrict (won hae)))
    (h : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2), Q z B) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → Q (seenOf j (S.trial δ u D ω)) (pr (S.trial δ u D ω).crossing (!j)) := by
  have := seen_standard
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have := hML.1
  have h1 := null_of_slices (S.μ.restrict (won hae)) (shown_meas hae j) ρ (tested κ j) (tested_meas hML) (tested_le hML) (law_rect hae hML)
    {a | ¬ Q a.1 a.2} hQ.compl (by
      filter_upwards [h] with z hz
      by_cases h0 : κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) = 0
      · unfold tested; rw [Measure.restrict_eq_zero.2 h0]; rfl
      · exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self (hz (pos_iff_ne_zero.2 h0)))
  have h2 : ∀ᵐ ω ∂S.μ.restrict (won hae), Q (shown hae j ω).1 (shown hae j ω).2 := h1
  rw [ae_restrict_iff' (won_meas hae)] at h2
  filter_upwards [h2, hae.ae_eq_mk] with ω h3 h4 h5
  have h6 : ω ∈ won hae := by show (hae.mk _ ω).test = true; rw [← h4]; exact h5
  have h7 := h3 h6
  unfold shown at h7
  rwa [← h4] at h7

end IGBlueprint.Lib.N78_Mhd
