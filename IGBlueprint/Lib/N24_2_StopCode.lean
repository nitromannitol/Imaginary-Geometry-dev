import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairCodeRest
import IGBlueprint.Lib.N24_1SurvivorCond

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

/-- A stopping time of the driving record is read from the code stopped at any later time. -/
theorem stop_code {q μ : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q μ a) Radial.past τ)
    (t : ℝ≥0) :
    ∃ (E : Set RadialCode) (R : RadialCode → RMk.Rec), MeasurableSet E ∧ Measurable R ∧
      ∀ᵐ r ∂radial q μ a,
        let c := stopRadialCode t (encodeRadial r)
        (c ∈ E ↔ τ r ≤ t) ∧ (τ r ≤ t → R c = r.record a (τ r)) := by
  set pastOf := fun d : RadialCode =>
    ((decodeRadial d).W, (decodeRadial d).V, (decodeRadial d).life) with hpastOf
  have hm : Measurable pastOf :=
    (measurable_decodeAngle.comp measurable_fst).prodMk
      ((Measurable.of_eval fun i => measurable_decodeAngle.comp
        ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)
  have hS : ∀ u : ℝ≥0, ∃ S, MeasurableSet S ∧
      ∀ᵐ r ∂radial q μ a, (τ r ≤ u ↔ r.past u ∈ S) := by
    intro u
    obtain ⟨B, ⟨S, hSm, hSB⟩, hB⟩ := hτ.2 u
    refine ⟨S, hSm, ?_⟩
    filter_upwards [hB] with r hr
    rw [← hSB] at hr
    exact hr
  choose S hSm hSae using hS
  set F : ℝ≥0 → Set RadialCode := fun u => {c | pastOf (stopRadialCode u c) ∈ S u} with hF
  have hFm : ∀ u, MeasurableSet (F u) := fun u =>
    (hm.comp (measurable_stopRadialCode u)) (hSm u)
  set g : Option ℚ → RadialCode → ℝ≥0∞ := fun o c =>
    o.elim (t : ℝ≥0∞) (fun u =>
      if (Real.toNNReal u) ≤ t ∧ c ∈ F (Real.toNNReal u) then ((Real.toNNReal u) : ℝ≥0∞) else (t : ℝ≥0∞)) with hg
  have hgm : ∀ o, Measurable (g o) := by
    intro o
    cases o with
    | none => exact measurable_const
    | some u =>
      by_cases hu : (Real.toNNReal u) ≤ t
      · simp only [hg, Option.elim_some, hu, true_and]
        exact Measurable.ite (hFm _) measurable_const measurable_const
      · simp only [hg, Option.elim_some, hu, false_and, if_false]
        exact measurable_const
  set d : RadialCode → ℝ≥0 := fun c => (⨅ o, g o c).toNNReal with hd
  have hdm : Measurable d := ENNReal.measurable_toNNReal.comp (Measurable.iInf hgm)
  refine ⟨F t, fun c => (decodeRadial c).record a (d c), hFm t,
    (measurable_record_eval a).comp (measurable_id.prodMk hdm), ?_⟩
  have hcont : ∀ᵐ r ∂radial q μ a, Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
    filter_upwards [N24_1.ae_radial_solves_all (μ := μ) hq ha] with r hr
    exact ⟨hr.2.1, hr.2.2.1⟩
  have hrat : ∀ᵐ r ∂radial q μ a, ∀ u : ℚ, (τ r ≤ (Real.toNNReal u) ↔ r.past (Real.toNNReal u) ∈ S (Real.toNNReal u)) :=
    ae_all_iff.2 fun u => hSae _
  filter_upwards [hcont, hrat, hSae t] with r hc hr hrt
  intro c
  have hstop : ∀ u ≤ t, stopRadialCode u c = stopRadialCode u (encodeRadial r) :=
    fun u hu => stopRadialCode_stop u t hu _
  have hpast : ∀ u ≤ t, pastOf (stopRadialCode u c) = r.past u := by
    intro u hu
    rw [hstop u hu]
    have h := past_of_stopRadialCode (encodeRadial r) u
    rw [decodeRadial_encode hc] at h
    exact h.symm
  have hmem : ∀ u ≤ t, (c ∈ F u ↔ r.past u ∈ S u) := by
    intro u hu
    change pastOf (stopRadialCode u c) ∈ S u ↔ _
    rw [hpast u hu]
  refine ⟨(hmem t le_rfl).trans hrt.symm, fun hτt => ?_⟩
  have hlow : (τ r : ℝ≥0∞) ≤ ⨅ o, g o c := by
    refine le_iInf fun o => ?_
    cases o with
    | none => exact ENNReal.coe_le_coe.2 hτt
    | some u =>
      simp only [hg, Option.elim_some]
      split_ifs with h
      · exact ENNReal.coe_le_coe.2 ((hr u).2 ((hmem _ h.1).1 h.2))
      · exact ENNReal.coe_le_coe.2 hτt
  have hup : (⨅ o, g o c) ≤ (τ r : ℝ≥0∞) := by
    by_contra hlt
    rw [not_le] at hlt
    have hle : (⨅ o, g o c) ≤ (t : ℝ≥0∞) := iInf_le (fun o => g o c) none
    obtain ⟨u, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
    have hτu : τ r ≤ (Real.toNNReal u) := (ENNReal.coe_lt_coe.1 h1).le
    have hut : (Real.toNNReal u) ≤ t := (ENNReal.coe_lt_coe.1 (h2.trans_le hle)).le
    have hcu : c ∈ F (Real.toNNReal u) := (hmem _ hut).2 ((hr u).1 hτu)
    have : (⨅ o, g o c) ≤ ((Real.toNNReal u) : ℝ≥0∞) := by
      refine (iInf_le (fun o => g o c) (some u)).trans ?_
      simp only [hg, Option.elim_some, if_pos (And.intro hut hcu), le_refl]
    exact absurd h2 (not_lt.2 this)
  have hdc : d c = τ r := by
    simp only [hd, le_antisymm hup hlow, ENNReal.toNNReal_coe]
  have hp : (decodeRadial c).past (τ r) = r.past (τ r) :=
    (past_of_stopRadialCode c (τ r)).trans (hpast _ hτt)
  have hW : (decodeRadial c).W (τ r) = r.W (τ r) := by
    have h := congrFun (congrArg Prod.fst hp) (τ r)
    simpa only [Radial.past, min_self] using h
  have hV : ∀ i, (decodeRadial c).V i (τ r) = r.V i (τ r) := by
    intro i
    have h := congrFun (congrFun (congrArg (fun p => p.2.1) hp) i) (τ r)
    simpa only [Radial.past, min_self] using h
  have hcut : (decodeRadial c).atCut a (τ r) = r.atCut a (τ r) := by
    simp only [Radial.atCut, hW, hV]
  change (decodeRadial c).record a (d c) = r.record a (τ r)
  simp only [Radial.record, hdc, hp, hcut]

end IGBlueprint.Lib.N24_2
