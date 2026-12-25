import MoT.S06P1C

/-!
# P1: the law beyond the cut at stopping times (text Theorem 6.3, proof, "Legal observations", 09-marks 63 to 84)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P1

open Anc6 Sk06

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip}
  {pos : ℝ≥0 → Ω → ℝ}

/-- A function on `Option X` is measurable if it is on `X`. -/
theorem measurable_elim {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] (c : Z) {f : X → Z} (hf : Measurable f) :
    Measurable fun o : Option X => o.elim c f := by
  intro B hB
  have h : (fun o : Option X => o.elim c f) ⁻¹' B = some '' (f ⁻¹' B) ∪ ({none} ∩ {_o | c ∈ B}) := by
    ext o
    cases o <;> simp
  rw [h]
  exact (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hB, rfl⟩)).union
    ((MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).inter (MeasurableSet.const _))

/-- The past at `σ`, `none` if `σ` is no legal cut. -/
def pastAt (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (H : ℝ≥0 → Ω → Fld quantumStrip) (σ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Option (Fld leftStrip) :=
  if ω ∈ Legal D S σ then some (restrictField leftStrip (cutField H σ ω)) else none

omit [IsProbabilityMeasure P] in
theorem measurable_pastAt (E : Exploration γ w P 𝒢 D S H pos) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ) :
    Measurable[hσ.measurableSpace] (pastAt D S H σ) := by
  have h := measurable_stop hσ (Prog.mono (le_plus P 𝒢) E.left) none
  convert h using 2 with ω
  unfold pastAt Legal cutField
  by_cases h1 : σ ω = ⊤
  · rw [ite_eq_right (fun h => h.1 h1), ite_eq_right (fun h => h h1)]
  · rw [ite_eq_left (c := σ ω ≠ ⊤) h1]
    exact ite_congr (propext ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩) (fun _ => rfl) fun _ => rfl

omit [IsProbabilityMeasure P] in
theorem measurableSet_legal (E : Exploration γ w P 𝒢 D S H pos) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ) :
    MeasurableSet[hσ.measurableSpace] (Legal D S σ) := by
  have h1 : MeasurableSet ({none} : Set (Option (Fld leftStrip))) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h2 : Legal D S σ = pastAt D S H σ ⁻¹' {none}ᶜ := by
    ext ω
    by_cases h : ω ∈ Legal D S σ <;> simp [pastAt, h]
  rw [h2]
  exact measurable_pastAt E hσ h1.compl

/-- **P1.** `σ` is a stopping time, with values in `[0,∞]`, of the legal observations `𝒢⁺` (completed, right continuous). On the event
`Legal D S σ` (`σ` is finite, after the initial zero, at positive separation) formula `eq:future` holds at `σ`:
1. the event is known at `σ`; 2. the field left of the cut is known at `σ`; 3. so are the coefficients `a_n(0)` at the cut;
4., 5. the field beyond the cut, less its known part `a_0(0) + d x + P_0`, has given the observations `𝒢⁺_σ` the law of the mixed field.
The last two clauses have the form of `Exploration.future`. -/
theorem future_stop (E : Exploration γ w P 𝒢 D S H pos) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ) :
    MeasurableSet[hσ.measurableSpace] (Legal D S σ) ∧
    Measurable[hσ.measurableSpace]
      (fun ω => if ω ∈ Legal D S σ then some (restrictField leftStrip (cutField H σ ω)) else none) ∧
    (∃ a : Ω → ℕ → ℝ, Measurable[hσ.measurableSpace] a ∧
      ∀ᵐ ω ∂P, ω ∈ Legal D S σ → ∀ n, mode n (cutField H σ ω) 0 = a ω n) ∧
    AEMeasurable (fun ω => fresh (wedgeDrift γ w) (cutField H σ ω)) (P.restrict (Legal D S σ)) ∧
    ∀ A, MeasurableSet[hσ.measurableSpace] A → ∀ B, MeasurableSet B →
      P (A ∩ Legal D S σ ∩ {ω | fresh (wedgeDrift γ w) (cutField H σ ω) ∈ B}) =
        P (A ∩ Legal D S σ) * mixField B := by
  have hL := measurableSet_legal E hσ
  refine ⟨hL, measurable_pastAt E hσ, ⟨fun ω n => (pastAt D S H σ ω).elim 0 (S06O3.rule n), ?_, ?_⟩,
    (map_stop E hσ hL Subset.rfl).1, fun A hA B hB => ?_⟩
  · exact @Measurable.of_eval _ _ _ hσ.measurableSpace _ _ fun n =>
      (measurable_elim 0 (S06O3.measurable_rule n)).comp (measurable_pastAt E hσ)
  · filter_upwards [E.modes, E.chart] with ω hm hch hω n
    have h0 := hch (tm σ ω) (tm σ ω) ⟨by simpa using hω.2.1, by simpa using hω.2.2⟩
    rw [sub_self] at h0
    have h := S06O3.readLeft (hm _ hω.2.1 hω.2.2) n 0
    rw [← h0] at h
    simp only [pastAt, ite_eq_left hω, Option.elim_some]
    exact h
  · have hAL : MeasurableSet[hσ.measurableSpace] (A ∩ Legal D S σ) := MeasurableSet.inter hA hL
    obtain ⟨h1, h2⟩ := map_stop E hσ hAL inter_subset_right
    have h3 := congrArg (fun μ => μ B) h2
    simp only [Measure.map_apply_of_aemeasurable h1 hB, Measure.restrict_apply' (hσ.measurableSpace_le _ hAL),
      Measure.smul_apply, smul_eq_mul] at h3
    rw [inter_comm]; exact h3

/-- The same with a mark: `Y` is any quantity known at `σ` (for example the past itself, `Y = id`). -/
theorem map_prod_stop (E : Exploration γ w P 𝒢 D S H pos) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ)
    {β : Type} [MeasurableSpace β] {Y : Ω → β} (hY : Measurable[hσ.measurableSpace] Y) :
    (P.restrict (Legal D S σ)).map (fun ω => (Y ω, fresh (wedgeDrift γ w) (cutField H σ ω))) =
      ((P.restrict (Legal D S σ)).map Y).prod mixField := by
  obtain ⟨hL, -, -, hF, hlaw⟩ := future_stop E hσ
  have hYm : Measurable Y := hY.mono hσ.measurableSpace_le le_rfl
  have hLm := hσ.measurableSpace_le _ hL
  have : IsProbabilityMeasure mixField := by unfold mixField; infer_instance
  have : IsFiniteMeasure ((P.restrict (Legal D S σ)).map Y) := Measure.isFiniteMeasure_map _ _
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply_of_aemeasurable (hYm.aemeasurable.prodMk hF) (hs.prod ht), Measure.map_apply hYm hs,
    Measure.restrict_apply' hLm, Measure.restrict_apply' hLm, ← hlaw _ (hY hs) t ht]
  congr 1
  ext ω
  simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]
  tauto

/-- The conditional law as an integral: integrate first over the mixed field, with the observations fixed. -/
theorem lintegral_stop (E : Exploration γ w P 𝒢 D S H pos) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ)
    {β : Type} [MeasurableSpace β] {Y : Ω → β} (hY : Measurable[hσ.measurableSpace] Y)
    {f : β × Fld rightStrip → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in Legal D S σ, f (Y ω, fresh (wedgeDrift γ w) (cutField H σ ω)) ∂P =
      ∫⁻ ω in Legal D S σ, ∫⁻ g, f (Y ω, g) ∂mixField ∂P := by
  have hF := (future_stop E hσ).2.2.2.1
  have hYm : Measurable Y := hY.mono hσ.measurableSpace_le le_rfl
  have : IsProbabilityMeasure mixField := by unfold mixField; infer_instance
  rw [← lintegral_map' hf.aemeasurable (hYm.aemeasurable.prodMk hF), map_prod_stop E hσ hY, lintegral_prod _ hf.aemeasurable,
    lintegral_map hf.lintegral_prod_right' hYm]

end MoT.S06P1
