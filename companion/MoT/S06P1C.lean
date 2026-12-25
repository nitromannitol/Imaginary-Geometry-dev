import MoT.S06P1A
import MoT.S06P1B

/-!
# P1, part C: the law beyond the cut at the grid times, and the limit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P1

open Anc6 Sk06

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip}
  {pos : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0}

/-- The event that the deterministic time `t` is a legal cut. -/
def Leg (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (t : ℝ≥0) : Set Ω := {ω | S 0 ω ≤ t ∧ 0 < D t ω}

omit [IsProbabilityMeasure P] in
theorem measurableSet_leg (E : Exploration γ w P 𝒢 D S H pos) (t : ℝ≥0) : MeasurableSet[𝒢 t] (Leg D S t) := by
  have h1 : MeasurableSet[𝒢 t] {ω | S 0 ω ≤ t} := by
    have h := E.stop 0 t
    simpa only [WithTop.coe_le_coe] using h
  exact MeasurableSet.inter h1 (measurableSet_lt (@measurable_const _ _ _ (𝒢 t) _) (E.adapted t))

omit [IsProbabilityMeasure P] in
/-- `Exploration.future` for the events of the completed filtration, as an identity of measures. -/
theorem map_fixed (E : Exploration γ w P 𝒢 D S H pos) {t : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[withNull P 𝒢 t] A) :
    (P.restrict (A ∩ Leg D S t)).map (fun ω => fresh (wedgeDrift γ w) (H t ω)) = P (A ∩ Leg D S t) • mixField := by
  obtain ⟨A', hA', hAA⟩ := exists_ae_eq hA
  have h1 : (A ∩ Leg D S t : Set Ω) =ᵐ[P] (A' ∩ Leg D S t : Set Ω) := hAA.inter EventuallyEq.rfl
  rw [Measure.restrict_congr_set h1, measure_congr h1]
  have hm : MeasurableSet (A' ∩ Leg D S t) := (𝒢.le t _ hA').inter (𝒢.le t _ (measurableSet_leg E t))
  have hae : AEMeasurable (fun ω => fresh (wedgeDrift γ w) (H t ω)) (P.restrict (A' ∩ Leg D S t)) :=
    (E.future t).1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hae hB, Measure.restrict_apply' hm, Measure.smul_apply, smul_eq_mul, inter_comm]
  exact (E.future t).2 A' hA' B hB

/-- The field at the grid time after `σ`, less its known part. -/
def gridFresh (γ w : ℝ) (H : ℝ≥0 → Ω → Fld quantumStrip) (σ : Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) : Fld rightStrip :=
  fresh (wedgeDrift γ w) (H (up n (tm σ ω)) ω)

/-- The event that the grid time after `σ` is legal. -/
def gridLeg (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (σ : Ω → WithTop ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | S 0 ω ≤ up n (tm σ ω) ∧ 0 < D (up n (tm σ ω)) ω}

omit [IsProbabilityMeasure P] in
/-- **The law at the grid times.** -/
theorem map_grid (E : Exploration γ w P 𝒢 D S H pos) (hσ : IsStoppingTime (plus P 𝒢) σ) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) (hfin : ∀ ω ∈ A, σ ω ≠ ⊤) (n : ℕ) :
    MeasurableSet (A ∩ gridLeg D S σ n) ∧ AEMeasurable (gridFresh γ w H σ n) (P.restrict (A ∩ gridLeg D S σ n)) ∧
    (P.restrict (A ∩ gridLeg D S σ n)).map (gridFresh γ w H σ n) = P (A ∩ gridLeg D S σ n) • mixField := by
  set C : ℕ → Set Ω := fun k => A ∩ {ω | cell n (tm σ ω) = k} ∩ Leg D S (grid n k) with hC
  have hCA : A ∩ gridLeg D S σ n = ⋃ k, C k := by
    ext ω
    simp only [hC, gridLeg, Leg, up, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, ⟨h1, rfl⟩, h2⟩
    · rintro ⟨k, ⟨h1, h2⟩, h3⟩; rw [h2]; exact ⟨h1, h3⟩
  have hcell := fun k => measurableSet_cell hσ hA hfin n k
  have hCm : ∀ k, MeasurableSet (C k) := fun k =>
    ((withNull P 𝒢).le _ _ (hcell k)).inter (𝒢.le _ _ (measurableSet_leg E _))
  have hd : Pairwise (Function.onFun Disjoint C) := fun i j hij => disjoint_left.2 fun ω hi hj =>
    hij (hi.1.2.symm.trans hj.1.2)
  have heq : ∀ k, (fun ω => fresh (wedgeDrift γ w) (H (grid n k) ω)) =ᵐ[P.restrict (C k)] gridFresh γ w H σ n := fun k => by
    filter_upwards [ae_restrict_mem (hCm k)] with ω hω
    unfold gridFresh up
    rw [show cell n (tm σ ω) = k from hω.1.2]
  have hae : ∀ k, AEMeasurable (gridFresh γ w H σ n) (P.restrict (C k)) := fun k =>
    ((E.future (grid n k)).1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).congr (heq k)
  have hU : AEMeasurable (gridFresh γ w H σ n) (P.restrict (⋃ k, C k)) := aemeasurable_iUnion_iff.2 hae
  rw [hCA]
  refine ⟨MeasurableSet.iUnion hCm, hU, ?_⟩
  have hs := Measure.restrict_iUnion (μ := P) hd hCm
  rw [hs] at hU ⊢
  rw [Measure.map_sum hU]
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.smul_apply, smul_eq_mul, measure_iUnion hd hCm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [← Measure.map_congr (heq k), map_fixed E (hcell k), Measure.smul_apply, smul_eq_mul]

/-- **The law at the stopping time**, for an event `A` known at `σ` on which `σ` is a legal cut. -/
theorem map_stop (E : Exploration γ w P 𝒢 D S H pos) (hσ : IsStoppingTime (plus P 𝒢) σ) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) (hL : A ⊆ Legal D S σ) :
    AEMeasurable (fun ω => fresh (wedgeDrift γ w) (cutField H σ ω)) (P.restrict A) ∧
    (P.restrict A).map (fun ω => fresh (wedgeDrift γ w) (cutField H σ ω)) = P A • mixField := by
  have hAm : MeasurableSet A := hσ.measurableSpace_le _ hA
  have hgrid := map_grid E hσ hA fun ω hω => (hL hω).1
  have hlim : ∀ᵐ ω ∂P.restrict A, (∀ᶠ n in atTop, ω ∈ gridLeg D S σ n) ∧ ∀ φ : Test rightStrip,
      Tendsto (fun n => gridFresh γ w H σ n ω φ) atTop (𝓝 (fresh (wedgeDrift γ w) (cutField H σ ω) φ)) := by
    filter_upwards [ae_restrict_of_ae (ae_tendsto E), ae_restrict_mem hAm] with ω h hω
    have h1 := h (tm σ ω) (hL hω).2.1 (hL hω).2.2 (fun n => up n (tm σ ω)) (fun n => (lt_up n _).le) (tendsto_up _)
    exact ⟨h1.1, fun φ => h1.2 _ φ⟩
  have hGm : ∀ n, MeasurableSet (A ∩ gridLeg D S σ n) := fun n => (hgrid n).1
  -- functions of the grid fields, cut off where the grid time is not legal
  have hcut : ∀ {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
      (f : Fld rightStrip → F), Measurable f → ∀ n,
      AEMeasurable ((A ∩ gridLeg D S σ n).indicator fun ω => f (gridFresh γ w H σ n ω)) P := by
    intro F _ _ _ _ f hf n
    exact (aemeasurable_indicator_iff (hGm n)).2 (hf.comp_aemeasurable (hgrid n).2.1)
  have hconv : ∀ {F : Type} [NormedAddCommGroup F] (f : ℝ → F), Continuous f → ∀ φ : Test rightStrip, ∀ᵐ ω ∂P.restrict A,
      Tendsto (fun n => (A ∩ gridLeg D S σ n).indicator (fun ω => f (gridFresh γ w H σ n ω φ)) ω) atTop
        (𝓝 (f (fresh (wedgeDrift γ w) (cutField H σ ω) φ))) := by
    intro F _ f hf φ
    filter_upwards [hlim, ae_restrict_mem hAm] with ω h hω
    refine ((hf.tendsto _).comp (h.2 φ)).congr' (h.1.mono fun n hn => ?_)
    exact (indicator_of_mem (show ω ∈ A ∩ gridLeg D S σ n from ⟨hω, hn⟩) (fun ω => f (gridFresh γ w H σ n ω φ))).symm
  have hae : AEMeasurable (fun ω => fresh (wedgeDrift γ w) (cutField H σ ω)) (P.restrict A) := by
    refine aemeasurable_fld fun φ => ?_
    exact aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n => (hcut (fun g => g φ) (S03F1.measurable_eval φ) n).restrict) (hconv id continuous_id φ)
  refine ⟨hae, ?_⟩
  have hfinA : IsFiniteMeasure (P A • mixField) := by
    unfold mixField
    exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  -- the characteristic functional
  have hI : ∀ φ : Test rightStrip, Tendsto (fun n => (P.real (A ∩ gridLeg D S σ n) : ℂ) * ∫ g, cis (g φ) ∂mixField) atTop
      (𝓝 (∫ ω in A, cis (fresh (wedgeDrift γ w) (cutField H σ ω) φ) ∂P)) := by
    intro φ
    have hcm : Measurable fun g : Fld rightStrip => cis (g φ) :=
      S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval φ)
    have h1 : ∀ n, (P.real (A ∩ gridLeg D S σ n) : ℂ) * ∫ g, cis (g φ) ∂mixField =
        ∫ ω in A, (A ∩ gridLeg D S σ n).indicator (fun ω => cis (gridFresh γ w H σ n ω φ)) ω ∂P := by
      intro n
      rw [setIntegral_indicator (hGm n), ← inter_assoc, inter_self,
        ← integral_map (φ := gridFresh γ w H σ n) (f := fun g => cis (g φ)) (hgrid n).2.1
          hcm.aestronglyMeasurable, (hgrid n).2.2, integral_smul_measure, Complex.real_smul]
      rfl
    simp_rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hcut (fun g => cis (g φ)) hcm n).restrict.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => ?_) (hconv cis S03F1.continuous_cis φ)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [S03F1.norm_cis]
  have hone : Tendsto (fun n => (P.real (A ∩ gridLeg D S σ n) : ℂ)) atTop (𝓝 (P.real A : ℂ)) := by
    have h := hI 0
    have h0 : cis 0 = 1 := by simp [cis]
    have hp : (mixField univ).toReal = 1 := by unfold mixField; rw [measure_univ, ENNReal.toReal_one]
    simpa [h0, Measure.real, hp] using h
  refine S03F1.fld_law_ext fun φ => ?_
  have hcm : Measurable fun g : Fld rightStrip => cis (g φ) :=
    S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval φ)
  rw [integral_map hae hcm.aestronglyMeasurable, integral_smul_measure, Complex.real_smul]
  exact tendsto_nhds_unique (hI φ) (hone.mul_const _)

end MoT.S06P1
