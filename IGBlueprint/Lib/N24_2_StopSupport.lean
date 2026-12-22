import IGBlueprint.Lib.N21_1PairRecordCode
import IGBlueprint.Lib.N21_1PairCodeRest
import IGBlueprint.Lib.N22_1FiberUniqueRead
import IGBlueprint.Lib.N23_1CoverDomain
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N24_1SurvivorCond
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N24_2_Survives

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

/-- Survival of a compact set at a stopping time is read from the record at that time. -/
theorem stop_support {q μ : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q μ a) Radial.past τ)
    {A : Set ℂ} (hc : IsCompact A) :
    ∃ B : Set RMk.Rec, MeasurableSet B ∧
      ∀ᵐ r ∂radial q μ a, r.record a (τ r) ∈ B ↔ A ⊆ r.dom (τ r) := by
  have hprob : IsProbabilityMeasure (radial q μ a) := by
    have hex : ∃ ν, RadialLaw q μ a ν := (n21_1 q (μ * Real.sqrt q) 0 hq).1 a ha.1 |>.2.1.exists.elim
      fun ν hν => ⟨ν, by
        have he : μ * Real.sqrt q / Real.sqrt q = μ :=
          mul_div_cancel_right₀ μ (Real.sqrt_ne_zero'.2 hq)
        rwa [he] at hν⟩
    obtain ⟨e, F, X, B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec hex
    letI := hSDE.1
    unfold radial
    rw [← hlaw]
    exact (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  set lam : Measure RadialCode := (radial q μ a).map encodeRadial with hlam
  haveI : IsProbabilityMeasure lam :=
    (Measure.isProbabilityMeasure_map_iff measurable_encodeRadial.aemeasurable).2 inferInstance
  have hgood : ∀ᵐ r ∂radial q μ a, r.valid ∧ r.life = ⊤ ∧
      (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ τ r = hτ.1.mk τ r := by
    filter_upwards [N24_1.ae_radial_solves_all (μ := μ) hq ha,
      N24_1.ae_life_eq_top_of_legal (μ := μ) hq ha, hτ.1.ae_eq_mk] with r h1 h2 h3
    exact ⟨h1.1, h2, ⟨h1.2.1, h1.2.2.1⟩, h3⟩
  have hmapD : lam.map decodeRadial = radial q μ a := by
    rw [hlam, Measure.map_map measurable_decodeRadial measurable_encodeRadial]
    have h : (decodeRadial ∘ encodeRadial) =ᵐ[radial q μ a] id := by
      filter_upwards [hgood] with r hr
      exact decodeRadial_encode hr.2.2.1
    rw [Measure.map_congr h, Measure.map_id]
  set T : RadialCode → ℝ≥0 := fun c => hτ.1.mk τ (decodeRadial c) with hT
  have hTm : Measurable T := hτ.1.measurable_mk.comp measurable_decodeRadial
  set H : RadialCode → RadialRecordCode := fun c =>
    recordCode ((decodeRadial c).record a (T c)) with hH
  have hHm : Measurable H :=
    measurable_recordCode.comp ((measurable_record_eval a).comp (measurable_id.prodMk hTm))
  choose Es hEsm hEs using fun u : ℚ => survive_code A hc (Real.toNNReal u)
  set E : Set RadialCode :=
    ⋃ u : ℚ, {c | T c ≤ (Real.toNNReal u)} ∩ {c | stopRadialCode (Real.toNNReal u) c ∈ Es u} with hE
  have hEm : MeasurableSet E :=
    MeasurableSet.iUnion fun u => (measurableSet_le hTm measurable_const).inter
      ((measurable_stopRadialCode (Real.toNNReal u)) (hEsm u))
  set G : Set RadialCode := {c | (decodeRadial c).valid ∧ (decodeRadial c).life = ⊤} with hG
  have hmem : ∀ c ∈ G, (c ∈ E ↔ A ⊆ (decodeRadial c).dom (T c)) := by
    intro c hcG
    obtain ⟨hv, hl⟩ := hcG
    have hcont : Continuous (decodeRadial c).W := (decodeRadial_continuous c).1
    have hgen : ∀ d : ℝ≥0, diskGenerated (decodeRadial c).W d := fun d =>
      hv.2 d (hl.symm ▸ ENNReal.coe_lt_top)
    have hsv : ∀ u : ℚ, (stopRadialCode (Real.toNNReal u) c ∈ Es u ↔
        A ⊆ (decodeRadial c).dom (Real.toNNReal u)) := fun u =>
      hEs u (c, Classical.arbitrary DiskField) hv hl
    have hanti : ∀ s t : ℝ≥0, s ≤ t → (decodeRadial c).dom t ⊆ (decodeRadial c).dom s :=
      fun s t hst => N23_1.radialDomain_mono_of_generated (hgen s) (hgen t) hst
    constructor
    · intro h
      obtain ⟨u, h1, h2⟩ := mem_iUnion.1 h
      exact ((hsv u).1 h2).trans (hanti _ _ h1)
    · intro h
      obtain ⟨t', ht', hA⟩ := survive_later hcont hv hl hc h
      obtain ⟨u, h1, h2⟩ := exists_rat_btwn (show ((T c : ℝ≥0) : ℝ) < t' by exact_mod_cast ht')
      have hu0 : (0 : ℝ) ≤ u := (T c).coe_nonneg.trans h1.le
      have hTu : T c ≤ Real.toNNReal u := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
        exact h1.le
      have hut : Real.toNNReal u ≤ t' := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
        exact h2.le
      exact mem_iUnion.2 ⟨u, hTu, (hsv u).2 (hA.trans (hanti _ _ hut))⟩
  set X : RadialCode → ℝ := fun c => if c ∈ E then 1 else 0 with hX
  have hXm : Measurable X := Measurable.ite hEm measurable_const measurable_const
  have hGae : ∀ᵐ c ∂lam, c ∈ G := by
    have h : ∀ᵐ r ∂lam.map decodeRadial, r.valid ∧ r.life = ⊤ := by
      rw [hmapD]
      filter_upwards [hgood] with r hr
      exact ⟨hr.1, hr.2.1⟩
    exact ae_of_ae_map measurable_decodeRadial.aemeasurable h
  have huniq : ∀ x ∈ G, ∀ y ∈ G, H x = H y → X x = X y := by
    intro x hx y hy hxy
    have hrec : (decodeRadial x).record a (T x) = (decodeRadial y).record a (T y) := by
      have h := congrArg (decodeRecordCode a) hxy
      simp only [hH] at h
      rwa [decodeRecordCode_record (decodeRadial_continuous x),
        decodeRecordCode_record (decodeRadial_continuous y)] at h
    have ht : T x = T y := congrArg Prod.fst hrec
    have hpast : (decodeRadial x).past (T x) = (decodeRadial y).past (T y) :=
      congrArg (fun p => p.2.1) hrec
    have hW : EqOn (decodeRadial x).W (decodeRadial y).W (Iic (T x)) := by
      intro s hs
      have h := congrFun (congrArg Prod.fst hpast) s
      simp only [Radial.past] at h
      rwa [← ht, min_eq_right (mem_Iic.1 hs)] at h
    have hdom : (decodeRadial x).dom (T x) = (decodeRadial y).dom (T y) := by
      rw [← ht]
      exact N27_1.DiskCongr.radialDomain_congr hW
    have hiff : x ∈ E ↔ y ∈ E := by
      rw [hmem x hx, hmem y hy, hdom]
    simp only [hX, hiff]
  obtain ⟨-, f, hf, hfX⟩ := N22_1.recovers_of_conull_fiber_unique (P := lam) hHm hXm hGae huniq
  refine ⟨(fun x => f (recordCode x)) ⁻¹' {1}, (hf.comp measurable_recordCode)
    (measurableSet_singleton 1), ?_⟩
  filter_upwards [hgood, ae_of_ae_map (μ := radial q μ a) measurable_encodeRadial.aemeasurable
    (p := fun c => f (H c) = X c) hfX] with r hr h
  have hD : decodeRadial (encodeRadial r) = r := decodeRadial_encode hr.2.2.1
  have hTr : T (encodeRadial r) = τ r := by simp only [hT, hD]; exact hr.2.2.2.symm
  have hrG : encodeRadial r ∈ G := by
    show (decodeRadial (encodeRadial r)).valid ∧ (decodeRadial (encodeRadial r)).life = ⊤
    rw [hD]
    exact ⟨hr.1, hr.2.1⟩
  have hiff := hmem _ hrG
  rw [hD, hTr] at hiff
  have hHr : H (encodeRadial r) = recordCode (r.record a (τ r)) := by
    simp only [hH, hD, hTr]
  rw [hHr] at h
  change f (recordCode (r.record a (τ r))) = 1 ↔ _
  rw [h, ← hiff]
  simp only [hX]
  split_ifs with h1
  · simp [h1]
  · simp [h1]

end IGBlueprint.Lib.N24_2
