import IGBlueprint.Lib.N29_12FinSelect

/-!
# Node 79.1: one Borel selector for countably many measures

`exists_select`: a relation which is the projection of a Borel set has one Borel selector at almost
every point of each of countably many finite measures.  `exists_factor`: a Borel function which is
almost everywhere a function of `π x` is almost everywhere a Borel function of `π x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Select

/-- One finite measure above countably many. -/
theorem exists_above {ι X : Type*} [Countable ι] [MeasurableSpace X] (μ : ι → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ∀ i, μ i ≪ ν := by
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero (α := ℝ≥0∞)) ι
  set c : ι → ℝ≥0∞ := fun i => (ε i : ℝ≥0∞) * (μ i univ + 1)⁻¹ with hc
  have hc0 : ∀ i, c i ≠ 0 := fun i =>
    mul_ne_zero (ENNReal.coe_ne_zero.2 (hε i).ne')
      (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.one_ne_top⟩))
  refine ⟨Measure.sum fun i => c i • μ i, ⟨?_⟩, fun i => ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) (hsum.trans ENNReal.one_lt_top)
    rw [Measure.smul_apply, smul_eq_mul, hc]
    dsimp only
    rw [mul_assoc]
    refine mul_le_of_le_one_right' ?_
    rw [mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
  · exact Measure.absolutelyContinuous_sum_right i (Measure.absolutelyContinuous_smul (hc0 i))

/-- **One selector for countably many measures.** -/
theorem exists_select {ι X Y W : Type*} [Countable ι] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace W]
    [StandardBorelSpace W] {Q : Set ((X × Y) × W)} (hQ : MeasurableSet Q) (μ : ι → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] :
    ∃ G : X → Y, Measurable G ∧ ∀ i, ∀ᵐ x ∂μ i,
      (∃ y w, ((x, y), w) ∈ Q) → ∃ w, ((x, G x), w) ∈ Q := by
  let _i := upgradeStandardBorel X
  let _i := upgradeStandardBorel Y
  let _i := upgradeStandardBorel W
  obtain ⟨ν, hν, hac⟩ := exists_above μ
  have hR : AnalyticSet (Prod.fst '' Q) :=
    hQ.analyticSet.image_of_continuous continuous_fst
  obtain ⟨G, hG, hsel⟩ := N29_12Fin.exists_selection hR ν
  refine ⟨G, hG, fun i => ?_⟩
  filter_upwards [(hac i).ae_le hsel] with x hx
  rintro ⟨y, w, h⟩
  obtain ⟨⟨z, w'⟩, hz, he⟩ := hx ⟨y, ⟨((x, y), w), h, rfl⟩⟩
  exact ⟨w', by rwa [show z = (x, G x) from he] at hz⟩

theorem ae_of_ae_smul {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ≥0∞} (hc : c ≠ 0)
    {p : X → Prop} (h : ∀ᵐ x ∂c • μ, p x) : ∀ᵐ x ∂μ, p x := by
  rw [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact ae_iff.2 (h.resolve_left hc)

/-- **A function of `π x`.**  If on a set of full measure `g x` depends only on `π x`, then there is a
Borel `F` with `g x = F (π x)` almost everywhere. -/
theorem exists_factor {ι Ω Z Y : Type*} [Countable ι] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {π : Ω → Z} {g : Ω → Y} (hπ : Measurable π) (hg : Measurable g)
    (good : Ω → Prop) (same : ∀ x x', good x → good x' → π x = π x' → g x = g x')
    (R : ι → Measure Ω) [∀ i, IsFiniteMeasure (R i)] (hgood : ∀ i, ∀ᵐ x ∂ R i, good x) :
    ∃ F : Z → Y, Measurable F ∧ ∀ i, ∀ᵐ x ∂ R i, F (π x) = g x := by
  obtain ⟨ν, hν, hac⟩ := exists_above R
  have hB : ∀ i, ∃ B : Set Ω, MeasurableSet B ∧ (∀ x ∈ B, good x) ∧ ∀ᵐ x ∂ R i, x ∈ B := by
    intro i
    refine ⟨(toMeasurable (R i) {x | ¬ good x})ᶜ, (measurableSet_toMeasurable _ _).compl,
      fun x hx => ?_, ?_⟩
    · exact not_not.1 fun h => hx (subset_toMeasurable _ _ h)
    · refine measure_mono_null (t := toMeasurable (R i) {x | ¬ good x}) (fun x hx => ?_) ?_
      · exact not_not.1 hx
      · rw [measure_toMeasurable]
        exact ae_iff.1 (hgood i)
  choose B hBm hBg hBae using hB
  have hU : MeasurableSet (⋃ i, B i) := MeasurableSet.iUnion hBm
  set Q : Set ((Z × Y) × Ω) := {p | p.2 ∈ ⋃ i, B i} ∩
    ({p | π p.2 = p.1.1} ∩ {p | g p.2 = p.1.2}) with hQdef
  have hQ : MeasurableSet Q := by
    let _i := upgradeStandardBorel Z
    let _i := upgradeStandardBorel Y
    exact (measurable_snd hU).inter
      ((measurableSet_eq_fun (hπ.comp measurable_snd) (measurable_fst.comp measurable_fst)).inter
        (measurableSet_eq_fun (hg.comp measurable_snd) (measurable_snd.comp measurable_fst)))
  obtain ⟨F, hF, hsel⟩ := exists_select hQ fun i => (R i).map π
  refine ⟨F, hF, fun i => ?_⟩
  filter_upwards [ae_of_ae_map hπ.aemeasurable (hsel i), hBae i] with x hx hxB
  obtain ⟨w, hw, hwπ, hwg⟩ := hx ⟨g x, x, mem_iUnion.2 ⟨i, hxB⟩, rfl, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hw
  exact hwg.symm.trans (same w x (hBg j w hj) (hBg i x hxB) hwπ)

end IGBlueprint.Lib.N79_1Select
