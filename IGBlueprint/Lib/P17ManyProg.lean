import InteractingSLE.Spec.Sec2.MartingaleFinalFlow
import InteractingSLE.Frozen.Spec.AdaptedBefore

/-!
# Processes set to zero from the lifetime on

A process which is adapted and continuous before the lifetime is progressive when it is set to zero from the lifetime on.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- A process set to zero from the lifetime on. -/
noncomputable def manyMask (τ : Ω → ℝ≥0∞) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : ℝ≥0∞) < τ ω then X t ω else 0

theorem measurable_manyMask {τ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < τ ω}) (hX : AdaptedBefore 𝓕 τ X)
    (t : ℝ≥0) : Measurable[𝓕 t] (manyMask τ X t) := by
  intro A hA
  have : manyMask τ X t ⁻¹' A = {ω | (t : ℝ≥0∞) < τ ω ∧ X t ω ∈ A} ∪
      ({ω | (t : ℝ≥0∞) < τ ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ A}) := by
    ext ω
    by_cases h : (t : ℝ≥0∞) < τ ω <;> simp [manyMask, h]
  rw [this]
  exact (hX t A hA).union ((hτ t).compl.inter (MeasurableSet.const _))

/-- `{s < τ}` is progressive. -/
theorem manyAlive {τ : Ω → ℝ≥0∞}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < τ ω}) (i : ℝ≥0) :
    MeasurableSet[@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)]
      {p : Iic i × Ω | ((p.1 : ℝ≥0) : ℝ≥0∞) < τ p.2} := by
  letI : MeasurableSpace Ω := 𝓕 i
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e : {p : Iic i × Ω | ((p.1 : ℝ≥0) : ℝ≥0∞) < τ p.2} =
      (⋃ r ∈ D ∩ Iic i, {p : Iic i × Ω | (p.1 : ℝ≥0) < r ∧ (r : ℝ≥0∞) < τ p.2}) ∪
        {p : Iic i × Ω | (p.1 : ℝ≥0) = i ∧ (i : ℝ≥0∞) < τ p.2} := by
    ext ⟨⟨s, hs⟩, ω⟩
    simp only [mem_setOf_eq, mem_union, mem_iUnion, exists_prop]
    constructor
    · intro h
      rcases (mem_Iic.1 hs).eq_or_lt with h1 | h1
      · exact Or.inr ⟨h1, h1 ▸ h⟩
      · have : (s : ℝ≥0∞) < min (τ ω) i := lt_min h (ENNReal.coe_lt_coe.2 h1)
        obtain ⟨r0, hr0, hr0'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 this
        obtain ⟨r, hrD, hr⟩ := hDd.exists_between (ENNReal.coe_lt_coe.1 hr0)
        have hrt : (r : ℝ≥0∞) < min (τ ω) i := (ENNReal.coe_lt_coe.2 hr.2).trans hr0'
        exact Or.inl ⟨r, ⟨hrD, (ENNReal.coe_lt_coe.1 (hrt.trans_le (min_le_right _ _))).le⟩,
          hr.1, hrt.trans_le (min_le_left _ _)⟩
    · rintro (⟨r, -, h1, h2⟩ | ⟨h1, h2⟩)
      · exact (ENNReal.coe_lt_coe.2 h1).trans h2
      · rw [h1]; exact h2
  rw [e]
  have h1 : Measurable fun p : Iic i × Ω => (p.1 : ℝ≥0) := measurable_subtype_coe.comp measurable_fst
  refine MeasurableSet.union (MeasurableSet.biUnion (hDc.mono inter_subset_left) fun r hr => ?_) ?_
  · exact (measurableSet_lt h1 measurable_const).inter (measurable_snd (𝓕.mono hr.2 _ (hτ r)))
  · exact (measurableSet_eq_fun h1 measurable_const).inter (measurable_snd (hτ i))

/-- The mask, read at the points of a dyadic grid cut at `i`, is measurable in the grid number and the sample. -/
theorem manyMask_grid {τ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < τ ω}) (hX : AdaptedBefore 𝓕 τ X) (i : ℝ≥0) (n : ℕ) :
    @Measurable (ℕ × Ω) ℝ (@Prod.instMeasurableSpace ℕ Ω _ (𝓕 i)) _
      fun q => manyMask τ X (min ((q.1 : ℝ≥0) / 2 ^ n) i) q.2 := by
  letI : MeasurableSpace Ω := 𝓕 i
  exact measurable_from_prod_countable_right fun k =>
    (measurable_manyMask (mΩ := mΩ) hτ hX (min ((k : ℝ≥0) / 2 ^ n) i)).mono (𝓕.mono (min_le_right _ _)) le_rfl

/-- A dyadic grid from below: measurable natural numbers `d n s` with `d n s / 2 ^ n ≤ s` and limit `s`. -/
theorem manyGrid : ∃ d : ℕ → ℝ≥0 → ℕ, (∀ n, Measurable (d n)) ∧ (∀ n s, (d n s : ℝ≥0) / 2 ^ n ≤ s) ∧
    ∀ s, Tendsto (fun n => (d n s : ℝ≥0) / 2 ^ n) atTop (𝓝 s) := by
  refine ⟨fun n s => ⌊s * 2 ^ n⌋₊, fun n => Nat.measurable_floor.comp (measurable_id.mul_const _),
    fun n s => (div_le_iff₀ (by positivity)).2 (Nat.floor_le zero_le), fun s => ?_⟩
  rw [← NNReal.tendsto_coe]
  have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (s : ℝ)) s.coe_nonneg).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  exact rfl

theorem manyLimit {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, Measurable (f n))
    (h : ∀ a, Tendsto (fun n => f n a) atTop (𝓝 (g a))) : StronglyMeasurable g :=
  stronglyMeasurable_of_tendsto atTop (fun n => (hf n).stronglyMeasurable) (tendsto_pi_nhds.2 h)

theorem manyIndicator {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {F : ℕ × β → ℝ} (hF : Measurable F)
    {S : Set (α × β)} (hS : MeasurableSet S) {k : α → ℕ} (hk : Measurable k) :
    Measurable (S.indicator fun p => F (k p.1, p.2)) :=
  (hF.comp ((hk.comp measurable_fst).prodMk measurable_snd)).indicator hS

theorem manyGrid_tendsto {τ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : ContinuousOn (X · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < τ ω}) {v : ℕ → ℝ≥0} {i s : ℝ≥0} (hs : s ≤ i)
    (hv : ∀ n, v n ≤ s) (hlim : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun n => if (s : ℝ≥0∞) < τ ω then manyMask τ X (min (v n) i) ω else 0) atTop (𝓝 (manyMask τ X s ω)) := by
  by_cases h : (s : ℝ≥0∞) < τ ω
  · have hlt : ∀ n, (v n : ℝ≥0∞) < τ ω := fun n => (ENNReal.coe_le_coe.2 (hv n)).trans_lt h
    have hin : Tendsto v atTop (𝓝[{t : ℝ≥0 | (t : ℝ≥0∞) < τ ω}] s) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hlt⟩
    have hX : Tendsto (fun n => X (v n) ω) atTop (𝓝 (X s ω)) := Tendsto.comp (hc s h) hin
    have e2 : manyMask τ X s ω = X s ω := if_pos h
    rw [e2]
    refine hX.congr fun n => ?_
    rw [if_pos h, min_eq_left ((hv n).trans hs)]
    exact (if_pos (hlt n)).symm
  · have e2 : manyMask τ X s ω = 0 := if_neg h
    rw [e2]
    exact tendsto_const_nhds.congr fun n => (if_neg h).symm

theorem progressive_manyMask {τ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < τ ω}) (hX : AdaptedBefore 𝓕 τ X)
    (hc : ∀ ω, ContinuousOn (X · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < τ ω}) :
    IsStronglyProgressive 𝓕 (manyMask τ X) := by
  intro i
  obtain ⟨d, hdm, hdle, hdlim⟩ := manyGrid
  refine @manyLimit (Iic i × Ω) (@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)) _ _
    (fun n => @manyIndicator (Iic i) Ω _ (𝓕 i) _ (manyMask_grid hτ hX i n) _ (manyAlive hτ i) (fun s => d n s)
      ((hdm n).comp measurable_subtype_coe))
    (fun q => (manyGrid_tendsto (hc q.2) q.1.2 (fun n => hdle n q.1) (hdlim q.1)).congr fun n => ?_)
  by_cases h : ((q.1 : ℝ≥0) : ℝ≥0∞) < τ q.2
  · rw [if_pos h]
    exact Eq.symm (Set.indicator_of_mem (s := {p : Iic i × Ω | ((p.1 : ℝ≥0) : ℝ≥0∞) < τ p.2}) h
      (fun p : Iic i × Ω => manyMask τ X (min ((d n p.1 : ℝ≥0) / 2 ^ n) i) p.2))
  · rw [if_neg h]
    exact Eq.symm (Set.indicator_of_notMem (s := {p : Iic i × Ω | ((p.1 : ℝ≥0) : ℝ≥0∞) < τ p.2}) h
      (fun p : Iic i × Ω => manyMask τ X (min ((d n p.1 : ℝ≥0) / 2 ^ n) i) p.2))

end IGBlueprint.Lib.BoundaryPoint.Many
