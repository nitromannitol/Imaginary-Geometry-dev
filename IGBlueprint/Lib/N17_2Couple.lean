import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Derivatives

/-!
# Node 17.2: the last step of the coupling route

Answer `017-2`, §3, last paragraph: if for every `ε > 0` the two laws admit a coupling under
which the two curves are within `ε` except on an event of probability at most `ε`, then the laws
agree. This file proves that step for probability measures on any second countable metric space
with its Borel σ-algebra, and applies it to `Curve` with the metric `fd` of `Lib/CurveBorel.lean`.

It also extracts from the hypotheses of `n17_2` that `reverseLaw P` is a probability measure, and
gives the boundary point `realPt 1` at which the given cuts are used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N17_2Couple

open IGBlueprint

section Metric

variable {X : Type} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X]

theorem measurableSet_far (ε : ℝ) : MeasurableSet {p : X × X | ε < dist p.1 p.2} :=
  measurableSet_lt measurable_const measurable_dist

/-- One closed set and one coupling: `μ F ≤ ν (cthickening ε F) + ε`. -/
theorem le_cthickening_add {μ ν : Measure X} {J : Measure (X × X)} (hJ : Coupling J μ ν)
    {ε : ℝ} (hb : J {p | ε < dist p.1 p.2} ≤ ENNReal.ofReal ε) {F : Set X} (hF : IsClosed F) :
    μ F ≤ ν (cthickening ε F) + ENNReal.ofReal ε := by
  have h1 : μ F = J (Prod.fst ⁻¹' F) := by
    rw [← hJ.1, Measure.map_apply measurable_fst hF.measurableSet]
  have h2 : ν (cthickening ε F) = J (Prod.snd ⁻¹' cthickening ε F) := by
    rw [← hJ.2, Measure.map_apply measurable_snd isClosed_cthickening.measurableSet]
  have hsub : Prod.fst ⁻¹' F ⊆ Prod.snd ⁻¹' cthickening ε F ∪ {p : X × X | ε < dist p.1 p.2} := by
    intro p hp
    by_cases h : ε < dist p.1 p.2
    · exact Or.inr h
    · refine Or.inl (mem_cthickening_of_dist_le p.2 p.1 ε F hp ?_)
      rw [dist_comm]
      exact not_lt.1 h
  calc μ F = J (Prod.fst ⁻¹' F) := h1
    _ ≤ J (Prod.snd ⁻¹' cthickening ε F ∪ {p : X × X | ε < dist p.1 p.2}) := measure_mono hsub
    _ ≤ J (Prod.snd ⁻¹' cthickening ε F) + J {p : X × X | ε < dist p.1 p.2} :=
        measure_union_le _ _
    _ ≤ ν (cthickening ε F) + ENNReal.ofReal ε := by rw [h2]; gcongr

/-- All couplings together: `μ F ≤ ν F` for closed `F`. -/
theorem le_of_couplings (μ ν : Measure X) [IsFiniteMeasure ν]
    (h : ∀ ε > 0, ∃ J : Measure (X × X), Coupling J μ ν ∧
      J {p | ε < dist p.1 p.2} ≤ ENNReal.ofReal ε)
    {F : Set X} (hF : IsClosed F) : μ F ≤ ν F := by
  have ht : Tendsto (fun r => ν (cthickening r F) + ENNReal.ofReal r) (𝓝[>] 0)
      (𝓝 (ν F + ENNReal.ofReal 0)) :=
    ((tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF).mono_left
      nhdsWithin_le_nhds).add
      ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [ENNReal.ofReal_zero, add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨J, hJ, hb⟩ := h r hr
  exact le_cthickening_add hJ hb hF

theorem swap_couplings {μ ν : Measure X}
    (h : ∀ ε > 0, ∃ J : Measure (X × X), Coupling J μ ν ∧
      J {p | ε < dist p.1 p.2} ≤ ENNReal.ofReal ε) :
    ∀ ε > 0, ∃ J : Measure (X × X), Coupling J ν μ ∧
      J {p | ε < dist p.1 p.2} ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨J, hJ, hb⟩ := h ε hε
  refine ⟨J.map Prod.swap, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact hJ.2
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact hJ.1
  · rw [Measure.map_apply measurable_swap (measurableSet_far ε)]
    have e : Prod.swap ⁻¹' {p : X × X | ε < dist p.1 p.2} = {p : X × X | ε < dist p.1 p.2} := by
      ext p
      simp only [mem_preimage, mem_setOf_eq, Prod.fst_swap, Prod.snd_swap]
      rw [dist_comm]
    rw [e]
    exact hb

/-- **Equality from ε-couplings.** -/
theorem eq_of_couplings (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ ε > 0, ∃ J : Measure (X × X), Coupling J μ ν ∧
      J {p | ε < dist p.1 p.2} ≤ ENNReal.ofReal ε) : μ = ν := by
  refine ext_of_generate_finite {s | IsClosed s} ?_ isPiSystem_isClosed (fun s hs => ?_) ?_
  · exact (BorelSpace.measurable_eq (α := X)).trans borel_eq_generateFrom_isClosed
  · exact le_antisymm (le_of_couplings μ ν h hs) (le_of_couplings ν μ (swap_couplings h) hs)
  · rw [measure_univ, measure_univ]

end Metric

/-! ### Application to the curve space -/

/-- **The last step of 17.2.** Couplings of `reverseLaw P` and `P` that keep the two curves
within `ε` in `fd`, except with probability at most `ε`, for every `ε > 0`, give `reverseLaw P = P`. -/
theorem reverseLaw_eq_of_couplings (P : Measure Curve) [IsProbabilityMeasure P]
    [IsProbabilityMeasure (reverseLaw P)]
    (h : ∀ ε > 0, ∃ J : Measure (Curve × Curve), Coupling J (reverseLaw P) P ∧
      J {p | ε < p.1.fd p.2} ≤ ENNReal.ofReal ε) :
    reverseLaw P = P :=
  eq_of_couplings (reverseLaw P) P h

/-- Two observations with one law: if the first is taken under a probability measure, so is the
second one, and its source measure is a probability measure. -/
theorem isProb_of_laws {Ω Ω' Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') (ν : Measure Y)
    (D₀ : Ω → Y) (D₁ : Ω' → Y) (h0 : HasLawOn P D₀ ν) (h1 : HasLawOn Q D₁ ν) :
    IsProbabilityMeasure Q := by
  constructor
  have e0 : ν univ = 1 := by
    rw [← h0.2, Measure.map_apply_of_aemeasurable h0.1 MeasurableSet.univ, preimage_univ,
      measure_univ]
  have e1 : ν univ = Q univ := by
    rw [← h1.2, Measure.map_apply_of_aemeasurable h1.1 MeasurableSet.univ, preimage_univ]
  rw [← e1, e0]

/-- The boundary point at which the cuts of `n17_2` are used. -/
theorem realPt_one_mem : realPt 1 ∈ frontier half \ {pt 0, pole} := by
  have hnot : realPt 1 ∉ half := by
    rintro ⟨z, hz, hz1⟩
    have e : z = ((1 : ℝ) : ℂ) := OnePoint.coe_injective hz1
    have him : (0 : ℝ) < z.im := hz
    rw [e, Complex.ofReal_im] at him
    exact lt_irrefl 0 him
  have hcl : realPt 1 ∈ closure half := by
    have ht : Tendsto (fun n : ℕ => pt (1 + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I)) atTop
        (𝓝 (realPt 1)) := by
      have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => (1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop
          (𝓝 ((1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
        tendsto_const_nhds.add
          (((Complex.continuous_ofReal.tendsto 0).comp h0).mul tendsto_const_nhds)
      have e : (1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = ((1 : ℝ) : ℂ) := by simp
      rw [e] at h1
      exact (OnePoint.continuous_coe.tendsto _).comp h1
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
    refine ⟨1 + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I, ?_, rfl⟩
    show (0 : ℝ) < (1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
    positivity
  refine ⟨⟨hcl, fun h => hnot (interior_subset h)⟩, ?_⟩
  rintro (h | h)
  · have e : ((1 : ℝ) : ℂ) = 0 := OnePoint.coe_injective h
    exact one_ne_zero (Complex.ofReal_eq_zero.1 e)
  · exact OnePoint.coe_ne_infty _ h

end IGBlueprint.Lib.N17_2Couple
