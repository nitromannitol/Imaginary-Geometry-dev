import IGBlueprint.Laws

/-!
# Node 8.2, row 10 glue: a density gives a coupling (C1 board draft, not compiled)

IG.tex 3285-3300 (FarStage). The Girsanov step of row 10 (`N6_1Gir.girsanov_energy`, through the
6.1 pattern `N6_1Tilt.densityBound_of_setup`) gives the changed law as a density tilt
`ν = μ.withDensity ρ` of the original one, while `N8_2Up.FarStage` asks for a coupling under which
the two stages agree with probability tending to one. This module turns a density into a coupling:

* `exists_coupling_of_density`: for a probability measure `μ`, a measurable density `ρ` with
  `∫⁻ ρ dμ = 1` and any measurable reflexive relation `r`, there is a coupling `J` of `μ` and
  `μ.withDensity ρ` with `J {¬ r} ≤ ∫⁻ (1 - ρ) dμ`.

Construction: the common part `min ρ 1 · μ` on the diagonal, plus the normalized product of the two
excesses `(1 - ρ) · μ` and `(ρ - 1) · μ`, which have the same mass `ε = ∫⁻ (1 - ρ) dμ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N8_2DensCoup
open IGBlueprint

variable {S : Type} [MeasurableSpace S]

/-- **A density gives a coupling** whose disagreement mass is at most `∫⁻ (1 - ρ) dμ`. -/
theorem exists_coupling_of_density {μ : Measure S} [IsProbabilityMeasure μ] {ρ : S → ℝ≥0∞}
    (hρ : Measurable ρ) (h1 : ∫⁻ x, ρ x ∂μ = 1) {r : S → S → Prop}
    (hr : MeasurableSet {p : S × S | r p.1 p.2}) (hrefl : ∀ x, r x x) :
    ∃ J : Measure (S × S), Coupling J μ (μ.withDensity ρ) ∧
      J {p | ¬ r p.1 p.2} ≤ ∫⁻ x, (1 - ρ x) ∂μ := by
  -- the common part and the two excesses, pointwise
  have hm1 (x : S) : min (ρ x) 1 + (1 - ρ x) = 1 := by
    rcases le_total (ρ x) 1 with h | h
    · rw [min_eq_left h, add_tsub_cancel_of_le h]
    · rw [min_eq_right h, tsub_eq_zero_iff_le.2 h, add_zero]
  have hmρ (x : S) : min (ρ x) 1 + (ρ x - 1) = ρ x := by
    rcases le_total (ρ x) 1 with h | h
    · rw [min_eq_left h, tsub_eq_zero_iff_le.2 h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  have hmm : Measurable fun x => min (ρ x) 1 := hρ.min measurable_const
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ≥0∞, ε = ∫⁻ x, (1 - ρ x) ∂μ := ⟨_, rfl⟩
  rw [← hε]
  -- the masses
  have hmfin : ∫⁻ x, min (ρ x) 1 ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, (1 : ℝ≥0∞) ∂μ) ?_
      (lintegral_mono fun x => min_le_right _ _)
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_ne_top
  have hsum1 : ∫⁻ x, min (ρ x) 1 ∂μ + ε = 1 := by
    rw [hε, ← lintegral_add_left hmm]
    simp_rw [hm1]
    rw [lintegral_const, measure_univ, mul_one]
  have hsumρ : ∫⁻ x, min (ρ x) 1 ∂μ + ∫⁻ x, (ρ x - 1) ∂μ = 1 := by
    rw [← lintegral_add_left hmm]
    simp_rw [hmρ]
    exact h1
  have hεB : ∫⁻ x, (ρ x - 1) ∂μ = ε := (ENNReal.add_right_inj hmfin).1 (hsumρ.trans hsum1.symm)
  have hεfin : ε ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← hsum1]
    exact le_add_self
  have hAu : μ.withDensity (fun x => 1 - ρ x) univ = ε := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hε]
  have hBu : μ.withDensity (fun x => ρ x - 1) univ = ε := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hεB]
  -- normalizing a measure of mass `ε`
  have key (ν : Measure S) (hν : ν univ = ε) : (ε⁻¹ * ε) • ν = ν := by
    by_cases h0 : ε = 0
    · rw [h0] at hν
      rw [Measure.measure_univ_eq_zero.1 hν, smul_zero]
    · rw [ENNReal.inv_mul_cancel h0 hεfin, one_smul]
  have hdiag : Measurable fun x : S => (x, x) := measurable_id.prodMk measurable_id
  have hfd : (Prod.fst ∘ fun x : S => (x, x)) = id := rfl
  have hsd : (Prod.snd ∘ fun x : S => (x, x)) = id := rfl
  refine ⟨(μ.withDensity fun x => min (ρ x) 1).map (fun x => (x, x)) +
      ε⁻¹ • (μ.withDensity fun x => 1 - ρ x).prod (μ.withDensity fun x => ρ x - 1),
      ⟨?_, ?_⟩, ?_⟩
  · -- first marginal
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_map measurable_fst hdiag,
      hfd, Measure.map_id, Measure.map_fst_prod, hBu, smul_smul, key _ hAu,
      ← withDensity_add_left hmm,
      show ((fun x => min (ρ x) 1) + fun x => 1 - ρ x) = (1 : S → ℝ≥0∞) from funext hm1,
      withDensity_one]
  · -- second marginal
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_map measurable_snd hdiag,
      hsd, Measure.map_id, Measure.map_snd_prod, hAu, smul_smul, key _ hBu,
      ← withDensity_add_left hmm,
      show ((fun x => min (ρ x) 1) + fun x => ρ x - 1) = ρ from funext hmρ]
  · -- the disagreement mass
    have hset : {p : S × S | ¬ r p.1 p.2} = {p : S × S | r p.1 p.2}ᶜ := rfl
    have hempty : (fun x : S => (x, x)) ⁻¹' {p : S × S | r p.1 p.2}ᶜ = ∅ := by
      ext x
      simp [hrefl x]
    rw [hset, Measure.add_apply, Measure.map_apply hdiag hr.compl, hempty, measure_empty,
      zero_add, Measure.smul_apply, smul_eq_mul]
    calc ε⁻¹ * ((μ.withDensity fun x => 1 - ρ x).prod (μ.withDensity fun x => ρ x - 1))
          {p : S × S | r p.1 p.2}ᶜ
        ≤ ε⁻¹ * ((μ.withDensity fun x => 1 - ρ x).prod (μ.withDensity fun x => ρ x - 1)) univ :=
          mul_le_mul' le_rfl (measure_mono (subset_univ _))
      _ = ε⁻¹ * (ε * ε) := by
          rw [← univ_prod_univ, Measure.prod_prod, hAu, hBu]
      _ ≤ ε := by
          by_cases h0 : ε = 0
          · simp [h0]
          · exact (show ε⁻¹ * (ε * ε) = ε by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hεfin, one_mul]).le

end IGBlueprint.Lib.N8_2DensCoup
