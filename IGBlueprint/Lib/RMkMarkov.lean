import IGBlueprint.Lib.RMkGiven

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # Node 20.0: the Markov property of the one-force radial law

* `markov_given`: the second conjunct of `RadialMarkov` for the one-force word, for every record
  stop.
* `radialMarkov_of_resume`: `RadialMarkov` follows once the resume conjunct is known. -/

namespace IGBlueprint.Lib.RMk

open IGBlueprint IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneUnique
  IGBlueprint.Lib.RadTransfer

variable {q ρ μ w x : ℝ}

/-- **The restarted radial path given the record at a record stop.** -/
theorem markov_given (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) (τ : Radial → ℝ≥0)
    (hτ : RecordStop (radial q μ (CircleWord.one w (w + x) ρ)) Radial.past τ) :
    Given ((radial q μ (CircleWord.one w (w + x) ρ)).restrict {r | (τ r : ℝ≥0∞) < r.life})
      (fun r => r.record (CircleWord.one w (w + x) ρ) (τ r)) (fun r => r.rest (τ r))
      (fun z => radial q μ z.2.2) := by
  obtain ⟨P, hP, hB, -⟩ := exists_wiener
  have hBm := measurable_canonBM0
  have hBc := continuous_canonBM0
  have hrad : radial q μ (CircleWord.one w (w + x) ρ) = P.map (radProc q ρ μ w x canonBM0) :=
    radial_eq_map hρ hx hB hBm hBc canonBM0_zero
  have hlife : ∀ᵐ r ∂(P.map (radProc q ρ μ w x canonBM0)), r.life = ⊤ := by
    have hS : MeasurableSet {r : Radial | r.life = ⊤} :=
      measurable_life (measurableSet_singleton ⊤)
    exact (ae_map_iff (measurable_radProc hBm hBc hρ).aemeasurable hS).2
      (ae_of_all _ fun ω => radProc_life ω)
  rw [hrad] at hτ ⊢
  have hfull : ∀ᵐ r ∂(P.map (radProc q ρ μ w x canonBM0)),
      r ∈ {r : Radial | (τ r : ℝ≥0∞) < r.life} := by
    filter_upwards [hlife] with r h
    show (τ r : ℝ≥0∞) < r.life
    rw [h]
    exact ENNReal.coe_lt_top
  rw [Measure.restrict_eq_self_of_ae_mem hfull]
  obtain ⟨hτa, hτk⟩ := hτ
  have hτ₀ : Measurable (hτa.mk τ) := hτa.measurable_mk
  have heq := hτa.ae_eq_mk
  have hk₀ : ∀ t, Known (P.map (radProc q ρ μ w x canonBM0)) (observed fun r : Radial => r.past t)
      {r | hτa.mk τ r ≤ t} := by
    intro t
    obtain ⟨S, hS, hSe⟩ := hτk t
    refine ⟨S, hS, ?_⟩
    filter_upwards [hSe, heq] with r h1 h2
    show hτa.mk τ r ≤ t ↔ r ∈ S
    rw [← h2]
    exact h1
  have hg := given_comp hq hρ hx hB hBm hBc hτ₀ hk₀
  refine given_congr hg ?_ ?_
  · filter_upwards [heq] with r h
    rw [h]
  · filter_upwards [heq] with r h
    rw [h]

/-- **`RadialMarkov` for the one-force word, given the resume conjunct.** -/
theorem radialMarkov_of_resume (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    (hres : ∀ τ : Radial → ℝ≥0,
      RecordStop (radial q μ (CircleWord.one w (w + x) ρ)) Radial.past τ →
      ∀ᵐ r ∂(radial q μ (CircleWord.one w (w + x) ρ)).restrict
        {r | (τ r : ℝ≥0∞) < r.life}, r.resume (τ r)) :
    RadialMarkov q μ (CircleWord.one w (w + x) ρ) := by
  intro τ hτ
  exact ⟨hres τ hτ, markov_given hq hρ hx τ hτ⟩

end IGBlueprint.Lib.RMk
