import IGBlueprint.Lib.N21_1
import IGBlueprint.S20

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Classical Real

namespace IGBlueprint.Lib.N21_1

open IGBlueprint

/-! Node 21.1, lifetime clause: for any radial law (and hence for `radial q μ a` once one
exists), the lifetime vanishes almost surely exactly on killed words. -/

theorem measurable_life : Measurable Radial.life := by
  have hF : Measurable (fun r : Radial =>
      (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) :=
    comap_measurable _
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hF))

theorem measurableSet_life_iff (p : Prop) : MeasurableSet {r : Radial | r.life = 0 ↔ p} := by
  by_cases hp : p
  · have e : {r : Radial | r.life = 0 ↔ p} = Radial.life ⁻¹' {0} := by
      ext r; simp [hp]
    rw [e]
    exact measurable_life (measurableSet_singleton 0)
  · have e : {r : Radial | r.life = 0 ↔ p} = (Radial.life ⁻¹' {0})ᶜ := by
      ext r; simp [hp]
    rw [e]
    exact (measurable_life (measurableSet_singleton 0)).compl

/-- Every radial law has lifetime zero almost surely exactly on killed words. -/
theorem radialLaw_life {q μ : ℝ} {a : CircleWord} {ν : Measure Radial}
    (h : RadialLaw q μ a ν) : ∀ᵐ r ∂ν, (r.life = 0 ↔ a.killed) := by
  obtain ⟨e, F, X, B, hS, hL⟩ := h
  rw [← hL.2, ae_map_iff hL.1 (measurableSet_life_iff a.killed)]
  obtain ⟨-, -, hB, -, hsol⟩ := hS
  filter_upwards [hsol, hB.1.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h1 h2
  exact life_eq_zero_iff_killed h1 h2

/-- The lifetime clause of 21.1 for the chosen law, given that some radial law exists. -/
theorem radial_life {q μ : ℝ} {a : CircleWord} (h : ∃ ν, RadialLaw q μ a ν) :
    ∀ᵐ r ∂radial q μ a, (r.life = 0 ↔ a.killed) :=
  radialLaw_life (Classical.epsilon_spec h)

/-- Assembly of the last conjunct of 21.1 from validity. -/
theorem radial_valid_life {q μ : ℝ} {a : CircleWord} (h : ∃ ν, RadialLaw q μ a ν)
    (hv : ∀ᵐ r ∂radial q μ a, r.valid) :
    ∀ᵐ r ∂radial q μ a, r.valid ∧ (r.life = 0 ↔ a.killed) := by
  filter_upwards [hv, radial_life h] with r h1 h2
  exact ⟨h1, h2⟩

/-- A one-force word with weight above `-2` is never killed. -/
theorem one_not_killed (w x ρ : ℝ) (hr : -2 < ρ) : ¬ (CircleWord.one w (w + x) ρ).killed := by
  have hgap : ∀ y : ℝ, (CircleWord.one w (w + x) ρ).atGap y = if x = y then ρ else 0 := by
    intro y
    show (∑ i : Fin 1, if (CircleWord.one w (w + x) ρ).gap i = y then
      (CircleWord.one w (w + x) ρ).ρ i else 0) = _
    rw [Fin.sum_univ_one]
    simp [CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns, CircleWord.ρ,
      CircleWord.one]
  unfold CircleWord.killed
  rw [hgap, hgap]
  rw [not_or]
  constructor <;> split_ifs <;> (push_neg; linarith)

/-- The radial conjuncts of 21.1 for one-force words, from node 20.0. -/
theorem radial_one (q ρ μ w x : ℝ) (hq : 0 < q) (hr : -2 < ρ) (hx : x ∈ Icc (0 : ℝ) (2 * π)) :
    let a := CircleWord.one w (w + x) ρ
    (∃! ν, RadialLaw q μ a ν) ∧ RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a, r.valid ∧ (r.life = 0 ↔ a.killed) := by
  intro a
  obtain ⟨-, -, -, h4, -⟩ := IGBlueprint.n20_0 q ρ μ hq hr
  obtain ⟨hu, hs, hm, hae⟩ := h4 w x hx
  refine ⟨hu, hs, hm, ?_⟩
  filter_upwards [hae] with r hr'
  refine ⟨hr'.2, ?_⟩
  rw [hr'.1]
  simp only [ENNReal.top_ne_zero, false_iff]
  exact one_not_killed w x ρ hr

end IGBlueprint.Lib.N21_1
