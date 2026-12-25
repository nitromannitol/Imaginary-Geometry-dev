import MoT.S06P9H
import MoT.S06P5

/-!
# 6.P9b and 6.P9c: the positions of the components in the sample, and the clock (09-marks 312 to 335)

`S06P5.n6_P7b` is not used: the clock is Borel because the area observations (6.P2) are stopping times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P9

open Anc6 Sk06 S06P2

section Expl

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

/-- Almost surely the path is good and the realized chain is good. -/
theorem ae_both (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos)
    {X : Type} [MeasurableSpace X] {μ : Measure X} {r : Ω × X → RawChain HField} (hr : Realizes (E.stop 0).measurableSpace γ w P D S H μ r) :
    ∀ᵐ p ∂P.prod μ, Path γ D S H pos p.1 ∧ Good γ w (r p) := by
  have := hr.prob
  have h1 : ∀ᵐ p ∂P.prod μ, Path γ D S H pos p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_path E)
  have h2 : ∀ᵐ p ∂P.prod μ, Good γ w (r p) := ae_of_ae_map hr.law.1 (by rw [hr.law.2]; exact ae_chain hγ hw hw')
  exact h1.and h2

/-- The clock, on the event on which the positions are as in 6.P9b. -/
theorem clock_props (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {ω : Ω} {r : RawChain HField} {e : Gap D S ω → ℕ}
    (Q : Placed γ w D S H pos ω r e) :
    (Continuous (clockA γ w D S H ω) ∧ Monotone (clockA γ w D S H ω) ∧ clockA γ w D S H ω (S 0 ω) = 0 ∧
      (∀ g : Gap D S ω, ∀ t ∈ Icc g.1.1 g.1.2, clockA γ w D S H ω t = clockA γ w D S H ω g.1.2) ∧
      ∀ m, CountClock D S ω γ w H m (clockA γ w D S H ω)) ∧
    ∀ g : Gap D S ω, (clockA γ w D S H ω g.1.2 : ℝ) = lab r (e g) := by
  have h : clockA γ w D S H ω = clock₀ S r e := clockA_eq (Q.count hγ hw hw' .area)
  rw [h]
  refine ⟨⟨Q.fam.continuous, Q.fam.mono, Q.fam.zero fun g => g.2.2, fun g t ht => ?_, Q.count hγ hw hw'⟩, fun g => ?_⟩
  · exact (Q.fam.on_gap g ht).trans (Q.fam.at_end g).symm
  · have h1 : clock₀ S r e g.1.2 = (lab r (e g)).toNNReal := Q.fam.at_end g
    rw [h1, Real.coe_toNNReal _ (Q.good.pos _ (Q.sits.some g)).le]

end Expl

/-- **6.P9b, the components are an initial segment of the sample**, each block through a finite label; all beads if the total area is infinite. -/
theorem initial : ∀ {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos)
    {X : Type} [MeasurableSpace X] {μ : Measure X} {r : Ω × X → RawChain HField} (hr : Realizes (E.stop 0).measurableSpace γ w P D S H μ r),
    ∀ᵐ p ∂P.prod μ, ∃ (Λ : ℝ≥0∞) (e : Gap D S p.1 → ℕ), SitsIn Gap.before (Gap.bead γ H) (r p) e ∧ Initial (r p) Λ (range e) ∧
      (∀ j, ∃ Λj : ℝ≥0, Initial (r p) Λj (e '' {g | g.1.2 ≤ S j p.1})) ∧
      (∑' g : Gap D S p.1, g.area γ H = ⊤ → range e = {n | (r p n).isSome}) := by
  intro γ w Ω mΩ P _ 𝒢 D S H pos hγ hw hw' E X _ μ r hr
  have := hr.prob
  filter_upwards [ae_both hγ hw hw' E hr, hr.agree, Measure.quasiMeasurePreserving_fst.ae (MoT.S06P5.n6_P7a hγ hw hw' E),
    Measure.quasiMeasurePreserving_fst.ae (MoT.S06P5.n6_P5 hγ hw hw' E)] with p h1 h2 h3 h4
  exact Pair.positions (pos := pos) (w := w) ⟨h1.1, fun n j => (h3 _).1 j, fun n => (h3 _).2.1, fun n => (h3 _).2.2, fun j => h4.2 _ j, h1.2, h2⟩

/-- **6.P9c, the clock** on the original space: continuous, constant on closed gaps, equal there to the label, limit of the normalized counts for all four sizes. -/
theorem clock : ∀ {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos)
    {X : Type} [MeasurableSpace X] {μ : Measure X} {r : Ω × X → RawChain HField} (hr : Realizes (E.stop 0).measurableSpace γ w P D S H μ r)
    {e : ∀ p : Ω × X, Gap D S p.1 → ℕ} (he : ∀ᵐ p ∂P.prod μ, SitsIn Gap.before (Gap.bead γ H) (r p) (e p) ∧ (∃ Λ : ℝ≥0∞, Initial (r p) Λ (range (e p))) ∧
      ∀ j, ∃ Λj : ℝ≥0, Initial (r p) Λj (e p '' {g | g.1.2 ≤ S j p.1})),
    ∃ ℓ : Ω → ℝ≥0 → ℝ≥0, (∀ t, AEMeasurable (fun ω => ℓ ω t) P) ∧
      (∀ᵐ ω ∂P, Continuous (ℓ ω) ∧ Monotone (ℓ ω) ∧ ℓ ω (S 0 ω) = 0 ∧
        (∀ g : Gap D S ω, ∀ t ∈ Icc g.1.1 g.1.2, ℓ ω t = ℓ ω g.1.2) ∧ ∀ m, CountClock D S ω γ w H m (ℓ ω)) ∧
      ∀ᵐ p ∂P.prod μ, ∀ g : Gap D S p.1, (ℓ p.1 g.1.2 : ℝ) = lab (r p) (e p g) := by
  intro γ w Ω mΩ P _ 𝒢 D S H pos hγ hw hw' E X _ μ r hr e he
  have := hr.prob
  have hQ : ∀ᵐ p ∂P.prod μ, Placed γ w D S H pos p.1 (r p) (e p) := by
    filter_upwards [ae_both hγ hw hw' E hr, he] with p h1 h2 using ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2⟩
  have hω : ∀ᵐ ω ∂P, ∃ (s : RawChain HField) (f : Gap D S ω → ℕ), Placed γ w D S H pos ω s f := by
    filter_upwards [Measure.ae_ae_of_ae_prod hQ] with ω h
    obtain ⟨x, hx⟩ := h.exists
    exact ⟨_, _, hx⟩
  refine ⟨clockA γ w D S H, fun t => ?_, ?_, ?_⟩
  · have h1 : AEMeasurable (fun ω => (clockA γ w D S H ω t : ℝ)) P := by
      refine aemeasurable_of_tendsto_metrizable_ae atTop
        (f := fun n ω => (obsNum γ D S H (lev n) t ω).toReal / (tailOf γ w .area (lev n)).toReal)
        (fun n => (aemeasurable_obsNum E (lev_pos n) t).ennreal_toReal.div_const _) ?_
      filter_upwards [hω] with ω h
      obtain ⟨s, f, Q⟩ := h
      rw [clockA_eq (Q.count hγ hw hw' .area)]
      exact tendsto_obsNum hγ hw hw' Q t
    refine h1.real_toNNReal.congr (ae_of_all _ fun ω => ?_)
    exact Real.toNNReal_coe
  · filter_upwards [hω] with ω h
    obtain ⟨s, f, Q⟩ := h
    exact (clock_props hγ hw hw' Q).1
  · filter_upwards [hQ] with p Q using (clock_props hγ hw hw' Q).2

end MoT.S06P9
