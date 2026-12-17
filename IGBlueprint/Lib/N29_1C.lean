import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N24_5H
import IGBlueprint.S23

/-!
# Node 29.1, step 3: the sampled log lines are proper lines

Almost every ray of the entrance law has the regularity `LogProps` (generation from node 20.0,
transience from node 20.1, nonzero tip and simple lifts from node 23.1). In a ray family in the
plane every sampled ray is a deck index shift of such a ray, so all its log lines are proper
lines as soon as the log tip of the ray is continuous.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

theorem ae_logProps {p : Seed} (hp : p.good) (hq : p.q < 4) : ∀ᵐ e ∂p.rayLaw, LogProps e := by
  have hL := (N24_5.planeLaw_rayLaw hp).2.1
  have hT := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  have hO := (n23_1 p hp hq).1
  filter_upwards [hL, hT, hO] with e he ht ho
  have hg := he.1
  exact {
    cont := N24_5.continuous_η_of_generated hg
    zero := (hg 0).1
    infty := N24_5.tendsto_cobounded_of_pt ht
    tip := fun t => ((hg t).2.2.2 t le_rfl).2.1
    ne := fun t => ((ho t).2.2 t le_rfl).1
    lift := fun T => (ho T).2.1 }

theorem ae_entrance_fst {p : Seed} (hp : p.good) {Q : PlaneRay → Prop}
    (h : ∀ᵐ e ∂p.rayLaw, Q e) : ∀ᵐ y ∂entrance p, Q y.1 := by
  rw [← N24_5.map_fst_entrance hp] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

variable {Ω : Type} [MeasurableSpace Ω]

/-- In a plane ray family each sampled ray is, almost surely, a deck index shift of a ray with
the regularity `LogProps` and with any further almost sure property `Q` of the entrance law. -/
theorem ae_sample_shift {ι : Type} [Countable ι] {p : Seed} {P : Measure Ω} {z : ι → ℂ}
    {θ : ι → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → ι → Ray} (hp : p.good)
    (hg : RayFamily (Background.plane p.r) p P z θ h γ) {Q : PlaneRay → Prop}
    (hQ : ∀ᵐ e ∂p.rayLaw, Q e) :
    ∀ᵐ x ∂P, ∀ k, ∃ e : PlaneRay, Q e ∧ ∃ i : ℤ, γ x k = (e.addIndex i).sequence := by
  rw [ae_all_iff]
  intro k
  have hs := (hg.2.2.2.1 k).2.2
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, if_true] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have h1 : ∀ᵐ x ∂P, Q (e x) := by
    have := ae_entrance_fst hp hQ
    rw [← hlaw.2] at this
    exact ae_of_ae_map hlaw.1 this
  filter_upwards [h1, hal] with x hx hx'
  obtain ⟨i, -, hi⟩ := hx'
  exact ⟨e x, hx, i, hi⟩

/-- The `line` clause of node 29.1, given the continuity of the log tip for almost every ray. -/
theorem ae_isLine {ι : Type} [Countable ι] {p : Seed} {P : Measure Ω} {z : ι → ℂ}
    {θ : ι → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → ι → Ray} (hp : p.good)
    (hq : p.q < 4) (hg : RayFamily (Background.plane p.r) p P z θ h γ)
    (hcont : ∀ᵐ e ∂p.rayLaw, Continuous e.tipLog) :
    ∀ᵐ x ∂P, ∀ k (φ : ℝ) (j : ℤ), IsLine (Passage.logLine ⊤ (γ x k) p φ j) := by
  have hQ : ∀ᵐ e ∂p.rayLaw, LogProps e ∧ Continuous e.tipLog := by
    filter_upwards [ae_logProps hp hq, hcont] with e h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [ae_sample_shift hp hg hQ] with x hx
  intro k φ j
  obtain ⟨e, ⟨he, hc⟩, i, hi⟩ := hx k
  rw [hi]
  exact isLine_logLine he hc i j p φ

end IGBlueprint.Lib.N29_1
