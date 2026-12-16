import IGBlueprint.Lib.N1_1Stage

/-!
# Node 1.1: reduction to a right mark

`OneBody` restates the body of `S01.OneForceConclusion` (with `N1_2.QVBody` for
`S01.QuadraticVariation`). `MarkedFamily s F` is by definition the right family
`x ↦ inChart s.toRight (F x)`; `oneBody_of_right` turns the conclusion for that right family into
the conclusion for `F` on side `s`. For `s = right` the chart is the identity; for `s = left` the
stage laws are reflected (`N1_1Stage`), and `F x` is recovered as the mirror image of the right
family, since the mirror is an involution.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_1

open IGBlueprint

/-- The body of `S01.OneForceConclusion`. -/
def OneBody (s : Side) (F : ℝ → Measure Curve) (q ρ : ℝ) : Prop :=
  0 ≤ q ∧ -2 < ρ ∧ ∀ x, 0 ≤ x →
    ∃ ν, IsStageLaw q (.one s (s.sign*x) ρ) ν ∧ HasLawOn ν Stage.path (F x) ∧
      N1_2.QVBody ν q ∧ (∀ᵐ a ∂ν, a.life = ⊤ ∧ a.toDrive.transports (.one s (s.sign*x) ρ)) ∧
      (q = 0 → Deterministic (F x) ∧
        ∀ᵐ a ∂ν, ∀ t : ℝ≥0, (a.V s 0 t - a.W t)^2 = x^2 + 2*(ρ+2)*(t : ℝ))

theorem inChart_id (μ : Measure Curve) : inChart id μ = μ := by
  unfold inChart
  have : (fun c : Curve => c.map id) = id := funext map_id
  rw [this, Measure.map_id]

theorem toRight_right : Side.right.toRight = id := rfl

theorem toRight_left : Side.left.toRight = mirror := rfl

theorem inChart_mirror (μ : Measure Curve) : inChart mirror μ = μ.map (cmap iso_mirror) := by
  unfold inChart
  rw [map_eq_cmap' iso_mirror]

/-- The path law of the reflected stage law is the mirrored path law. -/
theorem hasLawOn_refl {ν : Measure Stage} {μ : Measure Curve} (hlaw : HasLawOn ν Stage.path μ)
    (hgood : ∀ᵐ a ∂ν, a ∈ PathMeasurable.good) :
    HasLawOn (ν.map reflStage) Stage.path (inChart mirror μ) := by
  have hr := measurable_reflStage
  have hrr := reflStage_reflStage
  have hp := hlaw.1
  have hae : (Stage.path ∘ reflStage) =ᵐ[ν] (cmap iso_mirror ∘ Stage.path) := by
    filter_upwards [hgood] with a ha
    exact path_refl ha
  have hpr : AEMeasurable (Stage.path ∘ reflStage) ν :=
    ((measurable_cmap iso_mirror).comp_aemeasurable hp).congr hae.symm
  have hp' : AEMeasurable Stage.path (ν.map reflStage) := by
    have := aemeasurable_map_invol hr hrr hpr
    have e : (Stage.path ∘ reflStage) ∘ reflStage = Stage.path :=
      funext fun a => by simp only [Function.comp_apply, hrr]
    rwa [e] at this
  refine ⟨hp', ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hp' hr.aemeasurable, Measure.map_congr hae,
    inChart_mirror, ← hlaw.2,
    AEMeasurable.map_map_of_aemeasurable (measurable_cmap iso_mirror).aemeasurable hp]

theorem deterministic_mirror {μ : Measure Curve} (h : Deterministic μ) :
    Deterministic (inChart mirror μ) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨cmap iso_mirror c, by rw [inChart_mirror, Measure.map_dirac' (measurable_cmap _)]⟩

/-- **Reduction to the right mark.** -/
theorem oneBody_of_right (s : Side) (F : ℝ → Measure Curve) (q ρ : ℝ)
    (h : OneBody .right (fun x => inChart s.toRight (F x)) q ρ) : OneBody s F q ρ := by
  cases s
  · obtain ⟨hq, hρ, hx⟩ := h
    refine ⟨hq, hρ, fun x hx0 => ?_⟩
    obtain ⟨ν, hν, hlaw, hqv, hae, hdet⟩ := hx x hx0
    have e1 : Side.right.sign * x = x := one_mul x
    have e2 : Side.left.sign * x = -x := by simp [Side.sign]
    rw [e1] at hν hae
    rw [e2]
    have hgood : ∀ᵐ a ∂ν, a ∈ PathMeasurable.good := by
      obtain ⟨e, X, ⟨hXm, -, hgen⟩, hX⟩ := hν
      rw [← hX.2]
      exact (ae_map_iff hXm.aemeasurable PathMeasurable.measurableSet_good).2
        (by filter_upwards [hgen] with ω hω; exact PathMeasurable.good_of_generated hω.2)
    have hF : F x = inChart mirror (inChart Side.left.toRight (F x)) := by
      rw [← toRight_left, inChart_toRight_invol]
    refine ⟨ν.map reflStage, isStageLaw_refl hν, ?_, qv_refl hqv, ?_, fun h0 => ?_⟩
    · rw [hF]
      exact hasLawOn_refl hlaw hgood
    · refine ae_map_invol measurable_reflStage reflStage_reflStage ?_
      filter_upwards [hae] with a ha
      exact ⟨ha.1, transports_refl ha.2⟩
    · obtain ⟨hd, hV⟩ := hdet h0
      refine ⟨hF ▸ deterministic_mirror hd, ?_⟩
      refine ae_map_invol measurable_reflStage reflStage_reflStage ?_
      filter_upwards [hV] with a ha t
      rw [← ha t]
      show (-a.V Side.right 0 t - -a.W t) ^ 2 = _
      ring
  · simpa only [toRight_right, inChart_id] using h

end IGBlueprint.Lib.N1_1
