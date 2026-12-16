import IGBlueprint.Lib.OneLaw

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # One force: pathwise identification and uniqueness in law

Every solution of the one-force radial equation is almost surely the radial process of a continuous
version of its Brownian motion (`ae_eq_radProc`, by pathwise uniqueness for the gap equation,
`GapContraction.gapContraction`). Its law is therefore the image of the law of that path on
`CPath`, which does not depend on the space (`QuantumZipper.RS.map_toCPath_eq`): the radial law
exists and is unique (`existsUnique_radialLaw`), and equals the law of `radProc` of any Brownian
motion with continuous paths started at zero (`radial_eq_map`). -/

namespace IGBlueprint.Lib.OneUnique

open IGBlueprint IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
open QuantumZipper.RS (CPath canonBM toCPath)

variable {q ρ μ w x : ℝ}

section Identify

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem ae_eq_radProc (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (h : RadialSDE q μ (CircleWord.one w (w + x) ρ) P F X B) {B' : ℝ≥0 → Ω → ℝ}
    (hB' : IsBrownianReal B' P) (hm : ∀ t, Measurable (B' t)) (hc : ∀ ω, Continuous (B' · ω))
    (h0 : ∀ ω, B' 0 ω = 0) (hae : ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω) :
    ∀ᵐ ω ∂P, X ω = radProc q ρ μ w x B' ω := by
  filter_upwards [h.2.2.2.2, hae, ae_fin_eq (μ := μ) (q := q) hB' hm hc hρ hx]
    with ω hsol hBeq ⟨hfin, heq⟩
  have hb : (fun t => B t ω) = fun t => B' t ω := funext fun t => (hBeq t).symm
  rw [hb] at hsol
  have g1 := goodGap_of_solves hρ hsol
  have g2 := goodGap_gapPath hc hρ hfin heq
  have e1 := gapEq_of_goodGap g1 (h0 ω)
  have e2 := gapEq_of_goodGap g2 (h0 ω)
  have z1 := goodGap_zero g1 (h0 ω)
  have z2 := goodGap_zero g2 (h0 ω)
  have hcon := GapContraction.gapContraction q ρ μ hρ.le _ _ _ e1 e2
  have hG : (fun t => (X ω).V 0 t - (X ω).W t) = gapPath q ρ μ x B' ω := by
    funext t
    have := hcon 0 t bot_le
    rw [z1, z2, sub_self, abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  refine (eq_build_of_solves hρ hsol).trans ?_
  rw [hG]
  unfold radProc
  rw [if_pos hfin]

end Identify

/-! ### The law -/

theorem radProc_canon {Ω : Type} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (B · ω)) :
    radProc q ρ μ w x B = radProc q ρ μ w x canonBM ∘ toCPath B hc := rfl

theorem measurable_radProc_canon (hρ : -2 < ρ) : Measurable (radProc q ρ μ w x canonBM) :=
  measurable_radProc QuantumZipper.RS.measurable_canonBM QuantumZipper.RS.continuous_canonBM hρ

theorem map_eq_of_radialSDE (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {Ω : Type}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial}
    {B : ℝ≥0 → Ω → ℝ} (h : RadialSDE q μ (CircleWord.one w (w + x) ρ) P F X B) :
    ∃ (B' : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B' t)) (hc : ∀ ω, Continuous (B' · ω)),
      IsBrownianReal B' P ∧
      P.map X = (P.map (toCPath B' hc)).map (radProc q ρ μ w x canonBM) := by
  obtain ⟨B', hm, hc, h0, hB', hae⟩ := QuantumZipper.RS.exists_good_version0 h.2.2.1.1
  refine ⟨B', hm, hc, hB', ?_⟩
  rw [Measure.map_map (measurable_radProc_canon hρ) (QuantumZipper.RS.measurable_toCPath hm hc),
    ← radProc_canon hc]
  exact Measure.map_congr (ae_eq_radProc hρ hx h hB' hm hc h0 hae)

/-- **Uniqueness in law.** -/
theorem radialLaw_unique (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {ν₁ ν₂ : Measure Radial}
    (h₁ : RadialLaw q μ (CircleWord.one w (w + x) ρ) ν₁)
    (h₂ : RadialLaw q μ (CircleWord.one w (w + x) ρ) ν₂) : ν₁ = ν₂ := by
  obtain ⟨e₁, F₁, X₁, B₁, hs₁, -, hl₁⟩ := h₁
  obtain ⟨e₂, F₂, X₂, B₂, hs₂, -, hl₂⟩ := h₂
  haveI := hs₁.1
  haveI := hs₂.1
  obtain ⟨B₁', hm₁, hc₁, hB₁, hmap₁⟩ := map_eq_of_radialSDE hρ hx hs₁
  obtain ⟨B₂', hm₂, hc₂, hB₂, hmap₂⟩ := map_eq_of_radialSDE hρ hx hs₂
  rw [← hl₁, ← hl₂, hmap₁, hmap₂, QuantumZipper.RS.map_toCPath_eq hB₁.toIsPreBrownianReal
    hB₂.toIsPreBrownianReal hm₁ hm₂ hc₁ hc₂]

/-- The law of `radProc` of a Brownian motion is a radial law. -/
theorem radialLaw_map (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) :
    RadialLaw q μ (CircleWord.one w (w + x) ρ) (P.map (radProc q ρ μ w x B)) :=
  ⟨⟨Ω, mΩ, P⟩, radFilt q ρ μ x hBm hBc hρ, radProc q ρ μ w x B, B,
    radialSDE_radProc hB hBm hBc hB0 hρ hx,
    (measurable_radProc hBm hBc hρ).aemeasurable, rfl⟩

/-- A Brownian motion with continuous paths started at zero on a `Type`. -/
theorem exists_goodBM : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P ∧
    (∀ r, Measurable (B r)) ∧ (∀ ω, Continuous (B · ω)) ∧ ∀ ω, B 0 ω = 0 := by
  obtain ⟨B₀, hB₀⟩ := QuantumZipper.BMExist.exists_isBrownianReal_stdP
  obtain ⟨B, hBm, hBc, hB0, hB, -⟩ := QuantumZipper.RS.exists_good_version0 hB₀
  exact ⟨ℕ → ℝ, inferInstance, LQGDimension.ExistAsm.stdP, inferInstance, B, hB, hBm, hBc, hB0⟩

/-- **Existence and uniqueness of the one-force radial law.** -/
theorem existsUnique_radialLaw (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    ∃! ν, RadialLaw q μ (CircleWord.one w (w + x) ρ) ν := by
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := exists_goodBM
  exact ⟨_, radialLaw_map hρ hx hB hBm hBc hB0, fun ν hν =>
    radialLaw_unique hρ hx hν (radialLaw_map hρ hx hB hBm hBc hB0)⟩

theorem radialLaw_radial (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    RadialLaw q μ (CircleWord.one w (w + x) ρ) (radial q μ (CircleWord.one w (w + x) ρ)) :=
  Classical.epsilon_spec (existsUnique_radialLaw hρ hx).exists

/-- **The radial law is the law of `radProc` of any Brownian motion.** -/
theorem radial_eq_map (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) :
    radial q μ (CircleWord.one w (w + x) ρ) = P.map (radProc q ρ μ w x B) :=
  radialLaw_unique hρ hx (radialLaw_radial hρ hx) (radialLaw_map hρ hx hB hBm hBc hB0)

theorem measurable_life : Measurable fun r : Radial => r.life := by
  have hg : Measurable fun r : Radial => (r.W, r.V, r.life,
      decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) := Measurable.of_comap_le le_rfl
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hg))

theorem ae_life_top (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.one w (w + x) ρ), r.life = ⊤ := by
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := exists_goodBM
  rw [radial_eq_map hρ hx hB hBm hBc hB0]
  have hS : MeasurableSet {r : Radial | r.life = ⊤} :=
    measurable_life (measurableSet_singleton ⊤)
  exact (ae_map_iff (measurable_radProc hBm hBc hρ).aemeasurable hS).2
    (Eventually.of_forall fun ω => radProc_life ω)

end IGBlueprint.Lib.OneUnique
