import IGBlueprint.Lib.N21_3Adm

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory

/-! # Node 21.3: conditional characters of tests chosen at the cut

IG.tex 9149 ("Condition at a fixed exterior cut"): the averaging test of harmonic averaging is the
push of a radial test by the exterior chart at the cut, so it depends on the observed history.
`ModGreenGiven` gives the conditional characters only for fixed tests. Here the identity is
extended to tests chosen at the cut with countably many values: if `B i` are events of the
conditioning `σ`-algebra covering almost everything and the test is `ψ i` on `B i`, then
(`condExp_character_piecewise`)

  `P[char φ_x | G] = charGaussian (M x φ_x) (greenCov (A x) φ_x φ_x)`  a.e.

The integrability of each fixed character is forced by the frozen identity itself
(`integrable_character_of_modGreenGiven`: a non-integrable function has conditional expectation
`0`, while `charGaussian` never vanishes). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- Conditional expectations agree on pieces where the functions agree. -/
theorem condExp_eq_on_pieces {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ι : Type} [Countable ι] {B : ι → Set Ω}
    (hB : ∀ i, MeasurableSet[G] (B i)) {F : ι → Ω → ℂ} {f : Ω → ℂ}
    (hfF : ∀ i, ∀ x ∈ B i, f x = F i x) (hF : ∀ i, Integrable (F i) P) (hf : Integrable f P) :
    ∀ᵐ x ∂P, ∀ i, x ∈ B i → P[f | G] x = P[F i | G] x := by
  rw [ae_all_iff]
  intro i
  have h1 := condExp_indicator hf (hB i)
  have h2 := condExp_indicator (hF i) (hB i)
  have he : (B i).indicator f = (B i).indicator (F i) :=
    indicator_congr fun x hx => hfF i x hx
  rw [he] at h1
  filter_upwards [h1, h2] with x hx1 hx2 hxB
  have := hx1.symm.trans hx2
  rwa [indicator_of_mem hxB, indicator_of_mem hxB] at this

/-- A bounded function agreeing on countably many measurable pieces covering almost everything
with integrable functions is integrable. -/
theorem integrable_of_pieces {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ι : Type} [Countable ι] {B : ι → Set Ω}
    (hB : ∀ i, MeasurableSet (B i)) (hcov : ∀ᵐ x ∂P, ∃ i, x ∈ B i) {F : ι → Ω → ℂ}
    {f : Ω → ℂ} (hfF : ∀ i, ∀ x ∈ B i, f x = F i x) (hF : ∀ i, Integrable (F i) P)
    (hb : ∀ x, ‖f x‖ ≤ 1) : Integrable f P := by
  have hU : P.restrict (⋃ i, B i) = P :=
    Measure.restrict_eq_self_of_ae_mem (hcov.mono fun x hx => mem_iUnion.2 hx)
  have hm : AEStronglyMeasurable f P := by
    rw [← hU, aestronglyMeasurable_iUnion_iff]
    intro i
    exact (hF i).aestronglyMeasurable.restrict.congr
      ((ae_restrict_mem (hB i)).mono fun x hx => (hfF i x hx).symm)
  exact Integrable.of_bound (C := 1) hm (.of_forall hb)

theorem norm_character {U : Window} {r : ℝ} (h : ModField U r) (φ : Test U) :
    ‖h.character φ‖ = 1 := by
  simp only [ModField.character, cis]
  exact Complex.norm_exp_ofReal_mul_I _

theorem charGaussian_ne_zero (m v : ℝ) : charGaussian m v ≠ 0 := Complex.exp_ne_zero _

/-- **Each fixed resonant character is integrable** under `ModGreenGiven`. -/
theorem integrable_character_of_modGreenGiven {U : Window} {r : ℝ} {Ω : Type}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → ModField U r} {M : Ω → Fld U} {A : Ω → Set ℂ} (hM : @ModGreenGiven U r Ω mΩ P G h M A)
    {φ : Test U} (hφ : resonant r φ) : Integrable (fun ω => (h ω).character φ) P := by
  by_contra hni
  have h0 := hM.2.2 φ hφ
  rw [condExp_of_not_integrable hni] at h0
  obtain ⟨x, hx⟩ := h0.exists
  exact charGaussian_ne_zero _ _ hx.symm

/-- **Conditional characters of a test chosen with countably many values.** The pieces need
only be events of the conditioning `σ`-algebra (for instance of the record filtration at the
cut `s ≤ t`). -/
theorem condExp_character_piecewise {U : Window} {r : ℝ} {Ω : Type}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {h : Ω → ModField U r} {M : Ω → Fld U} {A : Ω → Set ℂ}
    (hM : @ModGreenGiven U r Ω mΩ P G h M A) {ι : Type} [Countable ι] {B : ι → Set Ω}
    (hB : ∀ i, MeasurableSet[G] (B i)) (hcov : ∀ᵐ x ∂P, ∃ i, x ∈ B i) (ψ : ι → Test U)
    (hψ : ∀ i, resonant r (ψ i)) (φ : Ω → Test U) (hφ : ∀ i, ∀ x ∈ B i, φ x = ψ i) :
    P[fun x => (h x).character (φ x) | G] =ᵐ[P]
      fun x => charGaussian (M x (φ x)) (greenCov (A x) (φ x) (φ x)) := by
  have hF : ∀ i, Integrable (fun x => (h x).character (ψ i)) P := fun i =>
    integrable_character_of_modGreenGiven hM (hψ i)
  have hfF : ∀ i, ∀ x ∈ B i, (h x).character (φ x) = (h x).character (ψ i) := fun i x hx => by
    rw [hφ i x hx]
  have hf : Integrable (fun x => (h x).character (φ x)) P :=
    integrable_of_pieces (fun i => hG _ (hB i)) hcov hfF hF fun x => (norm_character _ _).le
  have hpieces := condExp_eq_on_pieces hB hfF hF hf
  have hfix : ∀ᵐ x ∂P, ∀ i, P[fun x => (h x).character (ψ i) | G] x =
      charGaussian (M x (ψ i)) (greenCov (A x) (ψ i) (ψ i)) := by
    rw [ae_all_iff]; exact fun i => hM.2.2 (ψ i) (hψ i)
  filter_upwards [hpieces, hfix, hcov] with x hx1 hx2 ⟨i, hi⟩
  rw [hx1 i hi, hx2 i, hφ i x hi]

end IGBlueprint.Lib.N21_3
