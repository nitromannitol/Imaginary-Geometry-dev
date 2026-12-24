import IGBlueprint.Lib.AeFactor

/-!
# A value fixed by the data is a measurable function of the data

On a standard Borel space, let `f` take the same value at any two points of a full set which have
the same data `π`. Then `f` is almost surely a measurable function of `π`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.P4R1D

theorem factor_of_same {Ω C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C]
    [StandardBorelSpace C] {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → C} (hπ : AEMeasurable π P)
    {f : Ω → ℝ} (hf : AEMeasurable f P) {good : Ω → Prop} (hgood : ∀ᵐ ω ∂P, good ω)
    (hsame : ∀ ω ω', good ω → good ω' → π ω = π ω' → f ω = f ω') :
    ∃ F : C → ℝ, Measurable F ∧ ∀ᵐ ω ∂P, f ω = F (π ω) := by
  classical
  have hall : ∀ᵐ ω ∂P, good ω ∧ π ω = hπ.mk π ω ∧ f ω = hf.mk f ω := by
    filter_upwards [hgood, hπ.ae_eq_mk, hf.ae_eq_mk] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  set N := toMeasurable P {ω | ¬(good ω ∧ π ω = hπ.mk π ω ∧ f ω = hf.mk f ω)} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hall
  have hE : ∀ ω ∈ Nᶜ, good ω ∧ π ω = hπ.mk π ω ∧ f ω = hf.mk f ω := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  set ψ : C → ℝ := fun c =>
    if h : ∃ ω ∈ Nᶜ, hπ.mk π ω = c then hf.mk f h.choose else 0 with hψ
  have hfac : ∀ ω ∈ Nᶜ, hf.mk f ω = ψ (hπ.mk π ω) := by
    intro ω hω
    have h : ∃ ω' ∈ Nᶜ, hπ.mk π ω' = hπ.mk π ω := ⟨ω, hω, rfl⟩
    have h' := h.choose_spec
    simp only [hψ, dif_pos h]
    obtain ⟨g1, p1, f1⟩ := hE ω hω
    obtain ⟨g2, p2, f2⟩ := hE _ h'.1
    rw [← f1, ← f2]
    exact hsame _ _ g1 g2 (by rw [p1, p2, h'.2])
  obtain ⟨F, hF, hFE⟩ := IGBlueprint.Lib.AeFactor.exists_factor hπ.measurable_mk
    hf.measurable_mk (measurableSet_toMeasurable _ _).compl hfac
  refine ⟨F, hF, ?_⟩
  have hNae : ∀ᵐ ω ∂P, ω ∈ Nᶜ := by
    rw [ae_iff]
    simpa using hN0
  filter_upwards [hNae] with ω hω
  obtain ⟨-, p1, f1⟩ := hE ω hω
  rw [f1, p1]
  exact hFE ω hω

end IGBlueprint.Lib.P4R1D
