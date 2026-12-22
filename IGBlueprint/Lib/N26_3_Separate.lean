import IGBlueprint.Lib.N26_3_SmallPhase

/-! 26.3: fields in the period section with equal admissible characters are equal. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem ae_fields {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {r : ℝ} (hu : (points b.U).Nonempty) (hr : b.U = ⊤ → 0 < r)
    {M N : Ω → Fld b.U}
    (hM : ∀ᵐ x ∂P, sectionOK b r (M x)) (hN : ∀ᵐ x ∂P, sectionOK b r (N x))
    (hc : ∀ φ : Test b.U, (b.U = ⊤ → resonant r φ) →
      ∀ᵐ x ∂P, cis (M x φ) = cis (N x φ)) : M =ᵐ[P] N := by
  refine N30_2AmbientMean.ae_eq_of_tests fun φ => ?_
  by_cases hU : b.U = ⊤
  swap
  · refine ae_real_of_cis fun c => ?_
    filter_upwards [hc (c • φ) (fun h => absurd h hU)] with ω hω
    simpa only [map_smul, smul_eq_mul] using hω
  have hr' := hr hU
  have hmu : mass (unitTest b.U) = 1 := N25_2Pin.mass_unitTest hu
  have hmass : ∀ ψ : Test b.U, mass ψ = regular b.U (fun _ => 1) ψ := fun ψ => by
    rw [N25_2Pin.regular_const, one_mul]
  have hψ : mass (φ - mass φ • unitTest b.U) = 0 := by
    rw [hmass (φ - mass φ • unitTest b.U), map_sub, map_smul, ← hmass φ, ← hmass (unitTest b.U),
      hmu, smul_eq_mul, mul_one, sub_self]
  have hψae : (fun ω => M ω (φ - mass φ • unitTest b.U)) =ᵐ[P]
      fun ω => N ω (φ - mass φ • unitTest b.U) := by
    refine ae_real_of_cis fun c => ?_
    have hres : resonant r (c • (φ - mass φ • unitTest b.U)) := ⟨0, by
      rw [hmass (c • _), map_smul, ← hmass (φ - mass φ • unitTest b.U), hψ]
      simp⟩
    filter_upwards [hc _ (fun _ => hres)] with ω hω
    simpa only [map_smul, smul_eq_mul] using hω
  have hres1 : resonant r ((2 * Real.pi / r) • unitTest b.U) := ⟨1, by
    rw [hmass (_ • _), map_smul, ← hmass (unitTest b.U), hmu, smul_eq_mul]
    push_cast
    field_simp⟩
  filter_upwards [hc _ (fun _ => hres1), hM, hN, hψae] with ω h1 h2 h3 h4
  have h2' := h2 hU
  have h3' := h3 hU
  have hu_eq : M ω (unitTest b.U) = N ω (unitTest b.U) := by
    refine phase_inj hr' ?_ ?_
    · rw [abs_lt]
      constructor <;> linarith [h2'.1, h2'.2, h3'.1, h3'.2]
    · simpa only [map_smul, smul_eq_mul] using h1
  have e : ∀ T : Fld b.U, T (φ - mass φ • unitTest b.U) = T φ - mass φ * T (unitTest b.U) :=
    fun T => by rw [map_sub, map_smul, smul_eq_mul]
  rw [e, e, hu_eq] at h4
  linarith

end IGBlueprint.Lib.N26_3
