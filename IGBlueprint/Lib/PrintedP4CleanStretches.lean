import IGBlueprint.Lib.PrintedP4CleanZeros

/-!
Theorem 1.9 of Imaginary Geometry IV with a conical singularity, shared stretches: the two forms of
the second line together. One premise is left: the line started away from the singularity retraces
no stretch of its past.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.PrintedIV.Domain

theorem theorem_1_9_cone_stretches_of (k α β : ℝ) (hk : flowing k) (hα : -chi k < α)
    (b : Background) (hb : b.fits (Seed.flow k α β)) (h0 : 0 ∈ points b.U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (θ₁ : ℝ) (γ₁ : Ω → Ray)
    (hh : HasLawOn P h b.law) (hγ : RaySample b (Seed.flow k α β) P 0 θ₁ h γ₁)
    (hoff : ∀ (u : ℂ) (v : ℝ), Complex.exp u ∈ points b.U →
      ∀ᵐ f ∂b.law, NoRetrace (offGraph b (Seed.flow k α β) u v f).passage) :
    (∀ (u : ℂ) (θ₂ : ℝ), Complex.exp u ∈ points b.U →
      ∀ᵐ x ∂P, CleanPair (Passage.fromRay b.U 0 (γ₁ x) (Seed.flow k α β) θ₁)
        ((offGraph b (Seed.flow k α β) u (θ₂ * chi k) (h x)).passage)) ∧
    (∀ (θ₂ : ℝ) (γ₂ : Ω → Ray), RaySample b (Seed.flow k α β) P 0 θ₂ h γ₂ →
      ∀ᵐ x ∂P, CleanPair (Passage.fromRay b.U 0 (γ₁ x) (Seed.flow k α β) θ₁)
        (Passage.fromRay b.U 0 (γ₂ x) (Seed.flow k α β) θ₂)) := by
  refine ⟨fun u θ₂ hu => ?_, fun θ₂ γ₂ hγ₂ =>
    theorem_1_9_cone_stretches_zeros k α β hk hα b hb h θ₁ γ₁ hh hγ θ₂ γ₂ hγ₂⟩
  obtain ⟨hp, -⟩ := IGBlueprint.n28_3 k α β hk hα
  have hq : (Seed.flow k α β).q < 4 := hk.2
  have ho := hoff u (θ₂ * chi k) hu
  rw [← hh.2] at ho
  filter_upwards [cone_off_noLeaving b _ u (θ₂ * chi k) hp hq hb h0 hu h θ₁ γ₁ hh hγ,
    noRetrace_ray hp hq hb P 0 θ₁ 0 h γ₁ hγ, ae_of_ae_map hh.1 ho] with x l r o
  exact ⟨l.1, l.2, r, o⟩

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.theorem_1_9_cone_stretches_of
