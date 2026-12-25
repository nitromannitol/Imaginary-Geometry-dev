import IGBlueprint.Lib.PrintedP11BounceAssembly
import IGBlueprint.Lib.PrintedP11PlaneFacts

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV

open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

/-- Two lines of `h_{α β}` from the singularity: the same, read sheet by sheet (`m`). The angle
period is `p.r / p.σ = 2 π (1 + α / χ)`. -/
theorem singular_start_bounce (b : Background) (p : Seed) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (h₀ : 0 ∈ points b.U) (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray) (hl : HasLawOn P h b.law)
    (hr : ∀ i, RaySample b p P 0 (θ i) h (fun x => γ x i))
    (hθ : ∀ n : ℤ, θ 1 - θ 0 ≠ n * (p.r / p.σ)) :
    ∀ᵐ x ∂P, ∀ m : ℤ,
      let a := Passage.fromRay b.U 0 (γ x 0) p (θ 0) m
      let c := Passage.fromRay b.U 0 (γ x 1) p (θ 1)
      ∀ s ∈ a.I, ∀ t ∈ c.I,
        deck m (Ray.logPath (around b.U 0) (γ x 0) s) = Ray.logPath (around b.U 0) (γ x 1) t →
          a.rule c p.q s t ∧ ¬ a.sameIn c s t ∧ ∀ e, ¬ a.crossesAt c s t e := by
  filter_upwards [singular_start_bounce_of_plane b p hp hk hb h₀ P θ h γ hl hr hθ
    (singular_plane_facts p hp hk)] with x hx m
  intro a c s hs t ht hlog
  have k := hx m s hs t ht hlog
  exact ⟨k.1, k.2.1, k.2.2.1⟩

/-- The same, and the two lines have no common outgoing piece. -/
theorem singular_start_bounce_sameOut (b : Background) (p : Seed) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (h₀ : 0 ∈ points b.U) (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray) (hl : HasLawOn P h b.law)
    (hr : ∀ i, RaySample b p P 0 (θ i) h (fun x => γ x i))
    (hθ : ∀ n : ℤ, θ 1 - θ 0 ≠ n * (p.r / p.σ)) :
    ∀ᵐ x ∂P, ∀ m : ℤ,
      let a := Passage.fromRay b.U 0 (γ x 0) p (θ 0) m
      let c := Passage.fromRay b.U 0 (γ x 1) p (θ 1)
      ∀ s ∈ a.I, ∀ t ∈ c.I,
        deck m (Ray.logPath (around b.U 0) (γ x 0) s) = Ray.logPath (around b.U 0) (γ x 1) t →
          a.rule c p.q s t ∧ ¬ a.sameIn c s t ∧ (∀ e, ¬ a.crossesAt c s t e) ∧
            ¬ a.sameOut c s t :=
  singular_start_bounce_of_plane b p hp hk hb h₀ P θ h γ hl hr hθ (singular_plane_facts p hp hk)


end IGBlueprint.PrintedIV
