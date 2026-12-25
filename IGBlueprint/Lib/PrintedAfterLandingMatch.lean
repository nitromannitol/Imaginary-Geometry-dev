import IGBlueprint.Lib.PrintedRayArcClose

/-!
# The line after its landing: comparison with the ray of a simple arc
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.AfterLanding
open IGBlueprint MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real ComplexConjugate

/-- **The values of the line and of the ray of its arc agree on the arc, up to one multiple of the period.**
`G` is the logarithm of `w - z` which the line carries. -/
theorem ray_arc_match {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ h γ)
    (T : Ω → ℝ) (hT : Ray.individual (around hWin z) P γ T) :
    ∀ᵐ ω ∂P,
      let V := around hWin z
      let A := Passage.fromRay hWin z (γ ω) (.flow k α β) θ 0
      let S := points hWin \ closure (Ray.front hWin z (γ ω) (T ω)).finiteTrace
      ∀ s r : ℝ, s < r → r ≤ T ω → InjOn A.pos (Icc s r) →
        ∀ (E : PlaneRay) (T' : ℝ), E.canonicalTo T' → E.hasBanks (Seed.flow k 0 0) T' →
          E.prefixTo T' = (A.piece s r).map (translate (-A.pos s)) →
          ∃ n : ℤ, ∀ (f G : ℂ → ℂ) (R : ℝ), 0 < R →
            ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
            DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) S →
            ContinuousOn G (closure (halfDisk R)) →
            (∀ w ∈ closure (halfDisk R), Complex.exp (G w) = f w - z) →
            (∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo s r, G y = Ray.logPath V (γ ω) t) →
            ∀ q : ℚ, s < q → (q : ℝ) < r → (Ray.atClock V (γ ω) q).freshTip q →
              ∀ ρ ∈ Ioo 0 R, (∀ y ∈ Ioo (-ρ) ρ, ∃ t ∈ Ioo s (q : ℝ), G y = Ray.logPath V (γ ω) t) →
                let D : ℂ → ℝ := fun w => (Ray.atClock V (γ ω) q).mean (.flow k α β) q (f w - z) -
                  (E.mean (Seed.flow k 0 0) T' (f w - A.pos s) + α * (G w).im + β * (G w).re + n * period k)
                Harmonic (halfDisk ρ) D ∧ ∀ x ∈ Ioo (-ρ) ρ, Tendsto D (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) :=
  ray_arc_match_proved P k α β θ z hk hα b hb h γ hγ T hT

end IGBlueprint.PrintedIV.AfterLanding
