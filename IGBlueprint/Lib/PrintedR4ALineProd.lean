import IGBlueprint.Lib.PrintedR4ACondLaw
import InteractingSLE.Spec.Coupling.Locality11Gauss

/-!
On the product space of the drive and the field: at every stopping time of the driving filtration
before the lifetime, the hull of the singular line is a local set of the field, and the field given
the line has the singular mean and the zero boundary covariance off the hull.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical NNReal ENNReal RealInnerProductSpace ComplexConjugate

namespace IGBlueprint.PrintedIV.R4A

open InteractingSLE InteractingSLE.Coupling
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace LQGMetric QuantumZipper
open GFF Ito LocalSets
open SupercriticalConformalCovariance.GM24 (smoothDist)

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {κ α β : ℝ} {z : ℂ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {u : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ}
  {μ : Measure (Ω × DistOn upperHalfPlaneOpens)}

/-- The field on the product space given the singular line: locality of the hull and the
conditional characteristic function. -/
theorem productCoupling_line (hC : ProductCoupling κ P 𝓕 W VL VR ζ u u₀ μ) (hκ : 0 < κ)
    (hstartL : ∀ᵐ ω ∂P, ∀ i, VL i 0 ω = vL₀ i) (hstartR : ∀ᵐ ω ∂P, ∀ i, VR i 0 ω = vR₀ i)
    (hform : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      z ∈ H \ fwdHull (fun r : ℝ => W r.toNNReal ω) t ∧
      ∀ w ∈ H \ fwdHull (fun r : ℝ => W r.toNNReal ω) t,
        u ω t (fwdMap (fun r : ℝ => W r.toNNReal ω) t w)
          = stateExt κ ρL ρR (W t ω, fun i => VL i t ω, fun i => VR i t ω)
              (fwdMap (fun r : ℝ => W r.toNNReal ω) t w)
            + flowShift α β (fun r : ℝ => W r.toNNReal ω) t z w + mirrorPart α β z w) :
    ∃ hX : IsMeasurableKilledDriving (fun t p => W t p.1) (fun i t p => VL i t p.1)
        (fun i t p => VR i t p.1) (fun p : Ω × DistOn upperHalfPlaneOpens => ζ p.1),
      ∀ (τ : Ω × DistOn upperHalfPlaneOpens → WithTop ℝ≥0)
        (hτ : IsStoppingTime (drivingFiltration μ hX) τ),
        (∀ᵐ p ∂μ, (τ p : ℝ≥0∞) < ζ p.1) →
        IsLocalSet (fun p => fwdHull (fun s : ℝ => W s.toNNReal p.1) ((τ p).untopD 0 : ℝ≥0))
            Prod.snd μ ∧
          ∀ u' : Ω × DistOn upperHalfPlaneOpens → ℂ → ℝ,
            (∀ p, IsBoundedHarmonicExtension
              (forceBoundaryData κ ρL ρR
                (fun i => VL i ((τ p).untopD 0) p.1 - W ((τ p).untopD 0) p.1)
                (fun i => VR i ((τ p).untopD 0) p.1 - W ((τ p).untopD 0) p.1))
              (forceJumpSet (fun i => VL i ((τ p).untopD 0) p.1 - W ((τ p).untopD 0) p.1)
                (fun i => VR i ((τ p).untopD 0) p.1 - W ((τ p).untopD 0) p.1)) (u' p)) →
            ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ p ∂μ,
              Disjoint (tsupport φ)
                  (fwdHull (fun s : ℝ => W s.toNNReal p.1) ((τ p).untopD 0 : ℝ≥0)) →
                condExp hτ.measurableSpace μ
                    (fun p' => Complex.exp (Complex.I * (p'.2 φ : ℂ))) p =
                  Complex.exp (Complex.I * ((∫ w, singularMean κ α β
                      (fun s : ℝ => W s.toNNReal p.1) ((τ p).untopD 0 : ℝ≥0) (u' p) z w
                        * φ w : ℝ) : ℂ) -
                    (((1 / 2 : ℝ) * loewnerGreenEnergy (fun s : ℝ => W s.toNNReal p.1)
                      ((τ p).untopD 0 : ℝ≥0) φ : ℝ) : ℂ)) := by
  have := hC.prob
  have hD := hC.drive
  have hX := hD.isMeasurableKilledDriving
  have hlift : ∀ {Q : Ω → Prop}, (∀ᵐ ω ∂P, Q ω) → ∀ᵐ p ∂μ, Q p.1 := fun h => by
    rw [← hC.fst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  refine ⟨hX, fun τ hτ hτζ => ⟨?_, fun u' hu' φ => ?_⟩⟩
  · have hl := isLocalSet_hull_of_isFamilyLocal_s hD hX hC.gff hC.local' hτ hτζ
    have hl' := IsLocalSet.add_dist hl hC.harm
    have e : (fun p : Ω × DistOn upperHalfPlaneOpens =>
        p.2 - smoothDist upperHalfPlaneOpens u₀ + smoothDist upperHalfPlaneOpens u₀)
          = Prod.snd := funext fun p => sub_add_cancel _ _
    rw [e] at hl'
    exact hl'
  · obtain ⟨ι, hι, U, s, hs, hsafe, hexh, hsamp⟩ := hC.sampled
    exact condExp_singularLine (u := fun p => u p.1) (vL₀ := vL₀) (vR₀ := vR₀) hD hC.facts hκ
      Prod.snd (fun ψ => ((measurable_pi_apply ψ).comp (comap_measurable _)).comp measurable_snd) U s hs hsafe
      hsamp hexh (hlift hstartL) (hlift hstartR) (hlift hform) hX hτ hτζ u' hu' φ

end IGBlueprint.PrintedIV.R4A
