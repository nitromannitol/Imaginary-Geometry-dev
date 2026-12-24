import IGBlueprint.Lib.PrintedP4OSSplit
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Meetings

/-! # Half discs at the boundary of a domain bounded by finitely many arcs

The domain is read in the coordinate `(w - z₀)⁻¹`, in which it is the component of the complement of a compact,
connected and locally connected set `F` of the plane in the sphere which holds the point at infinity, that is the image
of `z₀`, and its frontier lies on finitely many simple arcs of the plane which do not enter it.  The point `0`, the image of the point at infinity, may lie on `F` or in
the domain; in the second case the domain in the variable `w` is a punctured disc.

Statement only; proof to follow. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV.OneSidedCore

/-- Off finitely many points `ξ` of the unit circle, a conformal map `g` from the disc or the punctured disc onto `W`
has a limit at `ξ`, and there is a half disc `Φ` into `W`, sending the real segment along one of the arcs, monotonically
in the time of the arc, which covers a neighbourhood of `ξ`, in which the point at `g ζ` tends to the centre, and whose
small half discs lie in the image of any given neighbourhood of `ξ`. -/
theorem arc_half_discs {z₀ : ℂ} {W F : Set ℂ} (hFk : IsCompact F) (hFc : IsConnected F) (hFn : F.Nontrivial)
    (hFl : LocallyConnectedSpace F) {n : ℕ} (α : Fin n → ℝ → ℂ)
    (hαc : ∀ i, ContinuousOn (α i) (Icc 0 1)) (hαi : ∀ i, InjOn (α i) (Icc 0 1))
    (hα0 : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, α i s ≠ 0)
    (hout : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, pt (α i s) ∉ connectedComponentIn (pt '' F)ᶜ pole)
    (hcov : frontier (connectedComponentIn (pt '' F)ᶜ pole) ⊆ pt '' ⋃ i, α i '' Icc (0 : ℝ) 1)
    (hap : ∀ i j, i ≠ j → Apart (α i) (α j) ∨ Apart (α j) (α i))
    (hW : ∀ w, w ∈ W ↔ w = z₀ ∨ pt ((w - z₀)⁻¹) ∈ connectedComponentIn (pt '' F)ᶜ pole)
    {D : Set ℂ} (hD : D = ball 0 1 ∨ D = ball 0 1 \ {0}) (g : ℂ → ℂ) (hg : IsConformalBijection g D W) :
    ∃ Q : Set ℂ, Q.Finite ∧ ∀ ξ ∈ sphere (0 : ℂ) 1, ξ ∉ Q →
      ∃ i, ∃ r₀ > 0, ∃ Φ : ℂ → ℂ, ∃ h : ℝ → ℝ, ∃ L : ℂ → ℂ → ℝ, ∃ a : ℂ → ℝ,
        ContinuousOn Φ (base r₀) ∧ InjOn Φ (base r₀) ∧ DifferentiableOn ℂ Φ (halfDisk r₀) ∧
        MapsTo Φ (halfDisk r₀) W ∧ PairLift (base r₀) Φ L ∧
        (∀ z ∈ halfDisk r₀, Tendsto (L z) (𝓝[≠] z) (𝓝 (a z))) ∧
        ContinuousOn h (Ioo (-r₀) r₀) ∧ (StrictMonoOn h (Ioo (-r₀) r₀) ∨ StrictAntiOn h (Ioo (-r₀) r₀)) ∧
        (∀ x ∈ Ioo (-r₀) r₀, h x ∈ Ioo (0 : ℝ) 1 ∧ Φ x = z₀ + (α i (h x))⁻¹) ∧
        Tendsto g (𝓝[D] ξ) (𝓝 (Φ 0)) ∧
        (∀ δ > 0, ∃ t > 0, Φ '' halfDisk t ⊆ g '' (D ∩ ball ξ δ)) ∧
        ∀ r ∈ Ioc 0 r₀, (∃ δ > 0, g '' (D ∩ ball ξ δ) ⊆ Φ '' halfDisk r) ∧
          Tendsto (fun ζ => Function.invFunOn Φ (halfDisk r) (g ζ)) (𝓝[D] ξ) (𝓝 0) := by
  sorry

end IGBlueprint.PrintedIV.OneSidedCore
