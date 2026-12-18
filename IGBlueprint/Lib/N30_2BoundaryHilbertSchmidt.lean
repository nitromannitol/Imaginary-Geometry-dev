import IGBlueprint.Lib.N30_2GridHilbertSchmidt
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The Hilbert--Schmidt boundary cutoff theorem for any nonempty
Greenian domain, including arbitrary holes. The anchor, clearance
cutoff, containing square and gradient bounds are chosen from the
actual domain and multiplier. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt

open N30_2GridHilbertSchmidt N30_2GridSelection N30_2CompletedMultiplier N30_2PlanarSquare

/-- A nonempty open domain has an actual unit-mass smooth test. -/
theorem exists_unit_anchor {U : TopologicalSpace.Opens ℂ} (hU : (U : Set ℂ).Nonempty) :
    ∃ φ : TestOn U, ∫ z, φ z = 1 := by
  obtain ⟨z,hz⟩ := hU
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.1 U.isOpen z hz
  let f : ContDiffBump z := ⟨r/4,r/2,by positivity,by linarith⟩
  let φ : TestOn U := ⟨f.normed volume,f.contDiff_normed,f.hasCompactSupport_normed,by
    rw [f.tsupport_normed_eq]
    exact (closedBall_subset_ball (by dsimp [f]; linarith)).trans hrU⟩
  exact ⟨φ,f.integral_normed⟩

/-- A continuous, compactly supported gradient has a nonnegative
uniform norm bound. -/
theorem exists_gradient_bound {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hK : HasCompactSupport (fderiv ℝ ψ)) : ∃ L : ℝ, 0 ≤ L ∧ ∀ z, ‖fderiv ℝ ψ z‖ ≤ L := by
  obtain ⟨L,hL⟩ := hK.isCompact.bddAbove_image ((hψ.continuous_fderiv one_ne_zero).norm.continuousOn)
  refine ⟨max L 0,le_max_right _ _,fun z => ?_⟩
  by_cases hz : z ∈ tsupport (fderiv ℝ ψ)
  · exact (hL (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
    exact le_max_right _ _

/-- The actual multiplier is Hilbert--Schmidt on the harmonic
orthogonal complement for a Greenian domain. The multiplier is
smooth, bounded, supported in the indicated open neighborhood and has
compactly supported gradient, but need not itself have compact support. -/
theorem cutoff_hilbertSchmidt {U B : TopologicalSpace.Opens ℂ}
    (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψB : tsupport ψ ⊆ B)
    (hψgradK : HasCompactSupport (fderiv ℝ ψ)) {P : ℝ} (hP : 0 ≤ P) (hvalψ : ∀ z, |ψ z| ≤ P) :
    let H := (supportedEnergy U (B : Set ℂ))ᗮ
    let A := (mulGrad U ψ hψ).comp H.subtypeL
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v → ∑ i, ‖A (v i)‖^2 ≤ C := by
  let K := tsupport (fderiv ℝ ψ)
  have hK : IsCompact K := hψgradK
  have hKB : K ⊆ B := (tsupport_fderiv_subset ℝ).trans hψB
  obtain ⟨ε,hε,hεB⟩ := hK.exists_cthickening_subset_open B.isOpen hKB
  obtain ⟨θ,hθ01,hθeq⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := B) (hK.cthickening (r := ε)) hεB
  let J := tsupport (fderiv ℝ (θ : ℂ → ℝ))
  have hJcompact : HasCompactSupport (fderiv ℝ (θ : ℂ → ℝ)) := θ.hasCompactSupport.fderiv (𝕜 := ℝ)
  have hJ : IsCompact J := hJcompact
  obtain ⟨φ,hφone⟩ := exists_unit_anchor hUne
  obtain ⟨a,c,l,hl,hbig⟩ := exists_containing_square ((hK.union hJ).union φ.hasCompactSupport.isCompact)
  have hKsquare : K ⊆ meshSquare a c l := fun z hz => hbig (Or.inl (Or.inl hz))
  have hJsquare : J ⊆ meshSquare a c l := fun z hz => hbig (Or.inl (Or.inr hz))
  have hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l := fun z hz => hbig (Or.inr hz)
  obtain ⟨L,hL,hgradψ⟩ := exists_gradient_bound (hψ.of_le (by simp)) hψgradK
  obtain ⟨M,hM,hgradθ⟩ := exists_gradient_bound (θ.contDiff.of_le (by simp)) hJcompact
  refine cutoff_hilbertSchmidt_of_square hU hl φ hφK hφone hψ θ.contDiff hψB θ.tsupport_subset
    hP zero_le_one hL hM hvalψ (fun z => by rw [abs_of_nonneg (hθ01 z).1]; exact (hθ01 z).2)
    hgradψ hgradθ hK isOpen_thickening (self_subset_thickening hε K) hKsquare hJsquare
    (fun z hz => image_eq_zero_of_notMem_tsupport hz)
    (fun z hz => image_eq_zero_of_notMem_tsupport hz) ?_
  exact hθeq.mono (thickening_subset_cthickening _ _)

end IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt
