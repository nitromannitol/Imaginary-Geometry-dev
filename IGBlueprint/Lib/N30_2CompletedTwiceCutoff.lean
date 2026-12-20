import IGBlueprint.Lib.N30_2CompletedCutoffBound

/-! The twice-applied cutoff estimate on the completed space yields
the O(mesh²) energy operator norm on the simultaneous zero-average
constraints, as required by 30.2. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2CompletedTwiceCutoff

open N30_2CompletedCutoffBound N30_2CompletedMultiplier N30_2CompletedGridEnergy
open N30_2LocalGradient N30_2CellAverage N30_2MeshGrid N30_2PlanarSquare

/-- Exact completed two-cutoff norm bound on the common kernel of
all actual scalar grid tests, in the closed harmonic complement. -/
theorem completed_twice_cutoff_norm {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l a' c' δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1)
    {ψ θ : ℂ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) {B : Set ℂ}
    (hψB : tsupport ψ ⊆ B) (hθB : tsupport θ ⊆ B)
    {P Q L M : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hvalψ : ∀ z, |ψ z| ≤ P) (hvalθ : ∀ z, |θ z| ≤ Q)
    (hgradψ : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L) (hgradθ : ∀ z, ‖fderiv ℝ θ z‖ ≤ M)
    {N : ℕ} (S T : Finset (Fin N × Fin N))
    (hsub : ∀ i ∈ S ∪ T, cell a' c' δ i ⊆ meshSquare a c l)
    (hsuppψ : ∀ z ∉ ⋃ i ∈ S, cell a' c' δ i, fderiv ℝ ψ z = 0)
    (hsuppθ : ∀ z ∉ ⋃ i ∈ T, cell a' c' δ i, fderiv ℝ θ z = 0)
    (hone : ∀ z ∈ ⋃ i ∈ S, cell a' c' δ i, θ =ᶠ[𝓝 z] fun _ => 1)
    {v : gradClosure U (zeroSpace U)} (hv : v ∈ (supportedEnergy U B)ᗮ)
    (hzero : ∀ i ∈ S ∪ T, cellIntegral U (a'+(i.1 : ℕ)*δ) (c'+(i.2 : ℕ)*δ) δ v = 0) :
    ‖mulGrad U ψ hψ v‖ ≤ 2*L*M*δ^2*‖v‖ := by
  have hsuppθK (z : ℂ) (hz : z ∉ meshSquare a c l) : fderiv ℝ θ z = 0 := by
    apply hsuppθ z
    intro h
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.1 h
    exact hz (hsub i (Finset.mem_union_right _ hi) hz')
  have hlocal (i : Fin N × Fin N) (hi : i ∈ S) : localGrad U (cell a' c' δ i) v =
      localGrad U (cell a' c' δ i) (mulGrad U θ hθ v) :=
    (localGrad_mulGrad_eq hU hl φ hφK hφone hθ hQ hM hvalθ hgradθ hsuppθK
      (measurableSet_meshSquare _ _ _) (fun z hz => hone z (mem_iUnion₂.2 ⟨i,hi,hz⟩)) v).symm
  have h1 := cutoff_norm_sq_le_grid hU hl hδ φ hφK hφone hψ hψB hP hL hvalψ hgradψ S
    (fun i hi => hsub i (Finset.mem_union_left _ hi)) hsuppψ hv
    (fun i hi => hzero i (Finset.mem_union_left _ hi)) hlocal
  have h2 := cutoff_norm_sq_le_grid hU hl hδ φ hφK hφone hθ hθB hQ hM hvalθ hgradθ T
    (fun i hi => hsub i (Finset.mem_union_right _ hi)) hsuppθ hv
    (fun i hi => hzero i (Finset.mem_union_right _ hi)) (u := v) (fun _ _ => rfl)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

end IGBlueprint.Lib.N30_2CompletedTwiceCutoff
