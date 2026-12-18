import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt

/-! Actual nested smooth exterior cutoffs around a compact trace.
They equal one outside a chosen neighborhood and vanish on an open
neighborhood of a smaller compact set containing the trace. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open LQGMetric

namespace IGBlueprint.Lib.N30_2ExteriorCutoff

/-- A smooth exterior cutoff with its actual compact excluded set. -/
structure ExteriorCutoff (K O : Set ℂ) where
  F : Set ℂ
  compact : IsCompact F
  inside : K ⊆ interior F
  subset : F ⊆ O
  ψ : ℂ → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ
  bounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1
  supported : tsupport ψ ⊆ Fᶜ
  gradCompact : HasCompactSupport (fderiv ℝ ψ)
  outside : EqOn ψ 1 Oᶜ

/-- Every compact trace in an open neighborhood admits such an exterior
cutoff, with no original-domain boundary regularity condition. -/
theorem exists_exterior_cutoff {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    Nonempty (ExteriorCutoff K O) := by
  obtain ⟨δ,hδ,hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  let F := cthickening (δ/4) K
  let V := cthickening (δ/2) K
  let W : TopologicalSpace.Opens ℂ := ⟨O,hO⟩
  have hVO : V ⊆ O := (cthickening_mono (by linarith : δ/2 ≤ δ) K).trans hδO
  obtain ⟨χ,hχ,hχone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := W) (hK.cthickening (r := δ/2)) hVO
  let ψ (z : ℂ) := 1-χ z
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := contDiff_const.sub χ.contDiff
  have hF : IsCompact F := hK.cthickening
  have hFK : K ⊆ interior F :=
    (self_subset_thickening (by positivity : 0 < δ/4) K).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  have hFO : F ⊆ O := (cthickening_mono (by linarith : δ/4 ≤ δ) K).trans hδO
  have hψsupp : tsupport ψ ⊆ Fᶜ := by
    intro z hz hzF
    have hzV : z ∈ thickening (δ/2) K := cthickening_subset_thickening' (by positivity) (by linarith : δ/4 < δ/2) K hzF
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ thickening (δ/2) K := isOpen_thickening.mem_nhds hzV
    have hzero : ψ =ᶠ[𝓝 z] 0 := (hnear.mono fun w hw => by
      change 1-χ w = 0
      rw [hχone (thickening_subset_cthickening _ _ hw)]
      simp)
    exact (notMem_tsupport_iff_eventuallyEq.2 hzero) hz
  have hgrad : HasCompactSupport (fderiv ℝ ψ) := by
    have he : fderiv ℝ ψ = fun z => -(fderiv ℝ (χ : ℂ → ℝ) z) := by
      funext z
      change fderiv ℝ (fun w => 1-χ w) z = _
      rw [fderiv_const_sub (1 : ℝ)]
    rw [he]
    exact (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => -L) (by simp)
  refine ⟨⟨F,hF,hFK,hFO,ψ,hψ,fun z => ?_,hψsupp,hgrad,fun z hz => ?_⟩⟩
  · exact ⟨sub_nonneg.2 (hχ z).2,sub_le_self _ (hχ z).1⟩
  · change 1-χ z = 1
    rw [show χ z = 0 from image_eq_zero_of_notMem_tsupport (fun hs => hz (χ.tsupport_subset hs)),sub_zero]

end IGBlueprint.Lib.N30_2ExteriorCutoff
