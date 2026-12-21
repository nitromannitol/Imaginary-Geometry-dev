import IGBlueprint.Lib.N4_1PairFieldCutLinear
import IGBlueprint.Lib.N4_1NoiseHalfL2
import IGBlueprint.Lib.N2_2PTest

/-! Approximation of an arbitrary ambient test by tests in two disjoint
open old components. The Green norm converges in every open surviving
subdomain, including those chosen after the next active exploration. -/

set_option autoImplicit false
noncomputable section

open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N42_1ComponentCutoff

open N4_1 N2_2Integrand InteractingSLE.LocalSets InteractingSLE.LocalExt

/-- Simultaneous component cutoffs in the full old Green energy and in
all smaller open sets. The original compact support supplies one bound. -/
theorem exists_component_tests (C D : Window) (hCH : C ≤ hWin) (hDH : D ≤ hWin)
    (hdis : Disjoint (points C) (points D)) (φ : HTest) :
    ∃ a b : ℕ → HTest, (∀ n, tsupport (a n : ℂ → ℝ) ⊆ points C) ∧
      (∀ n, tsupport (b n : ℂ → ℝ) ⊆ points D) ∧
      ∀ V : Set ℂ, IsOpen V → V ⊆ points C ∪ points D →
        Tendsto (fun n => greenCov V (a n+b n-φ) (a n+b n-φ)) atTop (𝓝 0) ∧
        Tendsto (fun n => greenCov V (a n+b n) (a n+b n)) atTop (𝓝 (greenCov V φ φ)) := by
  obtain ⟨χ,hχ,hχone⟩ := exists_active_cutoffs C
  obtain ⟨ψ,hψ,hψone⟩ := exists_active_cutoffs D
  let a (n : ℕ) := activeCut (χ n) φ
  let b (n : ℕ) := activeCut (ψ n) φ
  refine ⟨a,b,fun n => activeCut_support (χ n) φ,fun n => activeCut_support (ψ n) φ,?_⟩
  intro V hV hVsub
  have hVH : V ⊆ H := hVsub.trans (union_subset hCH hDH)
  obtain ⟨L,hL⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let d (n : ℕ) := a n+b n-φ
  have hs (n : ℕ) : tsupport (d n : ℂ → ℝ) ⊆ tsupport (φ : ℂ → ℝ) := by
    apply (tsupport_sub _ _).trans
    apply union_subset ((tsupport_add _ _).trans (union_subset ?_ ?_)) subset_rfl
    · exact tsupport_mul_subset_right
    · exact tsupport_mul_subset_right
  have hba (n : ℕ) (z : ℂ) : |d n z| ≤ |φ z| := by
    have hχ0 : 0 ≤ χ n z := (hχ n z).1
    have hχ1 : χ n z ≤ 1 := (hχ n z).2
    have hψ0 : 0 ≤ ψ n z := (hψ n z).1
    have hψ1 : ψ n z ≤ 1 := (hψ n z).2
    have hsum : χ n z + ψ n z ≤ 1 := by
      by_cases hz : z ∈ points C
      · have hz' : z ∉ points D := fun hd => Set.disjoint_left.1 hdis hz hd
        have he : ψ n z=0 := image_eq_zero_of_notMem_tsupport fun hs => hz' ((ψ n).tsupport_subset hs)
        simpa [he] using hχ1
      · have he : χ n z=0 := image_eq_zero_of_notMem_tsupport fun hs => hz ((χ n).tsupport_subset hs)
        simpa [he] using hψ1
    change |χ n z * φ z + ψ n z * φ z - φ z| ≤ |φ z|
    rw [show χ n z * φ z + ψ n z * φ z - φ z = (χ n z+ψ n z-1)*φ z by ring,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hlim (z : ℂ) (hz : z ∈ V) : Tendsto (fun n => d n z) atTop (𝓝 0) := by
    rcases hVsub hz with hz | hz
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχone z hz] with n hn
      have he : ψ n z = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
        Set.disjoint_left.1 hdis hz ((ψ n).tsupport_subset hs)
      change 0 = χ n z*φ z+ψ n z*φ z-φ z
      simp [hn,he]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hψone z hz] with n hn
      have he : χ n z = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
        Set.disjoint_left.1 hdis ((χ n).tsupport_subset hs) hz
      change 0 = χ n z*φ z+ψ n z*φ z-φ z
      simp [hn,he]
  have hcov := greenCov_halfplane_cutoff_limit hV hVH φ.hasCompactSupport.isCompact hs
    (fun n z _ => (hba n z).trans (by simpa [Real.norm_eq_abs] using hL z)) (fun z hz => hlim z hz.2)
  have hcov' : Tendsto (fun n => ‖covL hV hVH (a n+b n)-covL hV hVH φ‖^2) atTop (𝓝 0) := by
    simpa only [d,greenCov_eq_inner hV hVH,real_inner_self_eq_norm_sq,map_sub] using hcov
  have hnorm := hcov'.sqrt
  rw [Real.sqrt_zero] at hnorm
  simp_rw [Real.sqrt_sq (norm_nonneg _)] at hnorm
  have hconv := (tendsto_iff_norm_sub_tendsto_zero.2 hnorm :
    Tendsto (fun n => covL hV hVH (a n+b n)) atTop (𝓝 (covL hV hVH φ)))
  refine ⟨hcov,?_⟩
  change Tendsto (fun n => greenCov V (↑(a n+b n : HTest)) (↑(a n+b n : HTest))) atTop (𝓝 (greenCov V φ φ))
  simpa only [greenCov_eq_inner hV hVH] using hconv.inner (𝕜 := ℝ) hconv

end IGBlueprint.Lib.N42_1ComponentCutoff

#print axioms IGBlueprint.Lib.N42_1ComponentCutoff.exists_component_tests
