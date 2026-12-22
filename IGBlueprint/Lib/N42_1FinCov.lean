import IGBlueprint.Lib.N2_2PTest
import IGBlueprint.Lib.N4_5R

/-!
# Node 42.1: Green forms on a union of two disjoint open sets

* `cov_union`: `σ²` on a disjoint union of two open sets is the sum of the two `σ²`.
* `exists_approx`: every test is the limit of tests supported in an open `U`, in the Green form of
  every open subset of `U`; against these the Green forms of larger domains agree with that of `U`.
* `cov_tendsto`: the variances converge along a convergent sequence of tests.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm InteractingSLE
  InteractingSLE.LocalSets LQGMetric IGBlueprint.Lib.N2_2Integrand

variable {U V W D₁ D₂ : Set ℂ}

/-- The Green form on tests. -/
abbrev gc (V : Set ℂ) (φ ψ : HTest) : ℝ := greenCov V φ ψ

theorem cov_nonneg (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (φ : HTest) : 0 ≤ gc V φ φ :=
  LocalSets.zeroGFFTestCov_self_nonneg hV hVH φ

theorem cov_mono (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (hVH : V ⊆ IGBlueprint.H)
    (φ : HTest) : gc U φ φ ≤ gc V φ φ :=
  zeroGFFTestCov_mono hU hV hUV hVH φ

theorem gc_inner (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (φ ψ : HTest) :
    gc V φ ψ = ⟪covL hV hVH φ, covL hV hVH ψ⟫ := greenCov_eq_inner hV hVH φ ψ

theorem cov_sq (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (φ : HTest) :
    gc V φ φ = ‖covL hV hVH φ‖ ^ 2 := by
  rw [gc_inner hV hVH, real_inner_self_eq_norm_sq]

/-- Approximation in the Green form. -/
theorem exists_approx (hU : IsOpen U) (hUH : U ⊆ IGBlueprint.H) (φ : HTest) :
    ∃ ψ : ℕ → HTest, (∀ j, tsupport (ψ j : ℂ → ℝ) ⊆ U) ∧
      Tendsto (fun j => gc U (φ - ψ j) (φ - ψ j)) atTop (𝓝 0) ∧
      ∀ (V : Set ℂ), IsOpen V → V ⊆ IGBlueprint.H → U ⊆ V → ∀ j (ρ : HTest),
        gc V (ψ j) ρ = gc U (ψ j) ρ := by
  set O : Opens ℂ := ⟨U, hU⟩
  have hO : O ≤ upperHalfPlaneOpens := hUH
  obtain ⟨f, hf⟩ := exists_tendsto_gradFeat_covVec O φ
  have hc : ∀ (V : Set ℂ) (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H), U ⊆ V → ∀ j,
      covL hV hVH (lapTest O (f j)) = gradFeat V (f j).1 := fun V hV hVH hUV j =>
    covVec_lapTest hO hV hVH hUV (f j)
  refine ⟨fun j => lapTest O (f j),
    fun j => (tsupport_lapTest_subset hO (f j)).trans (f j).2.2.2, ?_, ?_⟩
  · have h1 : ∀ j, gc U (φ - lapTest O (f j)) (φ - lapTest O (f j)) =
        ‖covL hU hUH φ - gradFeat U (f j).1‖ ^ 2 := fun j => by
      rw [cov_sq hU hUH, map_sub, hc U hU hUH subset_rfl]
    simp_rw [h1]
    have h2 : Tendsto (fun j => covL hU hUH φ - gradFeat U (f j).1) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := covL hU hUH φ)).sub hf
      rwa [show covL hU hUH φ - covVec (O : Set ℂ) φ = 0 from sub_self _] at this
    simpa using (h2.norm.pow 2)
  · intro V hV hVH hUV j ρ
    simp only
    rw [gc_inner hV hVH, gc_inner hU hUH, hc V hV hVH hUV, hc U hU hUH subset_rfl]
    exact inner_gradFeat_covVec_eq hU hV hVH hUV (f j).2 ρ

/-- The variances converge along a convergent sequence of tests. -/
theorem cov_tendsto (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) {φ : HTest} {ψ : ℕ → HTest}
    (h : Tendsto (fun j => gc V (φ - ψ j) (φ - ψ j)) atTop (𝓝 0)) (ρ : HTest) :
    Tendsto (fun j => gc V (ψ j) (ψ j)) atTop (𝓝 (gc V φ φ)) ∧
      Tendsto (fun j => gc V (ψ j) ρ) atTop (𝓝 (gc V φ ρ)) := by
  have h1 : Tendsto (fun j => covL hV hVH (ψ j)) atTop (𝓝 (covL hV hVH φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 := h.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun j => ?_
    rw [cov_sq hV hVH, Real.sqrt_sq (norm_nonneg _), map_sub, norm_sub_rev]
  constructor
  · simp_rw [cov_sq hV hVH]
    exact h1.norm.pow 2
  · simp_rw [gc_inner hV hVH]
    exact h1.inner tendsto_const_nhds

theorem cov_approx_sub (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U) (hUH : U ⊆ IGBlueprint.H)
    {φ : HTest} {ψ : ℕ → HTest}
    (h : Tendsto (fun j => gc U (φ - ψ j) (φ - ψ j)) atTop (𝓝 0)) :
    Tendsto (fun j => gc W (φ - ψ j) (φ - ψ j)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => cov_nonneg hW (hWU.trans hUH) _)
    (fun _ => cov_mono hW hU hWU hUH _) h

/-- **Tests in a component of the domain.** -/
theorem cov_part (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hd : Disjoint D₁ D₂)
    (hH : D₁ ∪ D₂ ⊆ IGBlueprint.H) (φ ρ : HTest) (hφ : tsupport (φ : ℂ → ℝ) ⊆ D₁) :
    gc (D₁ ∪ D₂) φ ρ = gc D₁ φ ρ := by
  have hV := hD₁.union hD₂
  have h₁H := subset_union_left.trans hH
  have hcl : closure D₁ ∩ (D₁ ∪ D₂) ⊆ D₁ := by
    rintro z ⟨hz, h | h⟩
    · exact h
    · exact absurd h (Set.disjoint_left.1 (hd.symm.closure_right hD₂).symm hz)
  have hself : gc (D₁ ∪ D₂) φ φ = gc D₁ φ φ :=
    N4_5R.cov_clopen hV hH hD₁ subset_union_left hcl φ hφ
  obtain ⟨ψ, -, h1, h2⟩ := exists_approx hD₁ h₁H φ
  have hsym : ∀ (V : Set ℂ) (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (a b : HTest),
      gc V a b = gc V b a := fun V hV hVH a b => by
    rw [gc_inner hV hVH, gc_inner hV hVH, real_inner_comm]
  have hexp : ∀ (V : Set ℂ) (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (a b : HTest),
      gc V (a - b) (a - b) = gc V a a - 2 * gc V b a + gc V b b :=
    fun V hV hVH a b => by
      rw [cov_sq hV hVH, map_sub, norm_sub_sq_real, ← cov_sq hV hVH, ← cov_sq hV hVH,
        hsym V hV hVH b a, gc_inner hV hVH a b]
  have h3 : Tendsto (fun j => gc (D₁ ∪ D₂) (φ - ψ j) (φ - ψ j)) atTop (𝓝 0) := by
    refine h1.congr fun j => ?_
    rw [hexp _ hV hH, hexp _ hD₁ h₁H, hself, h2 _ hV hH subset_union_left,
      h2 _ hV hH subset_union_left]
  refine tendsto_nhds_unique (cov_tendsto hV hH h3 ρ).2 ?_
  refine (cov_tendsto hD₁ h₁H h1 ρ).2.congr fun j => ?_
  exact (h2 _ hV hH subset_union_left j ρ).symm

theorem dual_union (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hd : Disjoint D₁ D₂)
    (hH : D₁ ∪ D₂ ⊆ IGBlueprint.H) {μ ν : Measure ℂ} (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) :
    dualCov (D₁ ∪ D₂) (zeroSpace (D₁ ∪ D₂)) μ ν =
      dualCov D₁ (zeroSpace D₁) μ ν + dualCov D₂ (zeroSpace D₂) μ ν := by
  have h₁H := subset_union_left.trans hH
  have h₂H := subset_union_right.trans hH
  have fin : ∀ {D : Set ℂ}, IsOpen D → D ⊆ IGBlueprint.H → ∀ {m : Measure ℂ}, IsAdmissibleH m →
      dualNormSq D (zeroSpace D) m ≠ ⊤ := fun ho hs _ hm => (dualNormSq_zeroSpace_le_of_subset_H ho hs hm).ne
  unfold dualCov
  rw [K3.dualNormSq_union_of_disjoint hD₁ hD₂ hd, K3.dualNormSq_union_of_disjoint hD₁ hD₂ hd,
    K3.dualNormSq_union_of_disjoint hD₁ hD₂ hd,
    ENNReal.toReal_add (fin hD₁ h₁H (isAdmissibleH_add hμ hν)) (fin hD₂ h₂H (isAdmissibleH_add hμ hν)),
    ENNReal.toReal_add (fin hD₁ h₁H hμ) (fin hD₂ h₂H hμ),
    ENNReal.toReal_add (fin hD₁ h₁H hν) (fin hD₂ h₂H hν)]
  ring

/-- **The Green form of a disjoint union.** -/
theorem cov_union (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hd : Disjoint D₁ D₂)
    (hH : D₁ ∪ D₂ ⊆ IGBlueprint.H) (φ ρ : HTest) :
    gc (D₁ ∪ D₂) φ ρ = gc D₁ φ ρ + gc D₂ φ ρ := by
  obtain ⟨hφp, hφn⟩ := isAdmissibleH_testMeas_of_testFun (toTestFunH φ)
  obtain ⟨hρp, hρn⟩ := isAdmissibleH_testMeas_of_testFun (toTestFunH ρ)
  change IsAdmissibleH (testMeasPos φ) at hφp
  change IsAdmissibleH (testMeasNeg φ) at hφn
  change IsAdmissibleH (testMeasPos ρ) at hρp
  change IsAdmissibleH (testMeasNeg ρ) at hρn
  unfold gc greenCov QuantumZipper.zeroGFFTestCov
  rw [dual_union hD₁ hD₂ hd hH hφp hρp, dual_union hD₁ hD₂ hd hH hφp hρn,
    dual_union hD₁ hD₂ hd hH hφn hρp, dual_union hD₁ hD₂ hd hH hφn hρn]
  ring

end IGBlueprint.Lib.N42_1Fin
