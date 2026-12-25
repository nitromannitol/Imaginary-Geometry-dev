import MoT.S03F4B

/-!
# F4, part D: `(h, f)_∇` for test functions `f`

`D` is the plane or a disk, `C` the covariance form of its field on the tests `SD`. For a test function
`f` on `D`, `(h, f)_∇ = (h, -Δf/2π)`. On the upper half `V` of `D` the field with free boundary has the
covariance `C (even φ) (even ψ)`; there `f` is even, and `-Δf/2π`, restricted to `V`, is cut off near
the flat side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

/-- What is used of the covariance form of the field on `D`. -/
structure Base (D : Window) (SD : Submodule ℝ (Test D)) (C : LinearMap.BilinForm ℝ (Test D)) :
    Prop where
  symm : ∀ φ ψ, C φ ψ = C ψ φ
  neu : neutral D ≤ SD
  lap : ∀ (f : zsSub (D : Set ℂ)), ∀ φ ∈ SD, C (cmTestOn f) φ = ∫ z, f.1 z * φ z
  small : ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] (ρ : ι → Test D) (M R : ℝ),
    (∀ i z, |ρ i z| ≤ M) → (∀ i z, R < ‖z‖ → ρ i z = 0) → (∀ i, ρ i ∈ SD) →
    (∀ᵐ z, Tendsto (fun i => ρ i z) l (𝓝 0)) →
    Tendsto (fun i => C (ρ i) (ρ i)) l (𝓝 0) ∧ ∀ φ ∈ SD, Tendsto (fun i => C (ρ i) φ) l (𝓝 0)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D V : Window}
  {SD : Submodule ℝ (Test D)} {C : LinearMap.BilinForm ℝ (Test D)}

theorem cm_neutral (f : zsSub (D : Set ℂ)) : (cmTestOn f : Test D) ∈ neutral D := by
  rw [mem_neutral]
  exact integral_cmTest (zsTest f.2)

theorem int_cm (f : zsSub (D : Set ℂ)) :
    ∫ z, f.1 z * cmTestOn f z = gradE D (gradient f.1) := by
  rw [gradE_gradient]
  have h1 := logCov_cmTest_right (zsTest f.2) (cmTest (zsTest f.2))
  rw [logCov_cmTest_cmTest] at h1
  have h2 : gradEnergy (zsTest f.2) = energy (points D) f.1 := gradEnergy_eq_dirichletEnergyOn _ f.2
  rw [← h2, h1]
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

theorem Base.cm_self (B : Base D SD C) (f : zsSub (D : Set ℂ)) :
    C (cmTestOn f) (cmTestOn f) = gradE D (gradient f.1) := by
  rw [B.lap f _ (B.neu (cm_neutral f)), int_cm]

/-- Polarization: second moments give covariances. -/
theorem cov_of_sq {U : Window} {S : Submodule ℝ (Test U)} {h : Ω → Fld U} (H : CG S P h)
    {Q : LinearMap.BilinForm ℝ (Test D)} (hs : ∀ φ ψ, Q φ ψ = Q ψ φ) {e : Test U → Test D}
    (he : ∀ φ ψ, e (φ + ψ) = e φ + e ψ) (hq : ∀ φ ∈ S, ∫ ω, h ω φ ^ 2 ∂P = Q (e φ) (e φ))
    {φ ψ : Test U} (hφ : φ ∈ S) (hψ : ψ ∈ S) : ∫ ω, h ω φ * h ω ψ ∂P = Q (e φ) (e ψ) := by
  have h1 := hq _ (S.add_mem hφ hψ)
  have m1 := H.memLp hφ
  have m2 := H.memLp hψ
  have e1 : (fun ω => h ω (φ + ψ) ^ 2) = fun ω => h ω φ ^ 2 + h ω ψ ^ 2 + 2 * (h ω φ * h ω ψ) := by
    funext ω; rw [map_add]; ring
  rw [e1, integral_add (f := fun ω => h ω φ ^ 2 + h ω ψ ^ 2) (m1.integrable_sq.add m2.integrable_sq)
    ((int_mul m1 m2).const_mul 2), integral_add m1.integrable_sq m2.integrable_sq,
    integral_const_mul, hq φ hφ, hq ψ hψ, he] at h1
  simp only [map_add, LinearMap.add_apply] at h1
  rw [hs (e ψ) (e φ)] at h1
  linarith

/-- **The whole domain.** -/
theorem dir_whole (B : Base D SD C) {h : Ω → Fld D} (H : CG SD P h)
    (hq : ∀ φ ∈ SD, ∫ ω, h ω φ ^ 2 ∂P = C φ φ) {f : ℂ → ℝ} (hf : f ∈ QuantumZipper.zeroSpace (D : Set ℂ)) :
    ∃ X, IsDir SD P h f X ∧ ∫ ω, X ω ^ 2 ∂P = gradE D (gradient f) := by
  set F : zsSub (D : Set ℂ) := ⟨f, hf⟩
  have hF : (cmTestOn F : Test D) ∈ SD := B.neu (cm_neutral F)
  refine ⟨fun ω => h ω (cmTestOn F), ⟨H.aem _, ⟨fun _ => cmTestOn F, fun _ => hF, by simp⟩,
    fun φ hφ => ?_⟩, ?_⟩
  · rw [cov_of_sq H B.symm (e := id) (fun _ _ => rfl) hq hF hφ]
    exact B.lap F φ hφ
  · rw [hq _ hF, B.cm_self F]

/-! ## The upper half -/

/-- Even test functions. -/
def evenSpace (D : Window) : Set (ℂ → ℝ) :=
  {f | f ∈ QuantumZipper.zeroSpace (D : Set ℂ) ∧ ∀ z, f (star z) = f z}

theorem cm_even {f : ℂ → ℝ} (hf : f ∈ evenSpace D) (z : ℂ) :
    cmTestOn (⟨f, hf.1⟩ : zsSub (D : Set ℂ)) (star z) = cmTestOn (⟨f, hf.1⟩ : zsSub (D : Set ℂ)) z := by
  have h1 := QuantumZipper.CMTV.cmDens_conj (φ := f) (hf.1.1.of_le (by simp)) hf.2 z
  unfold QuantumZipper.CMTV.cmDens at h1
  have h2 : (2 * π)⁻¹ * -(Laplacian.laplacian f (star z)) = (2 * π)⁻¹ * -(Laplacian.laplacian f z) := h1
  show -(2 * π)⁻¹ * Laplacian.laplacian f (star z) = -(2 * π)⁻¹ * Laplacian.laplacian f z
  linarith

/-- `T_n(z) = 0` for `Im z ≤ 1/(n+1)`, `= 1` for `Im z ≥ 2/(n+1)`. -/
def cutIm (n : ℕ) (z : ℂ) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)

theorem contDiff_cutIm (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutIm n) := by
  unfold cutIm
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const)

theorem cutIm_zero {n : ℕ} {z : ℂ} (h : ((n : ℝ) + 1) * z.im ≤ 1) : cutIm n z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutIm_mem (n : ℕ) (z : ℂ) : 0 ≤ cutIm n z ∧ cutIm n z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutIm_lim {z : ℂ} (h : 0 < z.im) : Tendsto (fun n => cutIm n z) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / z.im)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (Real.smoothTransition.one_of_one_le ?_).symm
  have h1 : 2 / z.im < (n : ℝ) + 1 := hN.trans_le ((Nat.cast_le.2 hn).trans (by linarith))
  rw [div_lt_iff₀ h] at h1
  linarith

/-- `χ T_n` as a test on the upper half `V` of `D`. -/
def cutTest (hV : points V = points D ∩ {z | 0 < z.im}) (χ : Test D) (n : ℕ) : Test V where
  toFun z := χ z * cutIm n z
  contDiff' := χ.contDiff.mul (contDiff_cutIm n)
  hasCompactSupport' := χ.hasCompactSupport.mul_right
  tsupport_subset' := by
    have h1 : tsupport (fun z => χ z * cutIm n z) ⊆ tsupport χ := tsupport_mul_subset_left
    have h2 : tsupport (fun z => χ z * cutIm n z) ⊆ {z : ℂ | 1 ≤ ((n : ℝ) + 1) * z.im} := by
      refine closure_minimal (fun z hz => ?_)
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))
      by_contra hc
      exact hz (by simp only [cutIm_zero (not_le.1 hc).le, mul_zero])
    intro z hz
    show z ∈ points V
    rw [hV]
    refine ⟨χ.tsupport_subset (h1 hz), ?_⟩
    have h3 : 1 ≤ ((n : ℝ) + 1) * z.im := h2 hz
    by_contra hc
    have : ((n : ℝ) + 1) * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hc)
    linarith

theorem exists_unit {U : Window} (hne : (points U).Nonempty) : ∃ b : Test U, ∫ z, b z = 1 := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 U.isOpen w hw
  let f : ContDiffBump w := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, ?_⟩, f.integral_normed⟩
  rw [f.tsupport_normed_eq]
  exact (Metric.closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hb

end MoT.S03F4
