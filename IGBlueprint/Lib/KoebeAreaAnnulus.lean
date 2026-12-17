import IGBlueprint.Lib.KoebeArea
import QuantumZipper.Proofs.Complex.KoebeBasic

/-! Upper area bounds for exterior annuli after the real-linear correction on the outer
circle. The correction has determinant (1-O(R^{-4})). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.KoebeAreaAnnulus

open KoebeArea

/-- Annulus with both boundary circles removed. -/
def annulus (a R : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < R}

theorem isOpen_annulus (a R : ℝ) : IsOpen (annulus a R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private def closedAnnulus (a R : ℝ) : Set ℂ := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ R}

private theorem isClosed_closedAnnulus (a R : ℝ) : IsClosed (closedAnnulus a R) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

private theorem isCompact_closedAnnulus (a R : ℝ) : IsCompact (closedAnnulus a R) :=
  (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_closedAnnulus a R)
    fun _ hz => mem_closedBall_zero_iff.mpr hz.2

private theorem frontier_closedAnnulus_subset (a R : ℝ) :
    frontier (closedAnnulus a R) ⊆ {z | ‖z‖ = a ∨ ‖z‖ = R} := by
  intro z hz
  have hz' := (isClosed_closedAnnulus a R).closure_eq ▸ frontier_subset_closure hz
  rcases hz'.1.lt_or_eq with ha | ha
  · rcases hz'.2.lt_or_eq with hR | hR
    · exfalso
      have hsub : annulus a R ⊆ closedAnnulus a R := fun _ hw => ⟨hw.1.le, hw.2.le⟩
      exact hz.2 (interior_maximal hsub (isOpen_annulus a R) ⟨ha, hR⟩)
    · exact Or.inr hR
  · exact Or.inl ha.symm

/-- The outer boundary near infinity has a uniform cubic remainder after the first
inverse-power term of the odd exterior map. -/
theorem exists_cubic_remainder {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (h0 : h 0 = 1) :
    ∃ C ≥ 0, ∀ R ≥ 2, ∀ z : ℂ, ‖z‖ = R →
      ‖z * h (z⁻¹ ^ 2) - z - deriv h 0 / z‖ ≤ C / R ^ 3 := by
  obtain ⟨C, hC, hrem⟩ := exists_quadratic_remainder hd (r := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun R hR z hz => ?_⟩
  have hRp : 0 < R := by linarith
  have hz0 : z ≠ 0 := by intro e; rw [e, norm_zero] at hz; linarith
  have hinv : R⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hR
  have hsmall : z⁻¹ ^ 2 ∈ closedBall (0 : ℂ) (1 / 2) := by
    rw [mem_closedBall_zero_iff, norm_pow, norm_inv, hz]
    nlinarith [inv_pos.mpr hRp]
  have hbound := hrem (z⁻¹ ^ 2) hsmall
  rw [h0] at hbound
  have heq : z * h (z⁻¹ ^ 2) - z - deriv h 0 / z =
      z * (h (z⁻¹ ^ 2) - 1 - z⁻¹ ^ 2 * deriv h 0) := by
    field_simp [hz0]
  rw [heq, norm_mul, hz]
  calc
    _ ≤ R * (C * ‖z⁻¹ ^ 2‖ ^ 2) := mul_le_mul_of_nonneg_left hbound hRp.le
    _ = C / R ^ 3 := by rw [norm_pow, norm_inv, hz]; field_simp

/-- For a fixed inner circle and large outer radius, the corrected image lies in a disk
with radius (R+O(R^{-3})). -/
theorem eventually_corrected_image_subset {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 1)) (h0 : h 0 = 1)
    (hFd : DifferentiableOn ℂ (fun z => z * h (z⁻¹ ^ 2)) {z | 1 < ‖z‖})
    (hFi : InjOn (fun z => z * h (z⁻¹ ^ 2)) {z | 1 < ‖z‖})
    {a : ℝ} (ha : 1 < a) :
    ∃ C ≥ 0, ∀ᶠ (R : ℝ) in atTop, 0 < R ∧ ‖deriv h 0 / (R : ℂ) ^ 2‖ < 1 ∧
      ellipseCorrection (deriv h 0 / (R : ℂ) ^ 2) '' ((fun z => z * h (z⁻¹ ^ 2)) '' annulus a R) ⊆
        closedBall 0 (R + C / R ^ 3) := by
  let F : ℂ → ℂ := fun z => z * h (z⁻¹ ^ 2)
  let b := deriv h 0
  have hext : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hinner : sphere (0 : ℂ) a ⊆ {z : ℂ | 1 < ‖z‖} := by
    intro z hz
    change 1 < ‖z‖
    rwa [mem_sphere_zero_iff_norm.mp hz]
  have hapos : 0 < a := by linarith
  obtain ⟨w, _, hw⟩ := (isCompact_sphere (0 : ℂ) a).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hapos.le) (hFd.continuousOn.norm.mono hinner)
  let M := ‖F w‖
  obtain ⟨C₀, hC₀, hrem⟩ := exists_cubic_remainder hd h0
  let C := C₀ + ‖b‖ * (‖b‖ + C₀)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (max (2 * M) (‖b‖ + 1)))] with R hR
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hRM : 2 * M ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRb : ‖b‖ + 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp : 0 < R := by linarith
  let c := b / (R : ℂ) ^ 2
  have hc : ‖c‖ < 1 := by
    rw [show c = _ from rfl, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hRp.le,
      div_lt_one (by positivity)]
    nlinarith [norm_nonneg b]
  have hdet : LinearMap.det (ellipseCorrection c) ≠ 0 := by
    rw [det_ellipseCorrection]
    have := norm_nonneg c
    nlinarith
  let G : ℂ → ℂ := ellipseCorrection c ∘ F
  have hext' : closedAnnulus a R ⊆ {z : ℂ | 1 < ‖z‖} := fun _ hz => ha.trans_le hz.1
  have hGc : ContinuousOn G (closedAnnulus a R) :=
    (ellipseCorrection c).continuous_of_finiteDimensional.comp_continuousOn
      (hFd.continuousOn.mono hext')
  have hGo : IsOpen (G '' interior (closedAnnulus a R)) := by
    rw [show G '' interior (closedAnnulus a R) =
      ellipseCorrection c '' (F '' interior (closedAnnulus a R)) from (image_image (⇑(ellipseCorrection c)) F _).symm]
    have hFo := QuantumZipper.CA.isOpen_image_of_injOn hext hFd hFi isOpen_interior
      (interior_subset.trans hext')
    exact ((ellipseCorrection c).equivOfDetNeZero hdet).toContinuousLinearEquiv.isOpenMap _ hFo
  have hGbd : ∀ z ∈ frontier (closedAnnulus a R), ‖G z‖ ≤ R + C / R ^ 3 := by
    intro z hz
    rcases frontier_closedAnnulus_subset a R hz with hz | hz
    · have hzM : ‖F z‖ ≤ M := hw (mem_sphere_zero_iff_norm.mpr hz)
      have hG : ‖G z‖ ≤ 2 * M := by
        calc
          ‖G z‖ ≤ ‖F z‖ + ‖c * conj (F z)‖ := norm_sub_le _ _
          _ ≤ M + M := by
            rw [norm_mul c (conj (F z)), Complex.norm_conj]
            exact add_le_add hzM ((mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)).trans
              (by simpa using hzM))
          _ = _ := by ring
      exact hG.trans (hRM.trans (le_add_of_nonneg_right (by positivity)))
    · exact norm_corrected_outer_le (by linarith) hC₀ hz (hrem R hR2 z hz)
  refine ⟨hRp, hc, ?_⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  apply mem_closedBall_zero_iff.mpr
  exact norm_le_of_frontier (isCompact_closedAnnulus a R) hGc hGo hGbd ⟨hz.1.le, hz.2.le⟩

end IGBlueprint.Lib.KoebeAreaAnnulus
