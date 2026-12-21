import IGBlueprint.Lib.N4_1TargetIntervalFlow
import IGBlueprint.Lib.N4_1MovingCollar

/-! Uniform clearance of a moving closed interval supplies one fixed
slightly enlarged rectangle throughout a small time neighborhood. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem fixed_interval_discs {J : Set ℝ} {L R : ℝ → ℝ} (hL : ContinuousOn L J) (hR : ContinuousOn R J)
    (hLR : ∀ t ∈ J, L t ≤ R t) {E : ℝ → Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hclear : ∀ t ∈ J, ∀ y ∈ Icc (L t) (R t), ∀ z ∈ E t, δ ≤ ‖z-(y : ℂ)‖)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∃ ε > 0, ∀ t ∈ J, |t-t₀| < ε → ∀ x ∈ Ioo (L t₀-δ/8) (R t₀+δ/8),
      Disjoint (ball (x : ℂ) (δ/2)) (E t) := by
  obtain ⟨εL,hεL,hnearL⟩ := Metric.continuousWithinAt_iff.1 (hL t₀ ht₀) (δ/8) (by positivity)
  obtain ⟨εR,hεR,hnearR⟩ := Metric.continuousWithinAt_iff.1 (hR t₀ ht₀) (δ/8) (by positivity)
  refine ⟨min εL εR,lt_min hεL hεR,?_⟩
  intro t ht htnear x hx
  rw [lt_min_iff] at htnear
  have hl := hnearL ht (by simpa [Real.dist_eq] using htnear.1)
  have hr := hnearR ht (by simpa [Real.dist_eq] using htnear.2)
  rw [Real.dist_eq,abs_lt] at hl hr
  let y := max (L t) (min x (R t))
  have hy : y ∈ Icc (L t) (R t) := ⟨le_max_left _ _,max_le (hLR t ht) (min_le_right _ _)⟩
  have hxy : |x-y| < δ/4 := by
    rcases le_or_gt (L t) x with h|h
    · rcases le_or_gt x (R t) with h'|h'
      · simp [y,min_eq_left h',max_eq_right h,hδ]
      · have h'': L t ≤ R t := hLR t ht
        rw [show y = R t by simp [y,min_eq_right h'.le,max_eq_right h''],abs_of_nonneg (sub_nonneg.2 h'.le)]
        linarith [hx.2,hr.1]
    · have h' : min x (R t) ≤ L t := (min_le_left _ _).trans h.le
      rw [show y = L t by exact max_eq_left h',abs_of_nonpos (sub_nonpos.2 h.le)]
      linarith [hx.1,hl.2]
  refine Set.disjoint_left.2 fun z hz hze => ?_
  have hz' : ‖z-(x : ℂ)‖ < δ/2 := by rwa [mem_ball,dist_eq_norm] at hz
  have h := hclear t ht y hy z hze
  have he : z-(y : ℂ) = (z-(x : ℂ))+((x-y : ℝ) : ℂ) := by simp [ofReal_sub]
  rw [he] at h
  have htri := norm_add_le (z-(x : ℂ)) ((x-y : ℝ) : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at htri
  linarith

theorem uncentered_interval_clearance {W : ℝ → ℝ} {T l r δ : ℝ} {K : Set ℂ}
    (hclear : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (fwdMap W t l).re (fwdMap W t r).re,
      ∀ z ∈ closure (fwdMap W t '' K), δ ≤ ‖z-(y : ℂ)‖) :
    ∀ t ∈ Icc 0 T, ∀ y ∈ Icc ((fwdMap W t l).re+W t) ((fwdMap W t r).re+W t),
      ∀ z ∈ obstacle W K t, δ ≤ ‖z-(y : ℂ)‖ := by
  rintro t ht y hy z ⟨w,hw,rfl⟩
  have h := hclear t ht (y-W t) ⟨by linarith [hy.1],by linarith [hy.2]⟩ (fwdMap W t w) (subset_closure ⟨w,hw,rfl⟩)
  have he : gmap W t w-(y : ℂ) = fwdMap W t w-((y-W t : ℝ) : ℂ) := by simp [gmap,ofReal_sub]; ring
  rwa [he]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.fixed_interval_discs
#print axioms IGBlueprint.Lib.N4_1.uncentered_interval_clearance
