import InteractingSLE.Foundations.Loewner.ConformalImageFullClearance
import InteractingSLE.Spec.ZhanGT4.D9Clear
import InteractingSLE.Spec.Zhan.AvoidHeight

/-! A uniformly protected moving interval has fixed reflected discs
on short time neighborhoods of every point, including the endpoints. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem fixed_disc_of_interval_clearance {W : ℝ → ℝ} (hW : Continuous W) {T : ℝ}
    {l r : ℝ} (hlr : l < r) {u v : ℝ → ℂ} (hu : IsForwardSol W (l : ℂ) T u)
    (hv : IsForwardSol W (r : ℂ) T v) {K : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hclear : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (fwdMap W t l).re (fwdMap W t r).re,
      ∀ z ∈ closure (fwdMap W t '' K), δ ≤ ‖z-(y : ℂ)‖)
    {t₀ x : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    (hx : x ∈ Icc ((fwdMap W t₀ l).re + W t₀) ((fwdMap W t₀ r).re + W t₀)) :
    ∃ ε > 0, ∀ t ∈ Icc 0 T, |t-t₀| < ε → Disjoint (ball (x : ℂ) (δ/2)) (obstacle W K t) := by
  have hL : ContinuousOn (fun t => (fwdMap W t l).re) (Icc 0 T) := by
    apply continuous_re.comp_continuousOn
    exact hu.1.congr fun t ht => fwdMap_eq_of_isForwardSol hW hu ht
  have hR : ContinuousOn (fun t => (fwdMap W t r).re) (Icc 0 T) := by
    apply continuous_re.comp_continuousOn
    exact hv.1.congr fun t ht => fwdMap_eq_of_isForwardSol hW hv ht
  have horder : ∀ t ∈ Icc 0 T, (fwdMap W t l).re < (fwdMap W t r).re := by
    intro t ht
    rw [fwdMap_eq_of_isForwardSol hW hu ht,fwdMap_eq_of_isForwardSol hW hv ht]
    exact Zhan.re_lt_re_of_isForwardSol hW hlr hu hv ht
  let lam := (x - W t₀ - (fwdMap W t₀ l).re) / ((fwdMap W t₀ r).re - (fwdMap W t₀ l).re)
  have hden := sub_pos.2 (horder t₀ ht₀)
  have hlam : lam ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hx.1]) hden.le,
    (div_le_iff₀ hden).2 (by linarith [hx.2])⟩
  let y := fun t => (1-lam)*(fwdMap W t l).re+lam*(fwdMap W t r).re
  have hyt : ∀ t ∈ Icc 0 T, y t ∈ Icc (fwdMap W t l).re (fwdMap W t r).re := by
    intro t ht
    have ho := (horder t ht).le
    constructor <;> dsimp [y] <;> nlinarith [mul_nonneg hlam.1 (sub_nonneg.2 ho),mul_nonneg (sub_nonneg.2 hlam.2) (sub_nonneg.2 ho)]
  have hy0 : y t₀ + W t₀ = x := by
    dsimp [y,lam]
    field_simp [hden.ne']
    ring
  have hyc : ContinuousOn (fun t => y t + W t) (Icc 0 T) :=
    ((continuousOn_const.mul hL).add (continuousOn_const.mul hR)).add hW.continuousOn
  obtain ⟨ε,hε,hnear⟩ := Metric.continuousWithinAt_iff.1 (hyc t₀ ht₀) (δ/2) (by positivity)
  refine ⟨ε,hε,?_⟩
  intro t ht hclose
  have hdist := hnear ht (by rwa [Real.dist_eq])
  rw [hy0,Real.dist_eq] at hdist
  refine Set.disjoint_left.2 ?_
  rintro z hz ⟨w,hw,rfl⟩
  have hcl := hclear t ht (y t) (hyt t ht) (fwdMap W t w) (subset_closure ⟨w,hw,rfl⟩)
  have hz' : ‖gmap W t w - (x : ℂ)‖ < δ/2 := by rwa [mem_ball,dist_eq_norm] at hz
  have heq : fwdMap W t w - (y t : ℂ) = (gmap W t w - (x : ℂ)) + ((x - (y t+W t) : ℝ) : ℂ) := by
    simp [gmap,ofReal_sub,ofReal_add]
  rw [heq] at hcl
  have hn := norm_add_le (gmap W t w - (x : ℂ)) ((x - (y t+W t) : ℝ) : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at hn
  linarith

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.fixed_disc_of_interval_clearance
