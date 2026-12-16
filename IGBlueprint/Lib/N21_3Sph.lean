import IGBlueprint.PlaneGrowth
import IGBlueprint.Lib.N21_3Ext

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace

open SupercriticalConformalCovariance (IsConformalBijection)

/-! # Node 21.3: the exterior chart of a reciprocal disc map

For `f` with `reciprocalDisk K t f` (the normalized exterior map of 21.3: `𝔻 → ` unbounded component,
`0 ↦ ∞`, `(1/f)'(0) = e^{-t}`), the plane chart `F w = value (f (pt w))` maps the punctured disc
conformally onto the plane part `{z | pt z ∈ unboundedComp K}` (`isConformalBijection_chart`), and
`g = localCoord (invert ∘ f)` is `1/F` off `0`, `g(0) = 0`, `g'(0) = e^{-t}` (`chartRecip_*`).
These are the hypotheses of `zeroGFFTestCov_ext_sub` and `log_norm_deriv_eq_sub`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- The plane chart of a sphere map on the disc. -/
def chart (f : SphereMap) (w : ℂ) : ℂ := value (f (pt w))

/-- The plane part of a spherical region. -/
def planePart (V : Region) (hV : IsOpen V) : Opens ℂ :=
  ⟨pt ⁻¹' V, hV.preimage OnePoint.continuous_coe⟩

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem value_pole : value pole = 0 := rfl

theorem chart_spec {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f) {w : ℂ}
    (hw : w ∈ (puncDisc : Set ℂ)) : f (pt w) = pt (chart f w) := by
  have hbij := hf.1.1.2.2.1
  have hne : f (pt w) ≠ pole := by
    rw [← hf.2.1]
    intro h
    have := hbij.injOn ⟨w, hw.1, rfl⟩ ⟨0, Metric.mem_ball_self one_pos, rfl⟩ h
    exact hw.2 (pt_injective this)
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
  have : chart f w = z := by rw [chart, ← hz]; rfl
  rw [this, ← hz]; rfl

/-- **The plane chart is a conformal bijection of the punctured disc.** -/
theorem isConformalBijection_chart {K : Set ℂ} {t : ℝ} {f : SphereMap}
    (hf : reciprocalDisk K t f) :
    IsConformalBijection (chart f) puncDisc (planePart (unboundedComp K) hf.1.1.2.1.1) := by
  have hbij := hf.1.1.2.2.1
  have hdiff := hf.1.1.2.2.2.2
  refine ⟨fun w hw => ?_, ⟨fun w hw => ?_, fun w hw w' hw' h => ?_, fun z hz => ?_⟩⟩
  · refine (hdiff w ⟨w, hw.1, rfl⟩ ?_).differentiableWithinAt
    rw [chart_spec hf hw]; exact pt_ne_pole _
  · show pt (chart f w) ∈ unboundedComp K
    rw [← chart_spec hf hw]
    exact hbij.mapsTo ⟨w, hw.1, rfl⟩
  · have : f (pt w) = f (pt w') := by rw [chart_spec hf hw, chart_spec hf hw', h]
    exact pt_injective (hbij.injOn ⟨w, hw.1, rfl⟩ ⟨w', hw'.1, rfl⟩ this)
  · obtain ⟨x, ⟨w, hw, rfl⟩, hx⟩ := hbij.surjOn (show pt z ∈ unboundedComp K from hz)
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [hf.2.1] at hx
      exact pt_ne_pole z hx.symm
    refine ⟨w, ⟨hw, hw0⟩, ?_⟩
    show value (f (pt w)) = z
    rw [hx]; rfl

theorem invert_pt (z : ℂ) : invert (pt z) = if z = 0 then pole else pt z⁻¹ := rfl

/-- The reciprocal chart `g = localCoord (invert ∘ f)`. -/
theorem chartRecip_eq {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f) {w : ℂ}
    (hw : w ∈ (puncDisc : Set ℂ)) : localCoord (invert ∘ f) w = (chart f w)⁻¹ := by
  show value (invert (f (pt w))) = _
  rw [chart_spec hf hw, invert_pt]
  by_cases h0 : chart f w = 0
  · rw [if_pos h0, h0, inv_zero]; rfl
  · rw [if_neg h0]; rfl

theorem chartRecip_zero {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f) :
    localCoord (invert ∘ f) 0 = 0 := by
  show value (invert (f (pt 0))) = 0
  rw [hf.2.1]; rfl

theorem deriv_chartRecip {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f) :
    deriv (localCoord (invert ∘ f)) 0 = (Real.exp (-t) : ℂ) := hf.2.2

theorem differentiableAt_chartRecip_zero {K : Set ℂ} {t : ℝ} {f : SphereMap}
    (hf : reciprocalDisk K t f) : DifferentiableAt ℂ (localCoord (invert ∘ f)) 0 := by
  by_contra h
  have h1 := deriv_zero_of_not_differentiableAt h
  rw [hf.2.2] at h1
  exact (Real.exp_pos (-t)).ne' (by exact_mod_cast h1)

end IGBlueprint.Lib.N21_3
