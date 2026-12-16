import IGBlueprint.Lib.RadialHolo
import Mathlib.Analysis.Complex.OpenMapping

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.RadGen

open IGBlueprint IGBlueprint.Lib

/-! # Interior part of `diskGenerated`

For a driver continuous on `[0, T]`, the inverse radial map `F = radialInv W T` is holomorphic and
injective on the disk with image the radial domain (`RadialFlow`, `RadialHolo`). The radial
domain is therefore open (open mapping theorem), the radial map is the continuous inverse there,
and its derivative at the center is `e^T`. -/

variable {W : Angle} {T : ℝ≥0}

theorem injOn_radialInv (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    InjOn (radialInv W T) D := by
  intro a ha b hb hab
  have h1 := (radialInv_spec hW ha).2
  have h2 := (radialInv_spec hW hb).2
  rw [← h1, ← h2, hab]

theorem bijOn_radialInv (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    BijOn (radialInv W T) D (radialDomain W T) := by
  refine ⟨fun z hz => (radialInv_spec hW hz).1, injOn_radialInv hW, fun z hz => ?_⟩
  exact ⟨radialMap W T z, radialMap_mem hz, radialInv_radialMap hz⟩

theorem invOn_radial (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    InvOn (radialMap W T) (radialInv W T) D (radialDomain W T) :=
  ⟨fun z hz => (radialInv_spec hW hz).2, fun z hz => radialInv_radialMap hz⟩

theorem isOpen_D : IsOpen D := isOpen_ball

theorem isPreconnected_D : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected

/-- Images of open subsets of the disk under `radialInv` are open. -/
theorem isOpen_image_radialInv (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {s : Set ℂ} (hs : IsOpen s) (hsD : s ⊆ D) : IsOpen (radialInv W T '' s) := by
  have han : AnalyticOnNhd ℂ (radialInv W T) D :=
    (radialInv_differentiableOn hW).analyticOnNhd isOpen_D
  rcases han.is_constant_or_isOpen isPreconnected_D with ⟨w, hw⟩ | hopen
  · exfalso
    have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
    have h1 : (1 / 2 : ℂ) ∈ D := by
      rw [D, mem_ball, dist_zero_right]; norm_num
    have := injOn_radialInv hW h0 h1 (by rw [hw 0 h0, hw _ h1])
    norm_num at this
  · exact hopen s hsD hs

theorem isOpen_radialDomain (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    IsOpen (radialDomain W T) := by
  rw [← (bijOn_radialInv hW).image_eq]
  exact isOpen_image_radialInv hW isOpen_D subset_rfl

theorem zero_mem_radialDomain (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    (0 : ℂ) ∈ radialDomain W T := by
  have h := (radialInv_spec hW (mem_ball_self one_pos)).1
  rwa [radialInv_zero hW] at h

theorem continuousOn_radialMap (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    ContinuousOn (radialMap W T) (radialDomain W T) := by
  have hbij := bijOn_radialInv hW
  have hinv := invOn_radial hW
  refine (continuousOn_open_iff (isOpen_radialDomain hW)).2 fun V hV => ?_
  have : radialDomain W T ∩ radialMap W T ⁻¹' V = radialInv W T '' (V ∩ D) := by
    ext z
    constructor
    · rintro ⟨hz, hzV⟩
      exact ⟨radialMap W T z, ⟨hzV, radialMap_mem hz⟩, hinv.2 hz⟩
    · rintro ⟨w, ⟨hwV, hwD⟩, rfl⟩
      exact ⟨hbij.mapsTo hwD, by rw [mem_preimage, hinv.1 hwD]; exact hwV⟩
  rw [this]
  exact isOpen_image_radialInv hW (hV.inter isOpen_D) inter_subset_right

theorem radialMap_zero (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    radialMap W T 0 = 0 := by
  have h := (invOn_radial hW).1 (mem_ball_self one_pos : (0 : ℂ) ∈ D)
  rwa [radialInv_zero hW] at h

/-- The radial map has derivative `e^T` at the center. -/
theorem hasDerivAt_radialMap_zero
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    HasDerivAt (radialMap W T) (Real.exp T : ℂ) 0 := by
  have hdom := isOpen_radialDomain hW
  have h0 := zero_mem_radialDomain hW
  have hc : ContinuousAt (radialMap W T) 0 :=
    (continuousOn_radialMap hW).continuousAt (hdom.mem_nhds h0)
  have hf := radialInv_hasDerivAt_zero hW
  rw [← radialMap_zero hW] at hf
  have hev : ∀ᶠ y in 𝓝 (0 : ℂ), radialInv W T (radialMap W T y) = y :=
    Filter.eventually_of_mem (hdom.mem_nhds h0) fun y hy => (invOn_radial hW).2 hy
  have := hf.of_local_left_inverse hc (Complex.exp_ne_zero _) hev
  rw [← Complex.exp_neg, neg_neg, ← Complex.ofReal_exp] at this
  exact this

theorem deriv_radialMap_zero (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    deriv (radialMap W T) 0 = (Real.exp T : ℂ) :=
  (hasDerivAt_radialMap_zero hW).deriv

end IGBlueprint.Lib.RadGen
