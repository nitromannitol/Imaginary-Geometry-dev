import IGBlueprint.Lib.N75_0FinDirAcc
import IGBlueprint.Lib.N23_1DiskAccess

/-! # Node 76.10: the inverse radial map as a reciprocal chart

`out W t` is the inverse radial map read outside the unit circle, by the inversion. It is a normalized reciprocal chart, so the boundary logs of
node 29.1 and the access estimate `N75_0Fin.access` apply to it. Its reciprocal is the inverse radial map (`recip_out`). `lg W t` is the boundary log:
`exp (lg W t z) = exp (-t) z / f z` with `f` the inverse radial map (`lg_props`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N76_10Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.N29_1 IGBlueprint.Lib.SphereTopology

/-- The hypotheses on the radial flow. -/
structure Flow (W : Angle) : Prop where
  cont : Continuous W
  gen : ∀ t, diskGenerated W t
  tip : Continuous (radialTip W)

/-- The inverse radial map in the exterior of the circle. -/
def out (W : Angle) (t : ℝ≥0) : SphereMap := invert ∘ pt ∘ radialInv W t ∘ value

/-- The plane set which the exterior chart omits. -/
def hull (W : Angle) (t : ℝ≥0) : Set ℂ := {x | pt x ∉ invert '' (pt '' radialDomain W t)}

/-- The boundary log of the exterior chart. -/
def lg (W : Angle) (t : ℝ≥0) : ℂ → ℂ := bdLog t (out W t)

theorem recip_out (W : Angle) (t : ℝ≥0) : recip (out W t) = radialInv W t := by
  funext z
  show value (invert (invert (pt (radialInv W t z)))) = _
  rw [invert_invert]; rfl

theorem zero_mem_hull (W : Angle) (t : ℝ≥0) : (0 : ℂ) ∈ hull W t := by
  rintro ⟨_, ⟨y, -, rfl⟩, h⟩
  have h1 := congrArg invert h
  rw [invert_invert, invert_pt_zero] at h1
  exact OnePoint.coe_ne_infty y h1

variable {W : Angle} {t : ℝ≥0}

theorem zero_D : (0 : ℂ) ∈ D := mem_ball_self one_pos

theorem omitted (hW : Continuous W) (hg : diskGenerated W t) : unboundedComp (hull W t) = invert '' (pt '' radialDomain W t) := by
  have hf := N23_1.extended_radialInv hW hg
  have h0 : (0 : ℂ) ∈ radialDomain W t := RadGen.zero_mem_radialDomain (RadSew.contW hW t)
  have hp : pole ∈ invert '' (pt '' radialDomain W t) := ⟨pt 0, ⟨0, h0, rfl⟩, invert_pt_zero⟩
  have hc : (pt '' hull W t)ᶜ = invert '' (pt '' radialDomain W t) := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact ⟨fun _ => hp, fun _ => fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h⟩
    | coe z =>
      constructor
      · intro h
        by_contra h1
        exact h ⟨z, h1, rfl⟩
      · rintro h ⟨y, hy, h1⟩
        exact hy (by rw [h1]; exact h)
  unfold unboundedComp
  rw [hc]
  exact ((hf.1.2.1.2.image _ continuous_invert.continuousOn).isPreconnected).connectedComponentIn hp

/-- **The exterior chart** is a normalized reciprocal chart. -/
theorem chart (hW : Continuous W) (hg : diskGenerated W t) : reciprocalDisk (hull W t) t (out W t) := by
  have hf := N23_1.extended_radialInv hW hg
  have hc := RadSew.contW hW t
  have hz : radialInv W t 0 = 0 := radialInv_zero hc
  have hV : IsRegion (invert '' (pt '' radialDomain W t)) :=
    ⟨invertHomeo.isOpenMap _ hf.1.2.1.1, hf.1.2.1.2.image _ continuous_invert.continuousOn⟩
  rw [reciprocalDisk, omitted hW hg]
  refine ⟨⟨⟨hf.1.1, hV, ?_, continuous_invert.comp_continuousOn hf.1.2.2.2.1, ?_⟩, continuous_invert.comp_continuousOn hf.2⟩, ?_, ?_⟩
  · exact (invertHomeo.injective.injOn.bijOn_image).comp hf.1.2.2.1
  · intro z hzD hne
    have hD : z ∈ D := by
      obtain ⟨u, hu, he⟩ := hzD
      rwa [← OnePoint.coe_injective he]
    have h0 : radialInv W t z ≠ 0 := fun h => hne (by
      show invert (pt (radialInv W t z)) = pole
      rw [h, invert_pt_zero])
    have h1 : localCoord (out W t) = fun z => (radialInv W t z)⁻¹ := funext fun z => value_invert (pt (radialInv W t z))
    rw [h1]
    exact (hg.2.1.differentiableAt (isOpen_ball.mem_nhds hD)).inv h0
  · show invert (pt (radialInv W t 0)) = pole
    rw [hz, invert_pt_zero]
  · have h1 : localCoord (invert ∘ out W t) = radialInv W t := recip_out W t
    rw [h1, (radialInv_hasDerivAt_zero hc).deriv, Complex.ofReal_exp]
    push_cast; rfl

theorem inv_ne_zero' (hW : Continuous W) (hg : diskGenerated W t) {z : ℂ} (hz : z ∈ closure D) (h0 : z ≠ 0) : radialInv W t z ≠ 0 := by
  have hc := RadSew.contW hW t
  by_cases hD : z ∈ D
  · exact radialInv_ne_zero hc hD h0
  · intro h
    refine RadSew.not_mem_image_of_frontier hg.1 (RadGen.injOn_radialInv hc) (fun s hs ho => RadGen.isOpen_image_radialInv hc ho hs) hz hD ?_
    rw [h]
    exact ⟨0, zero_D, radialInv_zero hc⟩

theorem out_pt {z : ℂ} (h : radialInv W t z ≠ 0) : out W t (pt z) = pt (radialInv W t z)⁻¹ := invert_pt_of_ne h

/-- **The boundary log**: continuous on the closed disk without zero, a logarithm of `exp (-t) z / f z`, and equal to the log in the disk. -/
theorem lg_props (hW : Continuous W) (hg : diskGenerated W t) {z : ℂ} (hz : z ∈ closure D) (h0 : z ≠ 0) :
    ContinuousWithinAt (lg W t) (closure D) z ∧ Complex.exp (lg W t z) = (Real.exp (-t) : ℂ) * z / radialInv W t z ∧
      Tendsto (logAt D (diskB t (out W t)) 0 0) (𝓝[D] z) (𝓝 (lg W t z)) := by
  have hne := inv_ne_zero' hW hg hz h0
  obtain ⟨h1, h2, h3⟩ := bdLog_props (chart hW hg) (zero_mem_hull W t) hz (inv_ne_zero hne) (out_pt hne)
  refine ⟨h1, h2.trans ?_, h3⟩
  rw [extB, out_pt hne, div_eq_mul_inv]; rfl

theorem lg_eq (hW : Continuous W) (hg : diskGenerated W t) {z : ℂ} (hz : z ∈ D) (h0 : z ≠ 0) :
    lg W t z = logAt D (diskB t (out W t)) 0 0 z := by
  have h1 := (lg_props hW hg (subset_closure hz) h0).2.2
  have h2 := (logAt_diskB (chart hW hg) (zero_mem_hull W t)).1.continuousOn z hz
  have : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hz)
  exact tendsto_nhds_unique h1 h2

end IGBlueprint.Lib.N76_10Fin
