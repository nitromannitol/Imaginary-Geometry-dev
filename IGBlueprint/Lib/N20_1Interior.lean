import IGBlueprint.Lib.N20_1Z
import QuantumZipper.Proofs.Complex.BasicsUnivalent

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_1

/-- The normalized inverse chart has proper range at every strictly positive time. -/
theorem radialDomain_ne_D {W : Angle} (hW : Continuous W) {t : ℝ≥0} (ht : 0 < t) :
    radialDomain W t ≠ D := by
  intro hdom
  have hw := RadSew.contW hW t
  let f := radialInv W t
  have hf : DifferentiableOn ℂ f D := radialInv_differentiableOn hw
  have hbij : BijOn f D (radialDomain W t) := RadGen.bijOn_radialInv hw
  have hD : IsOpen D := isOpen_ball
  let e := QuantumZipper.CA.univalentOPH hD hf hbij.injOn
  have hge : EqOn (radialMap W t) e.symm (radialDomain W t) := by
    intro z hz
    have hs : radialMap W t z ∈ D := radialMap_mem hz
    have hse : radialMap W t z ∈ e.source := hs
    have he := e.left_inv hse
    change e.symm (radialInv W t (radialMap W t z)) = radialMap W t z at he
    rw [radialInv_radialMap hz] at he
    exact he.symm
  have hderiv := QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hf hbij.injOn
  rw [hbij.image_eq] at hderiv
  have h₀ : radialMap W t 0 = 0 := RadGen.radialMap_zero hw
  have hd : DifferentiableOn ℂ (radialMap W t) (ball (0 : ℂ) 1) := by
    change DifferentiableOn ℂ (radialMap W t) D
    rw [← hdom]
    exact hderiv.congr hge
  have hmap : MapsTo (radialMap W t) (ball (0 : ℂ) 1) (closedBall (radialMap W t 0) 1) := by
    rw [h₀]
    intro z hz
    have hz' : z ∈ radialDomain W t := by rw [hdom]; exact hz
    exact ball_subset_closedBall (radialMap_mem hz')
  have hbound := Complex.norm_deriv_le_one_of_mapsTo_ball hd hmap zero_lt_one
  rw [RadGen.deriv_radialMap_zero hw, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hbound
  exact (not_le_of_gt (Real.one_lt_exp_iff.2 (NNReal.coe_pos.2 ht))) hbound

/-- A generated radial curve visits the interior before any strictly positive capacity. -/
theorem exists_interior_tip {W : Angle} (hW : Continuous W) {t : ℝ≥0} (ht : 0 < t)
    (hgen : diskGenerated W t) : ∃ s ∈ Icc (0 : ℝ≥0) t, radialTip W s ∈ D := by
  by_contra h
  push Not at h
  have hset : D \ radialTip W '' Icc (0 : ℝ≥0) t = D := by
    ext z
    constructor
    · exact fun hz => hz.1
    · intro hz
      refine ⟨hz, ?_⟩
      rintro ⟨u, hu, rfl⟩
      exact h u hu hz
  have hcomp : connectedComponentIn D (0 : ℂ) = D :=
    (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn (mem_ball_self one_pos)
  have he := hgen.2.2.2.2.2
  rw [hset, hcomp] at he
  exact radialDomain_ne_D hW ht he

/-- Once the tip is interior, continuity makes all nearby preimages of the driver point
map to the interior in the initial chart. -/
theorem inverse_maps_near_driver_inside {W : Angle} {s : ℝ≥0}
    (hgen : diskGenerated W s) (htip : radialTip W s ∈ D) :
    ∃ ε > 0, ∀ v ∈ closure D, ‖v - cis (W s)‖ < ε → radialInv W s v ∈ D := by
  have hz : cis (W s) ∈ closure D := RadSew.mem_closure_D_cis _
  have hf := hgen.1.continuousWithinAt hz
  have hmem : radialInv W s ⁻¹' D ∈ 𝓝[closure D] (cis (W s)) :=
    hf (Metric.isOpen_ball.mem_nhds htip)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  exact ⟨ε, hε, fun v hv hnorm => hsub ⟨by simpa [dist_eq_norm] using hnorm, hv⟩⟩

end IGBlueprint.Lib.N20_1
