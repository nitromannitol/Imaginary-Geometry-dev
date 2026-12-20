import IGBlueprint.Lib.N23_1CutGeometry
import IGBlueprint.Lib.N20_1Rotate
import IGBlueprint.Lib.N21_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib SW

/-- Rotational covariance extends to all closed disk accesses in two
actual generated radial chains. -/
theorem radialInv_rotate_closed {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    (hg : diskGenerated W t) (c : ℝ) (hg' : diskGenerated (fun r => c+W r) t)
    {z : ℂ} (hz : z ∈ closure D) :
    radialInv (fun r => c+W r) t (cis c*z) = cis c*radialInv W t z := by
  let F := fun z => radialInv (fun r => c+W r) t (cis c*z)
  let G := fun z => cis c*radialInv W t z
  have hrot : MapsTo (fun z => cis c*z) (closure D) (closure D) := by
    intro z hz
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hz ⊢
    simpa [norm_mul,norm_cis] using hz
  have hFc : ContinuousOn F (closure D) := hg'.1.comp (continuous_const.mul continuous_id).continuousOn hrot
  have hGc : ContinuousOn G (closure D) := continuousOn_const.mul hg.1
  have he : EqOn F G D := fun z hz => N20_1.radialInv_rotate hW hz c
  exact he.of_subset_closure hFc hGc subset_closure le_rfl hz

/-- The actual chart record coordinates are invariant under common
rotation of the driver and pole. -/
theorem RadialWindowGeometry.rotate {W : Angle} {pole y gap T : ℝ} (h : RadialWindowGeometry W pole y gap T)
    (hW : Continuous W) (c : ℝ)
    (hg : ∀ r : ℝ≥0, (r : ℝ) ≤ T → diskGenerated (fun u => c+W u) r) :
    RadialWindowGeometry (fun r => c+W r) (c+pole) y gap T := by
  let V : Angle := fun r => c+W r
  have hn := N21_1.cis_ne_zero c
  have htip (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : radialTip V r = cis c*radialTip W r :=
    N20_1.radialTip_rotate hW (h.1 r hr) c (hg r hr)
  have hcay (z : ℂ) : cay (cis (c+pole)) (cis c*z) = cay (cis pole) z := by
    rw [N21_1.cis_add]
    unfold cay
    rw [←mul_add,←mul_sub,show Complex.I*(cis c*(cis pole+z)) = cis c*(Complex.I*(cis pole+z)) by ring]
    exact mul_div_mul_left _ _ hn
  have hcircle (r : ℝ≥0) (hr : (r : ℝ) ≤ T) (hc : radialTip V r ∈ circle) : radialTip W r ∈ circle := by
    rw [htip r hr] at hc
    have hh := mem_sphere_zero_iff_norm.1 hc
    rw [norm_mul,norm_cis,one_mul] at hh
    exact mem_sphere_zero_iff_norm.2 hh
  obtain ⟨_,hi,hpole,side,hs,hrec⟩ := h
  refine ⟨hg,?_,?_,side,hs,?_⟩
  · intro r hr v hv he
    change radialTip V r = radialTip V v at he
    rw [htip r hr,htip v hv] at he
    exact hi hr hv (mul_left_cancel₀ hn he)
  · intro r hr he
    change radialTip V r = cis (c+pole) at he
    rw [htip r hr,N21_1.cis_add] at he
    exact hpole r hr (mul_left_cancel₀ hn he)
  · intro r hr0 hr hrc
    have hh := hrec r hr0 hr (hcircle r hr hrc)
    change _ < side.sign*(cay (cis (c+pole)) (radialTip V r)).re ∧ _
    rw [htip r hr,hcay]
    refine ⟨hh.1,?_⟩
    intro v hv hvc
    have hvT : (v : ℝ) ≤ T := (NNReal.coe_le_coe.2 hv.le).trans hr
    change side.sign*(cay (cis (c+pole)) (radialTip V v)).re < _
    rw [htip v hvT,hcay]
    exact hh.2 v hv (hcircle v hvT hvc)

/-- The last-contact force read is equivariant under common rotation. -/
theorem RadialWindowForceRead.rotate {W g : Angle} {T : ℝ} (h : RadialWindowForceRead W g T)
    (hW : Continuous W) (c : ℝ)
    (hg : ∀ r : ℝ≥0, (r : ℝ) ≤ T → diskGenerated W r)
    (hg' : ∀ r : ℝ≥0, (r : ℝ) ≤ T → diskGenerated (fun u => c+W u) r) :
    RadialWindowForceRead (fun r => c+W r) g T := by
  let V : Angle := fun r => c+W r
  have htip (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : radialTip V r = cis c*radialTip W r :=
    N20_1.radialTip_rotate hW (hg r hr) c (hg' r hr)
  have hcircle (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : radialTip V r ∈ circle ↔ radialTip W r ∈ circle := by
    rw [htip r hr]
    change (cis c*radialTip W r ∈ sphere (0 : ℂ) 1) ↔ (radialTip W r ∈ sphere (0 : ℂ) 1)
    rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,norm_mul,norm_cis,one_mul]
  intro t τ ht hτ hτc hlast
  have hτT := (NNReal.coe_le_coe.2 hτ).trans ht.le
  have hh := h t τ ht hτ ((hcircle τ hτT).1 hτc) (fun r hr hrc => hlast r hr ((hcircle r ((NNReal.coe_le_coe.2 hr).trans ht.le)).2 hrc))
  change radialInv V t (cis (c+W t+g t)) = (if τ = 0 then cis (c+W 0+g 0) else radialTip V τ)
  rw [show c+W t+g t = c+(W t+g t) by ring,N21_1.cis_add,
    radialInv_rotate_closed hW (hg t ht.le) c (hg' t ht.le) (RadSew.mem_closure_D_cis _),hh]
  split_ifs with h0
  · rw [show c+W 0+g 0 = c+(W 0+g 0) by ring,N21_1.cis_add]
    simp only [N21_1.cis_add]
  · exact (htip τ hτT).symm

end IGBlueprint.Lib.N23_1
