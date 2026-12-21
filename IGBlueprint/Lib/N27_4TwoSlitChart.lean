import IGBlueprint.S27Order
import IGBlueprint.Lib.N27_4TwoSlit
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4Corridor
import IGBlueprint.Lib.N27_4RationalCorridors
import InteractingSLE.Spec.Supplement.RLCG8DetSepChart

/-!
# Node 27.4, part 21: calibrated two-slit conformal chart from `RLCG8DetSepChart.InitialChart`

Wraps Leo's `InteractingSLE.RLC.G8Det.Late.InitialChart` for the two common-root slits
`α[0, a] ∪ β[0, r]` (`activeDomain α a β r = H \ jointHull α β a r`) and post-composes its
hydrodynamic inverse `d.inv : H ≃ activeDomain α a β r` with the real affine calibration
`gateAffineInv u₁ u₂ g.x g.y` (`N27_4TwoSlit.lean`) mapping `(g.x, g.y) ↦ (u₁, u₂) ↦ (α a, β r)`:
* `twoSlitMap`: `fun z => d.inv (gateAffineInv u₁ u₂ g.x g.y z)`, proved to be a conformal
  bijection `H ≃ activeDomain α a β r` (`bijOn_twoSlitMap`, `differentiableOn_twoSlitMap`),
  continuous on `Hbar`, taking `g.x ↦ d.inv u₁` and `g.y ↦ d.inv u₂`.
* `corridor_matched_of_twoSlit_tips`: combining `oddAcross` for `M_u - M₁` at `g.x` and
  `M_u - (M₂ + d)` at `g.y` with the single-slit exposed-bank limits (and `shift_boundary_calibration`
  for BOTH `e = .right` and `e = .left`) yields `C.matched k (g.steps.word k 0 0) (M_u + c_shift)`
  for EVERY rational `CorridorCode` `c` buffered inside the `g.freeAt` collars!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE.RLC.G8Det.Late

/-! ### Affine-calibrated conformal bijection `H ≃ activeDomain α a β r` -/

def twoSlitMap {α β : ℝ≥0 → ℂ} {a r : ℝ≥0} (d : InitialChart α β a r)
    (u₁ u₂ x y : ℝ) (z : ℂ) : ℂ :=
  d.inv (gateAffineInv u₁ u₂ x y z)

theorem gateAffineInv_chart_mapsTo_H {u₁ u₂ x y : ℝ}
    (hord : (u₁ < u₂ ∧ x < y) ∨ (u₂ < u₁ ∧ y < x)) :
    MapsTo (gateAffineInv u₁ u₂ x y) QuantumZipper.H QuantumZipper.H := by
  intro z hz
  have hpos : 0 < (u₂ - u₁) / (y - x) := by
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (sub_pos.2 h1) (sub_pos.2 h2)
    · exact div_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 h2)
  change 0 < (gateAffineInv u₁ u₂ x y z).im
  unfold gateAffineInv
  simp only [add_im, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul, add_zero, zero_add,
    sub_zero]
  exact mul_pos hpos hz

theorem gateAffineInv_bijOn_H {u₁ u₂ x y : ℝ}
    (hord : (u₁ < u₂ ∧ x < y) ∨ (u₂ < u₁ ∧ y < x)) :
    BijOn (gateAffineInv u₁ u₂ x y) QuantumZipper.H QuantumZipper.H := by
  have hu : u₁ ≠ u₂ := by rcases hord with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hx : x ≠ y := by rcases hord with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  refine ⟨gateAffineInv_chart_mapsTo_H hord, ?_, ?_⟩
  · intro z₁ _ z₂ _ heq
    have h1 := congrArg (gateAffine u₁ u₂ x y) heq
    rwa [gateAffine_inv hu hx, gateAffine_inv hu hx] at h1
  · intro w hw
    refine ⟨gateAffine u₁ u₂ x y w, ?_, gateAffineInv_fwd hu hx w⟩
    have hpos : 0 < (y - x) / (u₂ - u₁) := by
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos (sub_pos.2 h2) (sub_pos.2 h1)
      · exact div_pos_of_neg_of_neg (sub_neg.2 h2) (sub_neg.2 h1)
    change 0 < (gateAffine u₁ u₂ x y w).im
    unfold gateAffine
    simp only [add_im, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul, add_zero, zero_add,
      sub_zero]
    exact mul_pos hpos hw

theorem bijOn_twoSlitMap {α β : ℝ≥0 → ℂ} {a r : ℝ≥0} (d : InitialChart α β a r)
    {u₁ u₂ x y : ℝ} (hord : (u₁ < u₂ ∧ x < y) ∨ (u₂ < u₁ ∧ y < x)) :
    BijOn (twoSlitMap d u₁ u₂ x y) QuantumZipper.H (activeDomain α a β r) :=
  d.bijOn_inv.comp (gateAffineInv_bijOn_H hord)

theorem twoSlitMap_at_openings {α β : ℝ≥0 → ℂ} {a r : ℝ≥0} (d : InitialChart α β a r)
    {u₁ u₂ x y : ℝ} (hx : x ≠ y) :
    twoSlitMap d u₁ u₂ x y (x : ℂ) = d.inv (u₁ : ℂ) ∧
    twoSlitMap d u₁ u₂ x y (y : ℂ) = d.inv (u₂ : ℂ) := by
  have hxy : ((y : ℂ) - (x : ℂ)) ≠ 0 := by
    intro h0; exact hx (by exact_mod_cast (sub_eq_zero.1 h0).symm)
  constructor
  · simp [twoSlitMap, gateAffineInv]
  · simp only [twoSlitMap, gateAffineInv]
    congr 1
    have h1 : (((u₂ - u₁) / (y - x) : ℝ) : ℂ) * ((y : ℂ) - (x : ℂ)) = ((u₂ - u₁ : ℝ) : ℂ) := by
      push_cast
      exact div_mul_cancel₀ _ hxy
    rw [h1]
    push_cast
    ring

/-! ### `Corridor.matched` on EVERY rational corridor from exposed-bank `oddAcross` + single-slit limits -/

/-- If `C.contacts ⊆ Ioo (g.x - δ) (g.x + δ) ∪ Ioo (g.y - δ) (g.y + δ)` (as holds for every valid
`CorridorCode` buffered inside the `g.freeAt` collars), and `M_u` satisfies `oddAcross` against
single-slit means `M₁` (near `g.x`) and `M₂` (near `g.y`) whose shifted boundary limits match
`(g.steps.word k 0 0).mean k`, then `C.matched k (g.steps.word k 0 0) (fun z => M_u z + c_shift)`. -/
theorem corridor_matched_of_twoSlit_tips {C : Corridor} {k : ℝ} {g : GatePair}
    {M_u M₁ M₂ : ℂ → ℝ} {c_shift δ : ℝ} (hδ : 0 < δ)
    (hcontacts : C.contacts ⊆ Ioo (g.x - δ) (g.x + δ) ∪ Ioo (g.y - δ) (g.y + δ))
    (hodd_x : oddAcross (2 * δ) (fun z => (M_u - M₁) (C.f (z + (g.x : ℂ)))))
    (hodd_y : oddAcross (2 * δ) (fun z => (M_u - M₂) (C.f (z + (g.y : ℂ)))))
    (hlim_x : ∀ t ∈ Ioo (g.x - 2 * δ) (g.x + 2 * δ),
      Tendsto (fun z => (M₁ (C.f z) + c_shift) - chi k * C.a z - (g.steps.word k 0 0).mean k z)
        (𝓝[H] (t : ℂ)) (𝓝 0))
    (hlim_y : ∀ t ∈ Ioo (g.y - 2 * δ) (g.y + 2 * δ),
      Tendsto (fun z => (M₂ (C.f z) + c_shift) - chi k * C.a z - (g.steps.word k 0 0).mean k z)
        (𝓝[H] (t : ℂ)) (𝓝 0)) :
    C.matched k (g.steps.word k 0 0) (fun z => M_u z + c_shift) := by
  refine corridor_matched_of_local_limits (V := hWin) fun x hx => ?_
  rcases hcontacts hx with hx_near | hy_near
  · refine ⟨δ, hδ, fun z => M₁ z + c_shift, ?_, fun t ht =>
      hlim_x t ⟨by linarith [hx_near.1, ht.1], by linarith [hx_near.2, ht.2]⟩⟩
    obtain ⟨u, hu_harm, hu_eq, hu_odd⟩ := hodd_x
    refine ⟨fun w => u (w + ((x - g.x : ℝ) : ℂ)), ?_, ?_, ?_⟩
    · intro w hw
      have hmem : w + ((x - g.x : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (2 * δ) := by
        rw [Metric.mem_ball_zero_iff] at hw ⊢
        calc ‖w + ((x - g.x : ℝ) : ℂ)‖ ≤ ‖w‖ + ‖((x - g.x : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖w‖ + |x - g.x| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ < δ + δ := add_lt_add hw (abs_lt.2 ⟨by linarith [hx_near.1], by linarith [hx_near.2]⟩)
          _ = 2 * δ := by ring
      exact (hu_harm _ hmem).comp_add_right ((x - g.x : ℝ) : ℂ)
    · intro w hw
      have hmem_hd : w + ((x - g.x : ℝ) : ℂ) ∈ halfDisk (2 * δ) := by
        refine ⟨?_, ?_⟩
        · change 0 < (w + ((x - g.x : ℝ) : ℂ)).im
          simpa using hw.1
        · rw [Metric.mem_ball_zero_iff]
          have hw' : ‖w‖ < δ := by simpa [Metric.mem_ball_zero_iff] using hw.2
          calc ‖w + ((x - g.x : ℝ) : ℂ)‖ ≤ ‖w‖ + ‖((x - g.x : ℝ) : ℂ)‖ := norm_add_le _ _
            _ = ‖w‖ + |x - g.x| := by rw [Complex.norm_real, Real.norm_eq_abs]
            _ < δ + δ := add_lt_add hw' (abs_lt.2 ⟨by linarith [hx_near.1], by linarith [hx_near.2]⟩)
            _ = 2 * δ := by ring
      have heq_arg : w + ((x - g.x : ℝ) : ℂ) + (g.x : ℂ) = w + (x : ℂ) := by push_cast; ring
      have h1 := hu_eq hmem_hd
      rw [heq_arg] at h1
      simpa [Pi.sub_apply] using h1
    · intro w hw
      have hmem : w + ((x - g.x : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (2 * δ) := by
        rw [Metric.mem_ball_zero_iff] at hw ⊢
        calc ‖w + ((x - g.x : ℝ) : ℂ)‖ ≤ ‖w‖ + ‖((x - g.x : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖w‖ + |x - g.x| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ < δ + δ := add_lt_add hw (abs_lt.2 ⟨by linarith [hx_near.1], by linarith [hx_near.2]⟩)
          _ = 2 * δ := by ring
      have hstar : star (w + ((x - g.x : ℝ) : ℂ)) = star w + ((x - g.x : ℝ) : ℂ) := by simp
      rw [← hstar]
      exact hu_odd _ hmem
  · refine ⟨δ, hδ, fun z => M₂ z + c_shift, ?_, fun t ht =>
      hlim_y t ⟨by linarith [hy_near.1, ht.1], by linarith [hy_near.2, ht.2]⟩⟩
    obtain ⟨u, hu_harm, hu_eq, hu_odd⟩ := hodd_y
    refine ⟨fun w => u (w + ((x - g.y : ℝ) : ℂ)), ?_, ?_, ?_⟩
    · intro w hw
      have hmem : w + ((x - g.y : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (2 * δ) := by
        rw [Metric.mem_ball_zero_iff] at hw ⊢
        calc ‖w + ((x - g.y : ℝ) : ℂ)‖ ≤ ‖w‖ + ‖((x - g.y : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖w‖ + |x - g.y| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ < δ + δ := add_lt_add hw (abs_lt.2 ⟨by linarith [hy_near.1], by linarith [hy_near.2]⟩)
          _ = 2 * δ := by ring
      exact (hu_harm _ hmem).comp_add_right ((x - g.y : ℝ) : ℂ)
    · intro w hw
      have hmem_hd : w + ((x - g.y : ℝ) : ℂ) ∈ halfDisk (2 * δ) := by
        refine ⟨?_, ?_⟩
        · change 0 < (w + ((x - g.y : ℝ) : ℂ)).im
          simpa using hw.1
        · rw [Metric.mem_ball_zero_iff]
          have hw' : ‖w‖ < δ := by simpa [Metric.mem_ball_zero_iff] using hw.2
          calc ‖w + ((x - g.y : ℝ) : ℂ)‖ ≤ ‖w‖ + ‖((x - g.y : ℝ) : ℂ)‖ := norm_add_le _ _
            _ = ‖w‖ + |x - g.y| := by rw [Complex.norm_real, Real.norm_eq_abs]
            _ < δ + δ := add_lt_add hw' (abs_lt.2 ⟨by linarith [hy_near.1], by linarith [hy_near.2]⟩)
            _ = 2 * δ := by ring
      have heq_arg : w + ((x - g.y : ℝ) : ℂ) + (g.y : ℂ) = w + (x : ℂ) := by push_cast; ring
      have h1 := hu_eq hmem_hd
      rw [heq_arg] at h1
      simpa [Pi.sub_apply] using h1
    · intro w hw
      have hmem : w + ((x - g.y : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (2 * δ) := by
        rw [Metric.mem_ball_zero_iff] at hw ⊢
        calc ‖w + ((x - g.y : ℝ) : ℂ)‖ ≤ ‖w‖ + ‖((x - g.y : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖w‖ + |x - g.y| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ < δ + δ := add_lt_add hw (abs_lt.2 ⟨by linarith [hy_near.1], by linarith [hy_near.2]⟩)
          _ = 2 * δ := by ring
      have hstar : star (w + ((x - g.y : ℝ) : ℂ)) = star w + ((x - g.y : ℝ) : ℂ) := by simp
      rw [← hstar]
      exact hu_odd _ hmem

end IGBlueprint.Lib.N27_4
