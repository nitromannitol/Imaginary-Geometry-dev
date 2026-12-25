import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N79_1RingUnique
import MoT.S13C2Def
import MoT.S05M2B

/-!
# 13.C2: the charts of a component from the half-plane and its normalized Riemann map
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint
open MoT.S05M2 (cpt Disky rmap IsNorm)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE (diskChartH diskChartH_zero isConformalBijection_diskChartH isConformalBijection_comp isConformalBijection_const_mul_ball)
open scoped ComplexConjugate ComplexOrder

namespace MoT.S13C2

theorem mob_self (w : ℂ) : mob w w = 0 := by simp [mob]

theorem mob_ne {w v : ℂ} (hw : w ∈ H) (hv : v ∈ H) (h : v ≠ w) : mob w v ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.2 h) fun e => ?_
  have e1 := congrArg Complex.im e
  have h1 : 0 < w.im := hw
  have h2 : 0 < v.im := hv
  simp at e1
  linarith

theorem mob_chart {w y : ℂ} (hw : w ∈ H) (hy : y ∈ ball (0 : ℂ) 1) : mob w (diskChartH w y) = y := by
  have h1 : (1 : ℂ) - y ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h] at hy; simp at hy
  have h2 : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hw)
  have e1 : w = w.re + w.im * Complex.I := (Complex.re_add_im w).symm
  have e2 : conj w = w.re - w.im * Complex.I := by
    apply Complex.ext <;> simp
  have a1 : diskChartH w y - w = 2 * w.im * Complex.I * y / (1 - y) := by
    rw [diskChartH, QuantumZipper.CA.cayleyInv, eq_div_iff h1]
    nth_rewrite 3 [e1]
    field_simp
    ring
  have a2 : diskChartH w y - conj w = 2 * w.im * Complex.I / (1 - y) := by
    rw [diskChartH, QuantumZipper.CA.cayleyInv, eq_div_iff h1, e2]
    field_simp
    ring
  rw [mob, a1, a2, div_div_div_cancel_right₀ h1]
  exact mul_div_cancel_left₀ _ (by simpa using h2)

/-- `mob w` is the inverse of the disk chart. -/
theorem mob_conf {w : ℂ} (hw : w ∈ H) : IsConformalBijection (mob w) H (ball 0 1) ∧
    ∀ v ∈ H, diskChartH w (mob w v) = v := by
  have h := isConformalBijection_diskChartH hw
  have hl : ∀ y ∈ ball (0 : ℂ) 1, mob w (diskChartH w y) = y := fun y hy => mob_chart hw hy
  have hr : ∀ v ∈ H, diskChartH w (mob w v) = v := fun v hv => by
    obtain ⟨y, hy, rfl⟩ := h.2.surjOn hv
    rw [hl y hy]
  refine ⟨⟨fun v hv => ?_, ?_⟩, hr⟩
  · refine (((differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _) fun e => ?_)).differentiableWithinAt
    have e1 := congrArg Complex.im e
    have h1 : 0 < w.im := hw
    have h2 : 0 < v.im := hv
    simp at e1
    linarith
  · refine ⟨fun v hv => ?_, fun v hv v' hv' e => ?_, fun y hy => ⟨_, h.2.mapsTo hy, hl y hy⟩⟩
    · obtain ⟨y, hy, rfl⟩ := h.2.surjOn hv
      rwa [hl y hy]
    · rw [← hr v hv, ← hr v' hv', e]

variable {U : Window} {z : ℂ}

/-- The chart with the data `w`, `ζ` is conformal from the half-plane onto the component of `z`. -/
theorem chart_conf (hU : Disky U z) {w ζ : ℂ} (hw : w ∈ H) (hζ : ‖ζ‖ = 1) :
    IsConformalBijection (fun v => rmap U z (ζ * mob w v)) H (points (cpt U z)) :=
  isConformalBijection_comp (S05M2.rmap_norm hU).1
    (isConformalBijection_comp (isConformalBijection_const_mul_ball hζ) (mob_conf hw).1)

theorem chart_base (hU : Disky U z) (w ζ : ℂ) : rmap U z (ζ * mob w w) = z := by
  rw [mob_self, mul_zero]; exact (S05M2.rmap_norm hU).2.1

/-- A component with a chart from the half-plane has a normalized Riemann map. -/
theorem disky_of_chart {G : ℂ → ℂ} (hG : IsConformalBijection G H (points (cpt U z))) (hz : z ∈ points U)
    (hne : points U ≠ univ) : Disky U z := by
  refine ⟨hz, InteractingSLE.isSimplyConnected_of_isConformalBijection QuantumZipper.isOpen_H hG ?_, fun h => ?_⟩
  · exact InteractingSLE.isSimplyConnected_of_isConformalBijection isOpen_ball
      InteractingSLE.isConformalBijection_cayleyInv
      (InteractingSLE.isSimplyConnected_ball 0 one_pos)
  · exact hne (univ_subset_iff.1 (h ▸ S05M2.cpt_sub U z))

/-- **Every chart from the half-plane has data `w`, `ζ`.** -/
theorem chart_data {G : ℂ → ℂ} (hG : IsConformalBijection G H (points (cpt U z))) (hU : Disky U z) {w : ℂ}
    (hw : w ∈ H) (hGw : G w = z) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ v ∈ H, G v = rmap U z (ζ * mob w v) := by
  set f := G ∘ diskChartH w with hf
  have hfc : IsConformalBijection f (ball 0 1) (points (cpt U z)) :=
    isConformalBijection_comp hG (isConformalBijection_diskChartH hw)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : deriv f 0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hfc.1 hfc.2.injOn h0
  have hn : (‖deriv f 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd)
  set ζ : ℂ := deriv f 0 / ‖deriv f 0‖ with hζ
  have hζ1 : ‖ζ‖ = 1 := by
    rw [hζ, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hd)]
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
  have hζi : ‖ζ⁻¹‖ = 1 := by rw [norm_inv, hζ1, inv_one]
  have hg : IsNorm U z (fun y => f (ζ⁻¹ * y)) := by
    refine ⟨isConformalBijection_comp (g := f) hfc (isConformalBijection_const_mul_ball hζi), ?_, ?_⟩
    · simp [hf, diskChartH_zero, hGw]
    · have h1 : HasDerivAt f (deriv f 0) (ζ⁻¹ * 0) := by
        rw [mul_zero]; exact (hfc.1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
      have h2 : HasDerivAt (fun y => f (ζ⁻¹ * y)) (deriv f 0 * (ζ⁻¹ * 1)) 0 :=
        h1.comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul ζ⁻¹)
      have e : deriv f 0 * (ζ⁻¹ * 1) = (‖deriv f 0‖ : ℂ) := by
        rw [hζ]; field_simp
      rw [h2.deriv, e]
      exact_mod_cast norm_pos_iff.2 hd
  refine ⟨ζ, hζ1, fun v hv => ?_⟩
  have h1 := S05M2.isNorm_eq hU hg (S05M2.rmap_norm hU)
    ((isConformalBijection_const_mul_ball hζ1).2.mapsTo ((mob_conf hw).1.2.mapsTo hv))
  simp only [← mul_assoc, inv_mul_cancel₀ hζ0, one_mul] at h1
  rw [← h1, hf, Function.comp_apply, (mob_conf hw).2 v hv]

/-- The chart determines the rotation. -/
theorem rot_unique (hU : Disky U z) {w ζ ζ' : ℂ} (hw : w ∈ H) (hζ : ‖ζ‖ = 1) (hζ' : ‖ζ'‖ = 1)
    (h : ∀ v ∈ H, rmap U z (ζ * mob w v) = rmap U z (ζ' * mob w v)) : ζ = ζ' := by
  have hv : 2 * w ∈ H := by
    show 0 < (2 * w).im
    have : 0 < w.im := hw
    simp [this]
  have hne : (2 : ℂ) * w ≠ w := fun e => by
    have e1 := congrArg Complex.im e
    have : 0 < w.im := hw
    simp at e1
    linarith
  have m := (mob_conf hw).1.2.mapsTo hv
  exact mul_right_cancel₀ (mob_ne hw hv hne) ((S05M2.rmap_norm hU).1.2.injOn
    ((isConformalBijection_const_mul_ball hζ).2.mapsTo m) ((isConformalBijection_const_mul_ball hζ').2.mapsTo m) (h _ hv))

/-- Components in the plane and on the sphere. -/
theorem comp_sphere (V : Window) (A : Side → Curve) (z : ℂ) :
    onSphere (cpt (gap V A) z) = connectedComponentIn (onSphere V \ ((A .left).trace ∪ (A .right).trace)) (pt z) := by
  have e : onSphere V \ ((A .left).trace ∪ (A .right).trace) = pt '' points (gap V A) := by
    show _ = pt '' (points V ∩ pt ⁻¹' _)
    rw [image_inter_preimage]; rfl
  rw [e]
  exact Lib.HydroTrack.pt_image_connectedComponentIn _ _

end MoT.S13C2
