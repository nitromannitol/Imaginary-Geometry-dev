import IGBlueprint.Lib.N65_1FinArmEvt
import IGBlueprint.Lib.N65_1FinArmRoo
import IGBlueprint.Lib.N65_1FinStp
import IGBlueprint.Lib.N63_6FinIncl
import IGBlueprint.Lib.N63_6FinAft

/-!
# Node 65.1, `ArmStep`: the line of the event is a line of the statement

`Hit.line`: the event of a window at a fusion gives the piece `D` of the line from `ξ`, in the scale `2 q`, and the image of the chord is a piece of it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin (hdat)
open IGBlueprint.Lib.N63_6Fin (Sym lft hd scale_sym lft_cont)

variable {ξ ρ : ℝ} {A : Curve}

theorem hd_scale (hρ : 0 < ρ) {q : ℝ} {z : ℂ} (hz : z ∈ hdat 0 q) : ((ρ⁻¹ : ℝ) : ℂ) * z ∈ hd (ρ⁻¹ * q) := by
  have h2 := hz.2
  rw [ofReal_zero, sub_zero] at h2
  refine ⟨?_, ?_⟩
  · rw [Complex.im_ofReal_mul]; exact mul_nonneg (inv_pos.2 hρ).le hz.1
  · rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 hρ).le]; exact mul_le_mul_of_nonneg_left h2 (inv_pos.2 hρ).le

theorem lft_real_cont {L : ℂ → ℂ} (hL : Continuous L) {S : Set Sph} (hS : S ⊆ {pole}ᶜ) : ContinuousOn (lft L) S := fun _ hp =>
  (OnePoint.continuous_coe.continuousAt.comp (hL.continuousAt.comp (N4_5.continuousAt_value (hS hp)))).continuousWithinAt

/-- The piece in the unit scale. -/
def unitPiece (ρ : ℝ) (A : Curve) : Curve := A.map (lft fun z => ((ρ⁻¹ : ℝ) : ℂ) * z)

theorem unitPiece_trace (hA : A.trace ⊆ {pole}ᶜ) : (unitPiece ρ A).trace = lft (fun z => ((ρ⁻¹ : ℝ) : ℂ) * z) '' A.trace :=
  map_tr _ _ (lft_real_cont (by fun_prop) hA)

theorem unitPiece_map (hρ : 0 < ρ) (hA : A.trace ⊆ {pole}ᶜ) (ξ : ℝ) : (unitPiece ρ A).map (lft fun z => ξ + ρ * z) = A.map (translate ξ) := by
  unfold unitPiece
  rw [N60_4Fin.map_comp (lft_real_cont (by fun_prop) hA) (lft_real_cont (by fun_prop) (by rintro _ ⟨p, -, rfl⟩; exact OnePoint.coe_ne_infty _))]
  refine N60_4Fin.map_congr fun p hp => ?_
  induction p using OnePoint.rec with
  | infty => exact absurd rfl (hA hp)
  | coe z =>
    show pt ((ξ:ℂ) + ρ * (((ρ⁻¹ : ℝ) : ℂ) * z)) = translate ξ (pt z)
    rw [show translate (ξ:ℂ) (pt z) = pt (z + ξ) from rfl]
    congr 1
    rw [ofReal_inv, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hρ.ne')]; ring

theorem unitPiece_back (hρ : 0 < ρ) (hA : A.trace ⊆ {pole}ᶜ) : (unitPiece ρ A).map (lft fun z => (ρ:ℂ) * z) = A := by
  have h := unitPiece_map hρ hA 0
  have e1 : (fun z : ℂ => ((0:ℝ):ℂ) + ρ * z) = fun z => (ρ:ℂ) * z := by funext z; simp
  rw [e1] at h
  rw [h]
  refine N60_4Fin.map_self fun p hp => ?_
  induction p using OnePoint.rec with
  | infty => exact absurd rfl (hA hp)
  | coe z => show pt (z + ((0:ℝ):ℂ)) = pt z; simp

/-- **The line of the event.** -/
theorem Hit.line {d : Fusion} (hk : 0 < dual d.K) {b q e c₀ : ℝ} {U : Set (Word × (Curve × HField))} {Z : Curve} (hq : 0 < q)
    (H : Hit (dual d.K) ((Fusion.side d).sign * (lam (dual d.K) - b)) e q U Z (shift (Fusion.unsigned d) c₀) ξ) :
    ∃ D, Line U d b ξ (2*q) D ∧ Z.subarc (spread ξ (2*q) D) := by
  obtain ⟨β, S, hS, hU, htr, hsub⟩ := H
  have hρ : (0:ℝ) < 2*q := by linarith
  have hA : (β.part 0 S).trace ⊆ {pole}ᶜ := fun p hp => by obtain ⟨z, -, rfl⟩ := htr hp; exact OnePoint.coe_ne_infty _
  refine ⟨unitPiece (2*q) (β.part 0 S), ⟨_, β, _, fun z => ((2*q : ℝ) : ℂ) * z, fun _ => (Real.log (2*q) : ℂ), c₀ + e, 1/2, S, scale_sym hρ, hU,
    ⟨1, one_pos, fun x hx _ => cw_flat hk hx⟩, ?_, ⟨by norm_num, by norm_num⟩, hS, ?_, (N17_2Window.continuous_run _).continuousOn, unitPiece_back hρ hA⟩, ?_⟩
  · have hS1 := scale_sym hρ
    have hcap : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
    have hsubb : points (hCap 1) ⊆ ball (0:ℂ) 1 := fun z hz => (hcap ▸ hz : z ∈ halfDisk 1).2
    have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hCap 1) (f := fun w => w + (ξ:ℂ)) (g := fun z => ((2*q : ℝ) : ℂ) * z) (a := fun _ => 0)
      (b := fun z => -chi (dual d.K) * ((fun _ : ℂ => (Real.log (2*q) : ℂ)) z).im) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h)
      (fun z hz => by show 0 < (z + (ξ:ℂ)).im; rw [add_im, ofReal_im, add_zero]; exact hz) continuousOn_const (by fun_prop) (hS1.inj.mono hsubb)
      (fun z hz => hS1.maps (hcap ▸ hz : z ∈ halfDisk 1)) (by fun_prop) (shift (shift (Fusion.unsigned d) c₀) e)
    unfold coordField moveField
    refine h1.trans ?_
    rw [N63_1Fin.sh_sh]
    congr 1
    · funext z; show ((2*q : ℝ) : ℂ) * z + ξ = ξ + ((2*q : ℝ) : ℂ) * z; ring
    · funext z; simp
  · rw [unitPiece_trace hA]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, rfl⟩ := htr hp
    refine ⟨_, ?_, rfl⟩
    have h1 := hd_scale hρ hz
    have h2 : (2*q)⁻¹ * q = 1/2 := by field_simp
    rwa [h2] at h1
  · unfold spread
    rw [unitPiece_map hρ hA ξ]; exact hsub

end IGBlueprint.Lib.N65_1Fin.ArmS
