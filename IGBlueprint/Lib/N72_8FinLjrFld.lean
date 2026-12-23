import IGBlueprint.Lib.N72_8FinLstInv
import IGBlueprint.Lib.N72_4FinPex

/-!
# Node 72.8, `CutRun`: the field of a probe seen from another point

`rad_near`: the radius of a probe changes little between two points of a cell. `fld_move`: if `g` is the field after the collision near `ζ` and `G` near `q`, then `g`, moved by `q - ζ`,
is `G` in a smaller half disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_4Fin (rad aff aff_cont hb)
open IGBlueprint.Lib.N72_4Fin.Pex (Fc Fc_bank)
open Lst (pfl)

theorem rad_near {n : ℤ} {x y : ℝ} (hx : x ∈ Ioo (n : ℝ) (n + 1)) (hy : y ∈ Ioo (n : ℝ) (n + 1)) : rad y - |x - y| ≤ rad x := by
  have fx : Int.fract x = x - n := Int.fract_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2], n, by ring⟩
  have fy : Int.fract y = y - n := Int.fract_eq_iff.2 ⟨by linarith [hy.1], by linarith [hy.2], n, by ring⟩
  unfold rad
  rw [fx, fy]
  have h1 := neg_abs_le (x - y)
  have h2 := le_abs_self (x - y)
  have h3 := min_le_left (y - n) (1 - (y - n))
  have h4 := min_le_right (y - n) (1 - (y - n))
  have h5 := abs_nonneg (x - y)
  rcases le_total (x - n) (1 - (x - n)) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem rad_4 (q : ℝ) : rad q ≤ 1/4 := by
  unfold rad
  have h1 := min_le_left (Int.fract q) (1 - Int.fract q)
  have h2 := min_le_right (Int.fract q) (1 - Int.fract q)
  linarith

theorem cap_le {r R : ℝ} (h : r ≤ R) : hCap r ≤ hCap R := fun z hz => by
  have h1 : z ∈ points (hCap r) := hz
  show z ∈ points (hCap R)
  rw [N27_1Q3.points_hCap] at h1 ⊢
  exact ⟨h1.1, ball_subset_ball h h1.2⟩

/-- The field of a probe as one pull-back, in a smaller half disc. -/
theorem fld_one (p : ConeProfile) (w : ℝ) (g₀ : DiskField) (s : Side) {z R : ℝ} (h0 : 0 < rad z) (hR : R ≤ rad z) :
    coordField (hCap R) (fun y => y + (z : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p w g₀ s z) =
      pullAdd (hCap R) (Fc w z) (fun y => aff p w s (y + z) + period (dual p.K)) (-g₀) := by
  obtain ⟨-, d1, d2, d3, -⟩ := Fc_bank (w := w) (z := z) h0 (by linarith [rad_4 z])
  rw [← N27_1Q3.points_hCap] at d1 d2 d3
  have ca : ContinuousOn (fun y : ℂ => aff p w s (y + z) + period (dual p.K)) (points (hCap (rad z))) :=
    (((aff_cont p w s).comp (continuous_id.add continuous_const)).add continuous_const).continuousOn
  have hm : MapsTo (fun y : ℂ => y + (z : ℂ)) (points (hCap (rad z))) (points (hb z (rad z))) := fun y hy => by
    rw [N27_1Q3.points_hCap] at hy
    have h2 : 0 < y.im := hy.1
    exact N72_4Fin.mem_hb.2 ⟨by simpa using h2, by rw [add_sub_cancel_right]; exact mem_ball_zero_iff.1 hy.2⟩
  have h1 := congrArg (restrictField (hCap R)) (N72_4Fin.Pex.fld_eq (p := p) (w := w) (z := z) (s := s) h0 (rad_4 z) g₀ (period (dual p.K)))
  rw [N21_2.restrictField_pullAdd (cap_le hR) d1 d2 d3 ca] at h1
  rw [← h1]
  unfold coordField
  rw [N21_2.restrictField_pullAdd (cap_le hR) (by fun_prop) (add_left_injective _).injOn hm (by fun_prop)]
  rfl

/-- **The field near `ζ`, seen from `q`.** -/
theorem fld_move (p : ConeProfile) (w : ℝ) (g₀ : DiskField) (s : Side) {ζ q R r : ℝ} (hR0 : 0 < R) (hR : R ≤ rad ζ) (hr0 : 0 < r) (hr : r ≤ rad q) (hrR : r + |q - ζ| ≤ R) {g G : HField}
    (hg : restrictField (hCap R) g = coordField (hCap R) (fun y => y + (ζ : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p w g₀ s ζ))
    (hG : restrictField (hCap (rad q)) G = coordField (hCap (rad q)) (fun y => y + (q : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p w g₀ s q)) :
    restrictField (hCap r) (moveField hWin ((q - ζ : ℝ) : ℂ) 0 g) = restrictField (hCap r) G := by
  set a : ℂ := ((q - ζ : ℝ) : ℂ) with ha
  have hH : ∀ t : ℝ, hCap t ≤ hWin := fun t => N24_1Fin.hCap_le_hWin t
  have pH : points hWin = H := rfl
  have mH : MapsTo (fun y : ℂ => y + a) (points hWin) (points hWin) := fun y hy => by
    rw [pH] at hy ⊢
    have : 0 < y.im := hy
    show 0 < (y + a).im
    simpa [ha] using this
  have mr : MapsTo (fun y : ℂ => y + a) (points (hCap r)) (points (hCap R)) := fun y hy => by
    rw [N27_1Q3.points_hCap] at hy ⊢
    refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · have : 0 < y.im := hy.1
      show 0 < (y + a).im
      simpa [ha] using this
    · have h1 := mem_ball_zero_iff.1 hy.2
      have h2 : ‖a‖ = |q - ζ| := by rw [ha, Complex.norm_real, Real.norm_eq_abs]
      linarith [norm_add_le y a]
  have di : ∀ S : Set ℂ, DifferentiableOn ℂ (fun y : ℂ => y + a) S := fun S => by fun_prop
  have ii : ∀ S : Set ℂ, InjOn (fun y : ℂ => y + a) S := fun S => (add_left_injective _).injOn
  have h1 : restrictField (hCap r) (moveField hWin a 0 g) = pullAdd (hCap r) (fun y => y + a) (fun _ => 0) (restrictField (hCap R) g) := by
    unfold moveField
    rw [N21_2.restrictField_pullAdd (hH r) (di _) (ii _) mH continuousOn_const]
    have h2 := N14_1.coordField_restrict_ambient (hH R) 0 (di (points (hCap r))) (ii _) mr (a := fun _ => (0 : ℝ)) continuousOn_const g
    unfold coordField at h2
    simpa using h2.symm
  have h0 : 0 < rad ζ := hR0.trans_le hR
  have hq0 : 0 < rad q := hr0.trans_le hr
  obtain ⟨-, d1, d2, d3, -⟩ := Fc_bank (w := w) (z := ζ) hR0 (by linarith [rad_4 ζ])
  rw [← N27_1Q3.points_hCap] at d1 d2 d3
  have ca : ContinuousOn (fun y : ℂ => aff p w s (y + ζ) + period (dual p.K)) (points (hCap R)) :=
    (((aff_cont p w s).comp (continuous_id.add continuous_const)).add continuous_const).continuousOn
  rw [h1, hg, fld_one p w g₀ s h0 hR, N4_6FieldCompose.pullAdd_comp d1 d2 d3 ca (di _) (ii _) mr continuousOn_const]
  have h3 := congrArg (restrictField (hCap r)) hG
  rw [N21_2Fin.restrict_restrict (cap_le hr) (hH _), fld_one p w g₀ s hq0 le_rfl] at h3
  obtain ⟨-, e1, e2, e3, -⟩ := Fc_bank (w := w) (z := q) hq0 (by linarith [rad_4 q])
  rw [← N27_1Q3.points_hCap] at e1 e2 e3
  have cb : ContinuousOn (fun y : ℂ => aff p w s (y + q) + period (dual p.K)) (points (hCap (rad q))) :=
    (((aff_cont p w s).comp (continuous_id.add continuous_const)).add continuous_const).continuousOn
  rw [h3, N21_2.restrictField_pullAdd (cap_le hr) e1 e2 e3 cb]
  have e : ∀ y : ℂ, y + a + (ζ : ℂ) = y + q := fun y => by rw [ha]; push_cast; ring
  refine N14_1.pullAdd_congrOn (fun y _ => ?_) (fun y _ => ?_) _
  · show N72_4Fin.crc w (y + a + ζ) = N72_4Fin.crc w (y + q); rw [e]
  · show aff p w s (y + a + ζ) + period (dual p.K) + 0 = _; rw [e, add_zero]

end IGBlueprint.Lib.N72_8Fin.Ljr
