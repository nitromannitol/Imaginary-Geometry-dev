import IGBlueprint.Lib.N62_6FinExt
import IGBlueprint.Lib.N62_6FinCrn
import IGBlueprint.Lib.N62_6FinRcb
import IGBlueprint.Lib.N62_6FinRcw

/-!
# Node 62.6: the frame at the western corner

`west_field`: the field at the western corner, read with this corner at infinity. `frame_west`: the frame of the sampled field. `wall_west`: the bank of the stem in it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_1Fin (points_hv hv_le)
open IGBlueprint.Lib.N62_7Fin (Slit dropped)
open IGBlueprint.Lib.N62_2Fin (Hyd)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ : ℝ} {d : Steps} {z : ℂ}

/-- The outside of a disk. -/
def outer (R : ℝ) : Set ℂ := {z | R < ‖z‖}

theorem outer_open (R : ℝ) : IsOpen (outer R) := isOpen_lt continuous_const continuous_norm

/-- **The field at the corner, with the corner at infinity.** -/
theorem west_field {R R' c : ℝ} (hR : 0 < R) (hR' : 1 / R ≤ R') {g V : HField} (h : restrictField (capW R) g = restrictField (capW R) (moveField hWin (c:ℂ) 0 V)) :
    restrictField (win (H ∩ outer R')) (invM k g) = pullAdd (win (H ∩ outer R')) (fun z => (c:ℂ) - z⁻¹) (fun v => -chi k * (-2 * v.arg)) V := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := conf_inv
  have hR0 : 0 < R' := lt_of_lt_of_le (by positivity) hR'
  have hp : points (win (H ∩ outer R')) = H ∩ outer R' := points_hv (outer_open R')
  have hs : points (win (H ∩ outer R')) ⊆ H := by rw [hp]; exact inter_subset_left
  have hle : win (H ∩ outer R') ≤ hWin := hs
  have hta : ContinuousOn (fun z : ℂ => -chi k * (-2 * z.arg)) H := continuousOn_const.mul (continuousOn_const.mul fun z hz =>
    (Complex.continuousAt_arg (.inr (ne_of_gt (show 0 < z.im from hz)))).continuousWithinAt)
  have hin : MapsTo (fun z : ℂ => -z⁻¹) (points (win (H ∩ outer R'))) (points (capW R)) := fun z hz => by
    rw [hp] at hz
    rw [capW_pts]
    refine ⟨h3 hz.1, ?_⟩
    have h4 : R' < ‖z‖ := hz.2
    rw [mem_ball_zero_iff, norm_neg, norm_inv]
    calc ‖z‖⁻¹ < R'⁻¹ := inv_strictAnti₀ hR0 h4
      _ ≤ (1 / R)⁻¹ := inv_anti₀ (by positivity) hR'
      _ = R := by rw [one_div, inv_inv]
  have hmv : MapsTo (fun w : ℂ => w + (c:ℂ)) (points hWin) (points hWin) := fun w hw => (N27_3K4.add_mem c).2 hw
  unfold invM
  rw [N27_5FinHR.restrict_pull (U := hWin) (B := hWin) hle h1 h2 h3 hta,
    N37_4Fin.pull_restrict (h1.mono hs) (h2.mono hs) (hta.mono hs) (capW_le R) hin, h,
    ← N37_4Fin.pull_restrict (h1.mono hs) (h2.mono hs) (hta.mono hs) (capW_le R) hin]
  unfold moveField
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (by fun_prop) (fun _ _ _ _ e => add_right_cancel e) hmv continuousOn_const
    (h1.mono hs) (h2.mono hs) (h3.mono_left hs) (hta.mono hs)]
  exact N4_6FieldRead.pullAdd_congr_on _ (fun z _ => by show -z⁻¹ + (c:ℂ) = _; ring) fun z _ => by simp

/-- The sphere map of the frame. -/
def westΨ (a : Arrival) : SphereMap := fun q => a.stem.hydroChart (pt ((a.port .left : ℂ) - (value q)⁻¹))

variable {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField} {Φ : Curve × ℂ → ℂ} {h g : HField} {i : Idx} {R' : ℝ}

/-- **The frame.** -/
theorem frame_west (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) (hl : Loc d Φ p x .left i (ρ h))
    (hg : restrictField (capW (i.2.2.2/2)) g = cFld k θ p .left (i.2.2.2/2) (ρ h, Z h)) (hR' : 2 / (i.2.2.2 : ℝ) ≤ R') :
    let a : Arrival := ⟨k,θ,d,z,h⟩
    Frame k (westΨ a) (hf a.stem ∘ fun z => (a.port .left : ℂ) - z⁻¹) (fun z => a.stem.hydroArg ((a.port .left : ℂ) - z⁻¹) + -2 * z.arg) (outer R') .right (invM k g) h ∧
      0 < R' ∧ 1 / R' ≤ a.seam - a.port .left := by
  intro a
  have S : Slit a.stem z a.x a.port a.seam := (hR.known h hh).slit
  have hH : Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2 := hR.hyd h hh
  have hpos : (0:ℝ) < i.2.2.2 := hl.pos
  have hse : a.seam = (ρ h).2.2 := congrArg (fun r : Rec => r.2.2) (hR.record h hh)
  have hc : a.port .left = p .left (ρ h) := hR.port h hh .left
  have hw : (i.2.2.2 : ℝ) < a.seam - a.port .left := by have := hl.wall; rw [hse, hc]; simpa [Side.sign] using this
  have hR0 : 0 < R' := lt_of_lt_of_le (by positivity) hR'
  have h1R : 1 / R' ≤ a.seam - a.port .left := by
    have : 1 / R' ≤ 1 / (2 / (i.2.2.2 : ℝ)) := one_div_le_one_div_of_le (by positivity) hR'
    rw [one_div_div] at this; linarith
  refine ⟨?_, hR0, h1R⟩
  have hs : slitG a = shift (Z h) (-(θ * chi k)) := by rw [slitG, hR.unz h hh]
  refine frame_of (a := a) hH S (into_west hR0 h1R) (fun t ht => .inl ht) (fun t ht => ⟨ht.1, ht.2.trans S.mid.2⟩) ⟨.right, .right, fun t ht h0 => ?_⟩
    (fun z _ _ => rfl) ?_
  · have ht' : t < a.seam := by
      rcases ht with h1 | h1
      · exact (show t < a.port .left from h1).trans S.mid.1
      · exact h1.2
    rcases h0 with ⟨h1, -⟩ | h1
    · rw [uIcc_of_le S.mid.2.le] at h1; exact absurd h1.1 (not_le.2 ht')
    · rw [show t = a.port .right from h1] at ht'; exact absurd ht' (not_lt.2 S.mid.2.le)
  · refine west_field (R := i.2.2.2/2) (by linarith) (by rwa [one_div_div]) ?_
    rw [hg, hs]
    show restrictField _ (shift (moveField hWin (p .left (ρ h) : ℂ) 0 (Z h)) _) = _
    congr 1
    unfold moveField
    rw [hc, N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (g := fun _ => 0) (g' := fun _ => 0) (by fun_prop) (fun _ _ _ _ e => add_right_cancel e)
      (fun w hw => (N27_3K4.add_mem _).2 hw) continuousOn_const (-(θ * chi k)) 0 (fun _ _ => by simp), sub_zero]

/-- **The bank of the stem in the frame.** -/
theorem wall_west {k' θ' : ℝ} (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) (hR0 : 0 < R') (h1R : 1 / R' ≤ (⟨k,θ,d,z,h⟩ : Arrival).seam - (⟨k,θ,d,z,h⟩ : Arrival).port .left)
    (hi : InjOn (westΨ ⟨k,θ,d,z,h⟩) (shut (outer R'))) {y : ℝ} (hy : (y:ℂ) ∈ outer R') (hy0 : y < 0) :
    let P := Passage.ray hWin z (halfRay k θ d z h) k' θ'
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ u ∈ P.I, ∃ v ∈ P.I, u < v ∧ Icc u v ⊆ P.I ∧ InjOn P.pos (Icc u v) ∧
      Curve.ofFun (fun s : ℝ => westΨ ⟨k,θ,d,z,h⟩ (realPt (y + δ - 2 * δ * s))) = P.piece u v := by
  set a : Arrival := ⟨k,θ,d,z,h⟩ with ha
  have S : Slit a.stem z a.x a.port a.seam := (hR.known h hh).slit
  have hH : Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2 := hR.hyd h hh
  have hy1 : R' < -y := by
    have h2 : R' < ‖(y:ℂ)‖ := hy
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hy0] at h2
  refine west_bank (Ψ := westΨ a) hH (S.bank .left) hR0 h1R (fun u _ => ?_) (fun u hu v hv e => ?_) hy1
  · show a.stem.hydroChart (pt ((a.port .left : ℂ) - ((u:ℂ))⁻¹)) = a.stem.hydroChart (pt ((a.port .left - u⁻¹ : ℝ) : ℂ))
    push_cast; rfl
  · have hm : ∀ u ∈ Iio (-R'), realPt u ∈ shut (outer R') := fun u hu => by
      have h1 : u < -R' := hu
      refine ⟨(u:ℂ), ⟨(Complex.ofReal_im u).ge, ?_⟩, rfl⟩
      show R' < ‖(u:ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    exact Complex.ofReal_injective (OnePoint.coe_injective (hi (hm u hu) (hm v hv) e))

end IGBlueprint.Lib.N62_6Fin
