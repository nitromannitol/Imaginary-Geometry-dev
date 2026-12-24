import IGBlueprint.Lib.N72_8FinRayDefs
import IGBlueprint.Lib.N72_8FinRidAlo
import IGBlueprint.Lib.N62_8FinDetDsc
import IGBlueprint.Lib.N65_3FinCvm
import IGBlueprint.Lib.N30_1FinKoebeLimit
import IGBlueprint.Lib.N72_4FinCst
import IGBlueprint.Lib.N59_2FinRead
import IGBlueprint.Lib.N72_7FinFnrLap

/-!
# Node 72.8: the receiver of a stage in the plane of the rays of a frame

`rcv`: the chart of the stage goes to the cover, and `tof e` goes on to the plane of the rays. On a small half disc this is a receiver of 62.8 for the field of the frame, with the angle
which is right at the point (`rcv_cont`, `rcv_inj`, `rcv_diff`, `rcv_lift`, `rcv_field`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Lan

open IGBlueprint IGBlueprint.Lib
open Goi (plane corr corr_cont proj_facts)
open IGBlueprint.Lib.N62_8Fin (cap_points coord_cont coord_inj)

variable {p : ConeProfile} {e : N72_2Fin.Frame} {x : DiskPair} {s : Side} {θ : ℝ} {D : Set ℂ} {F : ℂ → ℂ} {α : ℂ → ℝ} {W W' : Window}

/-- **The map `tof e` near a chart** is the inverse of the chart. -/
theorem cht_inv (c : Cht p e x s θ D F α W') : IsOpen (F '' D) ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (F '' D) ∧ (∀ w ∈ F '' D, g w ∈ D ∧ F (g w) = w) ∧
    ∀ w ∈ F '' D, tof e (pt w) = pt (g w) := by
  obtain ⟨g, h1, h2, -⟩ := N30_1FinKoebe.lim_inverse c.opn c.diff c.inj
  refine ⟨QuantumZipper.CA.isOpen_image_of_injOn' c.opn c.diff c.inj, g, h1, h2, fun w hw => ?_⟩
  have h3 := c.sec (g w) (h2 w hw).1
  rwa [(h2 w hw).2] at h3

/-- The receiver in the plane of the rays, with the radius `ρ`. -/
def rcv (R : Receiver) (e : N72_2Fin.Frame) (α : ℂ → ℝ) (ρ : ℝ) : Receiver :=
  ⟨R.center, ρ, R.s, fun q => tof e (R.F q), fun z => R.arg z - α (value (tof e (R.F (pt z))))⟩

variable {R : Receiver} {ρ : ℝ}

theorem rim_mono (h0 : 0 < ρ) (hρ : ρ ≤ R.radius) : (rcv R e α ρ).rim ⊆ R.rim := fun q hq => by
  obtain ⟨z, h1, h2, rfl⟩ := N65_3Fin.rim_pt hq
  exact N62_8Fin.mem_rim (h0.trans_le hρ) h1 (le_trans h2 hρ)

theorem cap_mono (hρ : ρ ≤ R.radius) : (rcv R e α ρ).cap ≤ R.cap := by
  show points _ ⊆ points _
  rw [cap_points, cap_points]
  exact inter_subset_inter_right _ (ball_subset_ball hρ)

theorem cap_up (R : Receiver) : R.cap ≤ hWin := by
  show points _ ⊆ H
  rw [cap_points]; exact inter_subset_left

/-- **Small half discs go into an open set.** -/
theorem rim_small (h0 : 0 < R.radius) (hc : ContinuousOn R.F R.rim) {O : Set Sph} (hO : IsOpen O) (hP : R.F (realPt R.center) ∈ O) :
    ∃ ρ₀ ∈ Ioc 0 R.radius, ∀ ρ ∈ Ioc 0 ρ₀, MapsTo R.F (rcv R e α ρ).rim O := by
  have m0 : realPt R.center ∈ R.rim := N62_8Fin.real_mem_rim ⟨by linarith, by linarith⟩ h0
  have h1 : ∀ᶠ q in 𝓝 (realPt R.center), q ∈ R.rim → R.F q ∈ O := eventually_nhdsWithin_iff.1 ((hc _ m0).eventually (hO.mem_nhds hP))
  rw [realPt, pt, OnePoint.nhds_coe_eq, eventually_map] at h1
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min R.radius (δ / 2), ⟨lt_min h0 (half_pos hδ), min_le_left _ _⟩, fun ρ hρ q hq => ?_⟩
  have h3 := rim_mono hρ.1 (hρ.2.trans (min_le_left _ _)) hq
  obtain ⟨z, -, h4, rfl⟩ := N65_3Fin.rim_pt hq
  refine h2 ?_ h3
  rw [dist_eq_norm]
  exact lt_of_le_of_lt h4 (by linarith [hρ.2, min_le_right R.radius (δ / 2)] : ρ < δ)

section Small

variable (c : Cht p e x s θ D F α W') (h0 : 0 < ρ) (hρ : ρ ≤ R.radius) (hV : MapsTo R.F (rcv R e α ρ).rim (pt '' (F '' D)))
include c hV

theorem rcv_maps : MapsTo (rcv R e α ρ).F (rcv R e α ρ).rim (pt '' D) := fun q hq => by
  obtain ⟨-, g, -, g2, g3⟩ := cht_inv c
  obtain ⟨w, hw, e1⟩ := hV hq
  show tof e (R.F q) ∈ _
  rw [← e1, g3 w hw]
  exact ⟨_, (g2 w hw).1, rfl⟩

theorem rcv_half : MapsTo (rcv R e α ρ).F (rcv R e α ρ).rim (onSphere hWin) := (rcv_maps c hV).mono_right (image_mono c.up)

include h0 hρ

theorem rcv_cont (hc : ContinuousOn R.F R.rim) : ContinuousOn (rcv R e α ρ).F (rcv R e α ρ).rim := by
  obtain ⟨o, g, g1, g2, g3⟩ := cht_inv c
  have h1 : ContinuousOn (tof e) (pt '' (F '' D)) := by
    rintro _ ⟨w, hw, rfl⟩
    have h2 : ContinuousAt (fun q : Sph => tof e q) (pt w) := by
      refine OnePoint.continuousAt_coe.2 ?_
      have h3 : ContinuousAt (fun w => pt (g w)) w := ContinuousAt.comp (OnePoint.continuous_coe.continuousAt) (g1.differentiableAt (o.mem_nhds hw)).continuousAt
      exact h3.congr (by filter_upwards [o.mem_nhds hw] with v hv using (g3 v hv).symm)
    exact h2.continuousWithinAt
  exact h1.comp (hc.mono (rim_mono h0 hρ)) hV

theorem rcv_inj (hi : InjOn R.F R.rim) : InjOn (rcv R e α ρ).F (rcv R e α ρ).rim := by
  obtain ⟨-, g, -, g2, g3⟩ := cht_inv c
  intro q hq q' hq' h
  obtain ⟨w, hw, e1⟩ := hV hq
  obtain ⟨w', hw', e2⟩ := hV hq'
  have h1 : tof e (R.F q) = tof e (R.F q') := h
  rw [← e1, ← e2, g3 w hw, g3 w' hw'] at h1
  have h2 : g w = g w' := OnePoint.coe_injective h1
  have h3 : w = w' := by rw [← (g2 w hw).2, ← (g2 w' hw').2, h2]
  exact hi (rim_mono h0 hρ hq) (rim_mono h0 hρ hq') (by rw [← e1, ← e2, h3])

omit hρ in
/-- The chart of the stage goes through the chart of the frame. -/
theorem rcv_pts {z : ℂ} (hz : z ∈ points (rcv R e α ρ).cap) : localCoord (rcv R e α ρ).F z ∈ D ∧ F (localCoord (rcv R e α ρ).F z) = localCoord R.F z ∧
    localCoord R.F z ∈ F '' D := by
  obtain ⟨-, g, -, g2, g3⟩ := cht_inv c
  have hq : pt z ∈ (rcv R e α ρ).rim := N62_8Fin.cap_rim (d := rcv R e α ρ) h0 hz
  obtain ⟨w, hw, e1⟩ := hV hq
  have e2 : localCoord (rcv R e α ρ).F z = g w := by
    show value (tof e (R.F (pt z))) = g w
    rw [← e1, g3 w hw]; rfl
  have e3 : localCoord R.F z = w := by
    show value (R.F (pt z)) = w
    rw [← e1]; rfl
  rw [e2, e3]
  exact ⟨(g2 w hw).1, (g2 w hw).2, hw⟩

theorem rcv_diff (hd : DifferentiableOn ℂ (localCoord R.F) (points R.cap)) : DifferentiableOn ℂ (localCoord (rcv R e α ρ).F) (points (rcv R e α ρ).cap) := by
  obtain ⟨-, g, g1, g2, -⟩ := cht_inv c
  refine (g1.comp (hd.mono (cap_mono hρ)) fun z hz => (rcv_pts c h0 hV hz).2.2).congr fun z hz => ?_
  obtain ⟨h1, h2, h3⟩ := rcv_pts c h0 hV hz
  exact c.inj h1 (g2 _ h3).1 (h2.trans (g2 _ h3).2.symm)

theorem rcv_lift (hd : DifferentiableOn ℂ (localCoord R.F) (points R.cap)) (hl : Lift (points R.cap) (localCoord R.F) R.arg) :
    Lift (points (rcv R e α ρ).cap) (localCoord (rcv R e α ρ).F) (rcv R e α ρ).arg := by
  have hd' := rcv_diff c h0 hρ hV hd
  have hsub := cap_mono (e := e) (α := α) hρ
  refine ⟨(hl.1.mono hsub).sub (c.lift.1.comp hd'.continuousOn fun z hz => (rcv_pts c h0 hV hz).1), fun z hz => ?_⟩
  obtain ⟨h1, h2, -⟩ := rcv_pts c h0 hV hz
  set j := localCoord (rcv R e α ρ).F with hj
  have dj : DifferentiableAt ℂ j z := hd'.differentiableAt ((rcv R e α ρ).cap.isOpen.mem_nhds hz)
  have dF : DifferentiableAt ℂ F (j z) := c.diff.differentiableAt (c.opn.mem_nhds h1)
  have h3 : deriv (localCoord R.F) z = deriv F (j z) * deriv j z := by
    rw [← deriv_comp z dF dj]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(rcv R e α ρ).cap.isOpen.mem_nhds hz] with v hv using (rcv_pts c h0 hV hv).2.1.symm
  have h4 := hl.2 z (hsub hz)
  rw [h3] at h4
  have h5 : deriv j z ≠ 0 := right_ne_zero_of_mul h4.1
  obtain ⟨n, hn⟩ := N72_4Fin.arg_int h4 (N4_5X.argOf_mul (c.lift.2 _ h1) (N72_7Fin.Fnr.aarg h5))
  have h6 := N59_2Fin.argOf_add_int (N72_7Fin.Fnr.aarg h5) n
  show ArgOf (R.arg z - α (j z)) (deriv j z)
  rwa [hn, show α (j z) + (deriv j z).arg + 2 * π * n - α (j z) = (deriv j z).arg + n * (2 * π) by ring]

/-- **The field of the stage is the field of the frame**, with the angle which is right at the point. -/
theorem rcv_field (hd : DifferentiableOn ℂ (localCoord R.F) (points R.cap)) (hi : InjOn R.F R.rim) (hl : Lift (points R.cap) (localCoord R.F) R.arg) (hW : points W ⊆ H)
    (hp : InjOn (localCoord coneProjection) (points W)) {Y : HeldStage} (hf : R.transports (dual p.K) s.θ (plane p x W) Y) :
    (rcv R e α ρ).transports (dual p.K) θ (out p e x) Y := by
  refine ⟨rcv_half c hV, ?_⟩
  have hd' := rcv_diff c h0 hρ hV hd
  have hl' := rcv_lift c h0 hρ hV hd hl
  have hsub := cap_mono (e := e) (α := α) hρ
  set V := (rcv R e α ρ).cap with hVd
  set f := localCoord R.F with hfd
  set j := localCoord (rcv R e α ρ).F with hj
  have hR0 : 0 < R.radius := h0.trans_le hρ
  have fi : InjOn f (points R.cap) := (coord_inj hf.1 hi).mono (N62_8Fin.cap_rim hR0)
  have fm : MapsTo f (points R.cap) (points W) := fun z hz => N62_8Fin.value_mem hf.1 (N62_8Fin.cap_rim hR0 hz)
  have hpts : points (win D) = D := c.opn.interior_eq
  have ji : InjOn j (points V) := fun z hz z' hz' h => fi (hsub hz) (hsub hz')
    ((rcv_pts c h0 hV hz).2.1.symm.trans ((congrArg F h).trans (rcv_pts c h0 hV hz').2.1))
  have jm : MapsTo j (points V) (points (win D)) := fun z hz => by rw [hpts]; exact (rcv_pts c h0 hV hz).1
  have hle : win D ≤ hWin := by show points (win D) ⊆ points hWin; rw [hpts]; exact c.up
  have jm' : MapsTo j (points V) (points hWin) := fun z hz => hle (jm hz)
  set χ := chi (dual p.K) with hχ
  have ca : ContinuousOn (fun z => -χ * R.arg z) (points R.cap) := continuousOn_const.mul hl.1
  have ca' : ContinuousOn (fun z => -χ * (rcv R e α ρ).arg z) (points V) := continuousOn_const.mul hl'.1
  have fmW : MapsTo f (points V) (points (W ⊓ W')) := fun z hz => ⟨fm (hsub hz), by
    rw [show f z = F (j z) from (rcv_pts c h0 hV hz).2.1.symm]; exact c.maps (rcv_pts c h0 hV hz).1⟩
  -- the two windows of the plane
  have pw : pullAdd V f (fun z => -χ * R.arg z) (plane p x W) = pullAdd V f (fun z => -χ * R.arg z) (plane p x W') := by
    have dv := hd.mono hsub
    have iv := fi.mono hsub
    have cv := ca.mono hsub
    rw [← N25_6Fin.pullAdd_restr dv iv fmW inf_le_left cv (plane p x W), ← N25_6Fin.pullAdd_restr dv iv fmW inf_le_right cv (plane p x W'),
      plane_restrict hW hp inf_le_left, plane_restrict c.half c.proj inf_le_right]
  have e1 : restrictField V Y.h = shift (pullAdd V f (fun z => -χ * R.arg z) (plane p x W)) (s.θ * χ) := by
    rw [← N21_2.restrictField_trans hsub (cap_up R) Y.h, hf.2]
    unfold coordField
    rw [N21_2.restrictField_pullAdd hsub hd fi fm ca, N21_2.pullAdd_shift_window (hd.mono hsub) (fi.mono hsub) (fun z hz => fm (hsub hz)) (ca.mono hsub)]
  have e2 : pullAdd V j (fun z => -χ * (rcv R e α ρ).arg z) (out p e x) = shift (pullAdd V f (fun z => -χ * R.arg z) (plane p x W')) ((s.θ - θ) * χ) := by
    have cα : ContinuousOn (fun z => -χ * α z) (points (win D)) := by rw [hpts]; exact continuousOn_const.mul c.lift.1
    have dF : DifferentiableOn ℂ F (points (win D)) := by rw [hpts]; exact c.diff
    have iF : InjOn F (points (win D)) := by rw [hpts]; exact c.inj
    have mF : MapsTo F (points (win D)) (points W') := by rw [hpts]; exact c.maps
    rw [← N25_6Fin.pullAdd_restr hd' ji jm hle ca' (out p e x), c.fld]
    unfold coordField
    rw [N4_6FieldCompose.pullAdd_comp dF iF mF cα hd' ji jm ca', ← N21_2.pullAdd_shift_window (hd.mono hsub) (fi.mono hsub) (fun z hz => (fmW hz).2) (ca.mono hsub)]
    refine N14_1.pullAdd_congrOn (fun z hz => (rcv_pts c h0 hV hz).2.1) (fun z hz => ?_) _
    show -χ * α (j z) + -χ * (R.arg z - α (j z)) = -χ * R.arg z
    ring
  show restrictField V Y.h = pullAdd V j _ (shift (out p e x) (θ * χ))
  rw [N21_2.pullAdd_shift_window hd' ji jm' ca', e2, e1, pw, N21_2Fin.shift_shift]
  congr 1; ring

end Small

end IGBlueprint.Lib.N72_8Fin.Lan
