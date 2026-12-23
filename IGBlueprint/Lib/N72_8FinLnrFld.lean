import IGBlueprint.Lib.N72_8FinLnrCht
import IGBlueprint.Lib.N72_8FinLstInv
import IGBlueprint.Lib.N25_6FinRed

/-!
# Node 72.8, `LandRun`: the field of the walk is the passage field up to a constant

`fld_id`: the field `G` of the walk is known through the probe `G₀`: in the chart `cq r` it is the field of the probe, turned by the angle of the side. Then near `0` it is the passage field
in the chart `mp`, plus a constant from full turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_8Fin.Lnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good)
open IGBlueprint.Lib.N72_4Fin (rad fut)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_deriv)
open IGBlueprint.Lib.N72_7Fin.Fnr
open Goi (plane corr corr_cont proj_facts)
open Lst (tw tw_cont fm_H fm_diff pfl rad_lt fld_eq)

variable {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision} {q r : ℝ}

theorem hcap_pts {R : ℝ} {z : ℂ} : z ∈ points (hCap R) ↔ z ∈ H ∧ ‖z‖ < R := by
  rw [N27_1Q3.points_hCap]; exact and_congr Iff.rfl mem_ball_zero_iff

/-- **The passage field on the cap**, for an argument which is changed by a constant. -/
theorem passage_cap (hg : Good p x.1) (hd : d.record p x) (hr : 0 < r) (hr2 : r < 1/2) {a : ℂ → ℝ} (ha : ContinuousOn a H) (c : ℝ) :
    shift (restrictField (hCap (1/4)) (passageField p x (mp d q r) fun z => a z + c)) (c * chi (dual p.K)) =
      pullAdd (hCap (1/4)) (fun z => localCoord coneProjection (Fm x.1.W (T p x.1) (r * mu z + q)))
        (fun z => corr p (Fm x.1.W (T p x.1) (r * mu z + q)) - chi (dual p.K) * a z) (-x.2) := by
  have g := hg.sound.gen
  set F : ℂ → ℂ := fun z => Fm x.1.W (T p x.1) (r * mu z + q) with hF
  have cH : points (hCap (1/4)) ⊆ H := fun z hz => (hcap_pts.1 hz).1
  have hHp : points hWin = H := rfl
  have hle : hCap (1/4) ≤ hWin := by show points (hCap (1/4)) ⊆ points hWin; exact cH
  have Fm1 : MapsTo F H H := fun z hz => fm_H g (mu_H hr hz)
  have Fd : DifferentiableOn ℂ F H := (fm_diff g).comp (fun z hz =>
    (((mu_deriv hz).const_mul (r : ℂ)).add_const (q : ℂ)).differentiableAt.differentiableWithinAt) fun z hz => mu_H hr hz
  obtain ⟨c1, c2⟩ := proj_facts (W := hWin) (by rw [hHp])
  rw [hHp] at c1 c2
  have Pd : DifferentiableOn ℂ (fun z => localCoord coneProjection (F z)) H := c1.comp Fd Fm1
  have Pm : MapsTo (fun z => localCoord coneProjection (F z)) H (points dWin) := fun z hz => c2 (Fm1 hz)
  have Pi : InjOn (fun z => localCoord coneProjection (F z)) H := fun z hz w hw e => by
    have h2 : ∀ v ∈ H, (r * mu v + q : ℂ) ∈ H ∩ ball (q : ℂ) (1/2) := fun v hv => ⟨mu_H hr hv, by rw [mem_ball, dist_eq_norm]; exact (mu_ball hr hv).trans hr2⟩
    have h3 := proj_inj (q := q) (T := T p x.1) g (h2 z hz) (h2 w hw) e
    exact OnePoint.coe_injective (N72_5Fin.mE_inj (N4_5.pt_mem_closure_half (le_of_lt hz)) (N4_5.pt_mem_closure_half (le_of_lt hw))
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_right_cancel h3)))
  have ev : ∀ z ∈ H, localCoord (mp d q r) z = F z := fun z hz => mp_val hg hd hr (le_of_lt hz)
  have fp := (N72_6Fin.Car.chart_facts (mp_facts (q := q) hg hd hr hr2).1 (mp_facts hg hd hr hr2).2.1).1
  have hcF : ContinuousOn (fun z => corr p (F z)) H := corr_cont.comp Fd.continuousOn Fm1
  have hcc : ContinuousOn (fun z => corr p (F z) - chi (dual p.K) * (a z + c)) H := hcF.sub (continuousOn_const.mul (ha.add continuousOn_const))
  have e1 : passageField p x (mp d q r) (fun z => a z + c) =
      pullAdd hWin (fun z => localCoord coneProjection (F z)) (fun z => corr p (F z) - chi (dual p.K) * (a z + c)) (-x.2) := by
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
    · show value (coneProjection (mp d q r (pt z))) = value (coneProjection (pt (F z)))
      rw [fp z hz, ev z hz]
    · dsimp only
      rw [ev z hz]; unfold corr; ring
  rw [e1, N21_2.restrictField_pullAdd hle (by rw [hHp]; exact Pd) (by rw [hHp]; exact Pi) (by rw [hHp]; exact Pm) (by rw [hHp]; exact hcc)]
  have b := N21_2Fin.pullAdd_shift (Pd.mono cH) (Pi.mono cH) (Pm.mono_left cH) (hcc.mono cH) 0 (-(c * chi (dual p.K)))
    (g' := fun z => corr p (F z) - chi (dual p.K) * a z) (fun z _ => by dsimp only; ring) (-x.2)
  rw [N21_2Fin.shift_zero, zero_sub, neg_neg] at b
  exact b.symm

/-- **The field of the walk.** -/
theorem fld_id (hp : Fit p) (hg : Good p x.1) (hd : d.record p x) (s : Side) (hr : 0 < r) (hrq : r < rad q) {G₀ G : HField}
    (h0 : restrictField (hCap (rad q)) G₀ = coordField (hCap (rad q)) (fun y => y + (q : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p (x.1.W (T p x.1)) (fut p x).2 s q))
    (h1 : restrictField (hCap (1/4)) (shift G (s.θ * chi (dual p.K))) = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi (dual p.K)) G₀) (n : ℤ) :
    restrictField (hCap (1/4)) G =
      shift (restrictField (hCap (1/4)) (passageField p x (mp d q r) fun z => am x.1.W (T p x.1) q r z + n * fullTurn)) (n * fullTurn * chi (dual p.K)) := by
  have g := hg.sound.gen
  have hr2 : r < 1/2 := hrq.trans (rad_lt q)
  set X := chi (dual p.K) with hX
  rw [passage_cap hg hd hr hr2 (mp_facts hg hd hr hr2).2.2.2.1]
  have cH : ∀ {R : ℝ}, points (hCap R) ⊆ H := @fun _ z hz => (hcap_pts.1 hz).1
  have hle : hCap (1/4) ≤ hWin := by show points (hCap (1/4)) ⊆ points hWin; exact cH
  -- the half disc of the probe
  have tH : ∀ y ∈ points (hCap r), y + (q : ℂ) ∈ H ∩ ball (q : ℂ) (1/2) := fun y hy => by
    obtain ⟨h2, h3⟩ := hcap_pts.1 hy
    refine ⟨?_, by rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact h3.trans hr2⟩
    have : 0 < y.im := h2
    show 0 < (y + (q : ℂ)).im
    simpa using this
  set E : ℂ → ℂ := fun y => Fm x.1.W (T p x.1) (y + q) with hE
  have Ed : DifferentiableOn ℂ E (points (hCap r)) := (fm_diff g).comp (by fun_prop) fun y hy => (tH y hy).1
  have Ei : InjOn (fun y => localCoord coneProjection (E y)) (points (hCap r)) := fun y hy w hw e =>
    add_right_cancel (proj_inj (q := q) (T := T p x.1) g (tH y hy) (tH w hw) e)
  have Ei' : InjOn E (points (hCap r)) := fun y hy w hw e => Ei hy hw (congrArg _ e)
  set V : Window := win (E '' points (hCap r)) with hV
  have Vp : points V = E '' points (hCap r) := (N24_3Fin.isOpen_image (hCap r).isOpen Ed Ei').interior_eq
  have VH : points V ⊆ H := by rw [Vp]; rintro _ ⟨y, hy, rfl⟩; exact fm_H g (tH y hy).1
  have Vi : InjOn (localCoord coneProjection) (points V) := by
    rw [Vp]; rintro _ ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩ e; rw [Ei hy hw e]
  have Em : MapsTo E (points (hCap r)) (points V) := by rw [Vp]; exact mapsTo_image _ _
  have a1 := fld_eq hp g s (T := T p x.1) (rad_lt q) (B := hCap r) (V := V) (fun y hy => hcap_pts.2 ⟨(hcap_pts.1 hy).1, (hcap_pts.1 hy).2.trans hrq⟩) VH Vi Em (G := G₀) h0
  -- the walk
  have hs := cq_sym hr
  have hb : points (hCap (1/4)) ⊆ ball 0 (1/2) := fun z hz => mem_ball_zero_iff.2 ((hcap_pts.1 hz).2.trans (by norm_num))
  have Cd := hs.diff.mono hb
  have Ci := hs.inj.mono hb
  have Cm : MapsTo (cq r) (points (hCap (1/4))) (points (hCap r)) := fun z hz =>
    hcap_pts.2 ⟨hs.up z (hb hz) (cH hz), cq_norm hr ((hcap_pts.1 hz).2.trans (by norm_num))⟩
  have Cc : ContinuousOn (fun z => -X * (ct r z).im) (points (hCap (1/4))) := continuousOn_const.mul ((ct_lift hr).1.mono hb)
  have Tc : ContinuousOn (fun y : ℂ => -X * tw x.1.W (T p x.1) (y + q)) (points (hCap r)) :=
    continuousOn_const.mul ((tw_cont g).comp (by fun_prop) fun y hy => (tH y hy).1)
  have hle' : hCap r ≤ hWin := by show points (hCap r) ⊆ points hWin; exact cH
  rw [N29_12Fin.restrict_shift hle] at h1
  unfold coordField at h1 a1
  rw [← N25_6Fin.pullAdd_restr Cd Ci Cm hle' Cc G₀, a1, N4_6FieldCompose.pullAdd_comp Ed Ei' Em Tc Cd Ci Cm Cc] at h1
  have Dd := Ed.comp Cd Cm
  have Di := Ei'.comp Ci Cm
  have Dm := Em.comp Cm
  have Dc : ContinuousOn (fun z : ℂ => -X * tw x.1.W (T p x.1) (cq r z + q) + -X * (ct r z).im) (points (hCap (1/4))) := (Tc.comp Cd.continuousOn Cm).add Cc
  have a2 := N21_2Fin.pullAdd_shift Dd Di Dm Dc (s.θ * X) 0 (g' := fun z : ℂ => -X * tw x.1.W (T p x.1) (cq r z + q) + -X * (ct r z).im) (fun z _ => by simp) (plane p x V)
  rw [sub_zero] at a2
  have a3 := h1.trans a2
  have a4 := congrArg (fun h => shift h (-(s.θ * X))) a3
  rw [N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero, N25_2Pin.shift_zero] at a4
  rw [a4]
  have b1 := proj_facts VH
  unfold plane
  rw [N4_6FieldCompose.pullAdd_comp b1.1 Vi b1.2 (corr_cont.mono VH) Dd Di Dm Dc]
  have ec : ∀ z ∈ points (hCap (1/4)), cq r z = r * mu z ∧ (ct r z).im = va z := fun z hz =>
    ⟨cq_mu (le_of_lt (cH hz)) ((hcap_pts.1 hz).2.trans (by norm_num)), ct_va (le_of_lt (cH hz)) ((hcap_pts.1 hz).2.trans (by norm_num))⟩
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
  · show localCoord coneProjection (Fm x.1.W (T p x.1) (cq r z + q)) = _
    rw [(ec z hz).1]
  · dsimp only [Function.comp, am]
    rw [(ec z hz).2, hE]; dsimp only; rw [(ec z hz).1]; ring

end IGBlueprint.Lib.N72_8Fin.Lnr
