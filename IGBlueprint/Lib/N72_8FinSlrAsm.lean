import IGBlueprint.Lib.N72_8FinSlrFld
import IGBlueprint.Lib.N72_8FinLstBnk
import IGBlueprint.Lib.N72_8FinRidMap
import IGBlueprint.Lib.N72_8FinRraLed
import IGBlueprint.Lib.N72_8FinRidPsh
import IGBlueprint.Lib.N72_7FinFnrBnk

/-!
# Node 72.8, `SlitRun`: the assembly

`wrides_turn`: the clause on the walls does not see a turn of the disk. `wall_cur`: so the walls of the current disk ride. `bank_rides`: the chart `Fm` carries the ride of the wall to a ride
of the bank in the plane of the banks. `slitRun_of`: `SlitRun` from `RideRun` and `WallRide`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Slr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N72_3Fin (Fit Good hK0 T markedLaw markedWord used72)
open IGBlueprint.Lib.N72_3Fin.Lap (em_bij)
open IGBlueprint.Lib.N72_4Fin (one fut Fut crc_inj_ball)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin (Cur seam)
open IGBlueprint.Lib.N72_7Fin.Fnr (Fm emb_val)
open Goi (Rides plane rides_push)
open Lst (bar cst cst_eq cur_of_inv tw fm_diff fm_H tw_lift)

variable {p : ConeProfile} {C : Set Sample}

theorem chi_ne (hp : Fit p) : chi (dual p.K) ≠ 0 := (N27_5Fin.chi_pos (N72_4Fin.flow_dual hp.1.1)).ne'

/-- The chart of the turns is injective on each disc of radius less than `1/2`. -/
theorem crc_inj_any (w : ℝ) {z : ℂ} {r : ℝ} (hr : r < 1/2) : InjOn (N72_4Fin.crc w) (ball z r) := by
  intro a ha b hb hab
  have m : ∀ c ∈ ball z r, c - (z.im : ℂ) * Complex.I ∈ ball ((z.re : ℝ) : ℂ) (1/2) := fun c hc => by
    rw [mem_ball, dist_eq_norm] at hc ⊢
    have e : c - (z.im : ℂ) * Complex.I - (z.re : ℂ) = c - z := by linear_combination -(Complex.re_add_im z)
    rw [e]; exact hc.trans hr
  have hs : ∀ c : ℂ, N72_4Fin.crc w (c - (z.im : ℂ) * Complex.I) = N72_4Fin.crc w c * Complex.exp (fullTurn * z.im) := fun c => by
    unfold N72_4Fin.crc
    rw [← Complex.exp_add]; congr 1
    linear_combination -(fullTurn * (z.im : ℂ)) * Complex.I_sq
  exact sub_left_injective (crc_inj_ball w z.re (m a ha) (m b hb) (by rw [hs, hs, hab]))

section
variable {W : Angle} {T : ℝ≥0}

theorem tw_in (g : AllGen W) {D : Set ℂ} (hD : D ⊆ H) : Lift D (Fm W T) (tw W T) := by
  have h := tw_lift (T := T) g (S := D) (z := 0) fun y hy => by simpa using hD hy
  simpa using h

/-- The projection of the chart. -/
theorem proj_fm (g : AllGen W) {y : ℂ} (h : y ∈ H) : localCoord coneProjection (Fm W T y) = radialInv W T (N72_4Fin.crc (W T) y) := by
  open N72_7Fin.Fnr in
  rw [Goi.proj_plane (fm_H g h), turn_em g h, Lst.crc_om, Complex.exp_add]
  have h2 : Complex.exp (Complex.I * (W T + 2 * π * y)) = N72_7Fin.Fnr.om W T y := by
    unfold N72_7Fin.Fnr.om cis; rw [← Complex.exp_add]; congr 1; ring
  have hw := N72_7Fin.Fnr.om_mem (W := W) (T := T) h
  have hw0 : N72_7Fin.Fnr.om W T y ≠ 0 := N72_7Fin.Fnr.om_ne _
  have h7 := (N72_7Fin.Fnr.lr_spec (T := T) g).2.2 _ hw
  rw [ite_eq_right hw0] at h7
  rw [h2, h7, mul_div_cancel₀ _ hw0]

end

/-- The clause on the walls, for a good driver. -/
def Wq (p : ConeProfile) (C : Set Sample) (W : ℝ≥0 → ℝ) (g : DiskField) : Prop := AllGen W → Tendsto (bar W).tip atTop (𝓝 0) → WRides p C W g

/-- **The clause on the walls does not see a turn.** -/
theorem wrides_turn (hp : Fit p) (θ : ℝ) (W : ℝ≥0 → ℝ) (g : DiskField) (h : Wq p C W g) : Wq p C (fun t => W t + θ) (rot (-θ) (-(cst p * θ)) g) := by
  intro hA hl Y Z q V hR s t ht z hz e
  have e0 : (fun t => -θ + (W t + θ)) = W := funext fun t => by ring
  have hA' : AllGen W := by have := N68_3Fin.allGen_turn hA (-θ); rwa [e0] at this
  have hw := N68_3Fin.rot_whole (N72_3Fin.Roo.whole_of (r := bar fun t => W t + θ) hA hl rfl) hA (-θ)
  have hl' : Tendsto (bar W).tip atTop (𝓝 0) := by
    have h1 := hw.lim
    unfold Radial.tip at h1 ⊢
    rwa [show (N68_3Fin.rot (-θ) (bar fun t => W t + θ)).W = (bar W).W from e0] at h1
  have hR' := N72_3Fin.Roo.root_turn (r := bar W) (s := bar fun t => W t + θ) (b := θ) hA' hl' (funext fun t => add_comm _ _) hR
  obtain ⟨r, hr, h1, θ', h2⟩ := h hA' hl' Y Z q V hR' s t ht z hz e
  refine ⟨r, hr, h1, ?_⟩
  have hi : InjOn (N72_4Fin.crc (W 0)) (points (win (ball z r))) := by
    rw [Rid.ball_pts]; exact crc_inj_any _ hr.2
  refine ⟨θ' + ((chi (dual p.K) + p.circular.strength p.K) * θ + -(cst p * θ)) / chi (dual p.K), ?_⟩
  refine rides_shift (chi_ne hp) ?_
  show Rides C (dual p.K) θ' (shift (N72_4Fin.dfl p (W 0 + θ) _ s _) _) (Z s) t
  rw [dfl_turn p (W 0) θ _ g s (by rw [Rid.ball_pts]; exact h1) hi, N21_2Fin.shift_shift,
    show -(chi (dual p.K) + p.circular.strength p.K) * θ - -(cst p * θ) + ((chi (dual p.K) + p.circular.strength p.K) * θ + -(cst p * θ)) = 0 by ring, N21_2Fin.shift_zero]
  exact h2

/-- **The walls of the current disk ride.** -/
theorem wall_cur (hW : WallRide) (hp : Fit p) (hC : Carrier (dual p.K) C) :
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d, d.record p x → N72_3Fin.Rec4.Rt p d → ∀ (s : Side), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ H, (d.walls s).run t = pt z →
      ∃ r ∈ Ioo (0 : ℝ) (1/2), ball z r ⊆ H ∧ ∃ θ : ℝ, Rides C (dual p.K) θ (N72_4Fin.dfl p (x.1.W (T p x.1)) (fut p x).2 s (win (ball z r))) (d.walls s) t := by
  filter_upwards [cur_of_inv hp (wrides_turn (C := C) hp) (hW p hp C hC), N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)] with x h2 h3 hf d hd hR
  have hg := h3 hf
  have hw := N61_2Fin.whole_rest ⟨hg.sound.life, hg.sound.valid, hg.sound.zero, hg.sound.cont⟩ hg.sound.gen (T p x.1)
  have hF := N72_4Fin.fut_of_record hd hR (u := fut p x) rfl rfl rfl
  have h4 := h2 hf (N28_1Fin.allGen_shift hg.sound.gen (T p x.1)) hw.lim d.future d.walls d.foot d.lastDisk (N72_4Fin.root_u (u := (bar (fut p x).1.W, (fut p x).2)) ⟨hF.recs, hF.W, hF.field, hF.start, hF.finish, hF.sub, hF.path, hF.root⟩)
  have e1 : (fut p x).1.W 0 = x.1.W (T p x.1) := by
    show x.1.W (_ + 0) = _
    rw [add_zero]; rfl
  rwa [e1] at h4

/-- **A bank rides where its wall rides**, in the plane of the banks. -/
theorem bank_rides (hp : Fit p) {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) {s : Side}
    (hW : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ H, (d.walls s).run t = pt z → ∃ r ∈ Ioo (0 : ℝ) (1/2), ball z r ⊆ H ∧
      ∃ θ : ℝ, Rides C (dual p.K) θ (N72_4Fin.dfl p (x.1.W (T p x.1)) (fut p x).2 s (win (ball z r))) (d.walls s) t)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x s).run c = seam d s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) c) (hi : (banks p x s).run t ∈ Inn.ins d) :
    ∃ P ∈ H, (banks p x s).run t = pt P ∧ ∃ (W : Window) (θ : ℝ), points W ⊆ H ∧ P ∈ points W ∧ InjOn (localCoord coneProjection) (points W) ∧
      Rides C (dual p.K) θ (plane p x W) (banks p x s) t := by
  have g := hg.sound.gen
  obtain ⟨φ, f1, f2, f3, f4⟩ := Lst.bank_clock hg hp hs hd hc e
  have hemb : ∀ z ∈ H, d.embed (pt z) = pt (Fm x.1.W (T p x.1) z) := fun z hz => Rra.eq_pt_of_value (fm_H g hz) (emb_val hg hd.rcd (le_of_lt hz))
  -- the point of the wall
  obtain ⟨-, ⟨z, hz, rfl⟩, hz1⟩ := hi
  have ht' : t ∈ Icc 0 c := Ioo_subset_Icc_self ht
  have hcl : ∀ u ∈ Icc (0 : ℝ) 1, (d.walls s).run u ∈ closure half := fun u hu => (hd.root.walls s).2.2.1.trans hd.root.sub ⟨u, hu, rfl⟩
  have hw0 : (d.walls s).run (φ t) = pt z := N72_6Fin.emb_inj hg hd.rcd (hcl _ (Ioo_subset_Icc_self (f3 ht))) (subset_closure ⟨z, hz, rfl⟩) ((f4 t ht').trans hz1.symm)
  obtain ⟨r, hr, hB, θ, hR⟩ := hW (φ t) (f3 ht) z hz hw0
  -- the chart
  set F := Fm x.1.W (T p x.1) with hF
  have fd : DifferentiableOn ℂ F (ball z r) := (fm_diff g).mono hB
  have fi : InjOn F (ball z r) := fun y hy w hw e => (em_bij g).injOn (hB hy) (hB hw) (inv_injective (neg_injective e))
  have hO : IsOpen (F '' ball z r) := N24_3Fin.isOpen_image isOpen_ball fd fi
  have hpV : points (win (F '' ball z r)) = F '' ball z r := hO.interior_eq
  have hVH : points (win (F '' ball z r)) ⊆ H := by rw [hpV]; rintro _ ⟨y, hy, rfl⟩; exact fm_H g (hB hy)
  have ci : InjOn (N72_4Fin.crc (x.1.W (T p x.1))) (points (win (ball z r))) := by rw [Rid.ball_pts]; exact crc_inj_any _ hr.2
  have hproj : ∀ y ∈ ball z r, localCoord coneProjection (F y) = radialInv x.1.W (T p x.1) (N72_4Fin.crc (x.1.W (T p x.1)) y) := fun y hy =>
    proj_fm g (hB hy)
  have hVi : InjOn (localCoord coneProjection) (points (win (F '' ball z r))) := by
    rw [hpV]
    rintro _ ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hproj y hy, hproj w hw] at h
    rw [Rid.ball_pts] at ci
    rw [ci hy hw ((g.gen0 (T p x.1)).2.2.1.injOn (N72_4Fin.crc_H (hB hy)) (N72_4Fin.crc_H (hB hw)) h)]
  have hm : MapsTo F (points (win (ball z r))) (points (win (F '' ball z r))) := by rw [hpV, Rid.ball_pts]; exact mapsTo_image _ _
  refine ⟨F z, fm_H g hz, hz1.symm.trans (hemb z hz), win (F '' ball z r), θ + (s.θ * chi (dual p.K) - period (dual p.K)) / chi (dual p.K), hVH,
    by rw [hpV]; exact mem_image_of_mem _ (mem_ball_self hr.1), hVi, rides_shift (chi_ne hp) ?_⟩
  -- the clocks
  set a := t / 2 with ha
  set b := (t + c) / 2 with hb
  have hab : a < t ∧ t < b ∧ 0 < a ∧ b < c := ⟨by linarith [ht.1], by linarith [ht.2], by linarith [ht.1], by linarith [ht.2]⟩
  have hI : Icc a b ⊆ Icc 0 c := Icc_subset_Icc hab.2.2.1.le hab.2.2.2.le
  have hI' : Icc a b ⊆ Ioo 0 c := fun v hv => ⟨hab.2.2.1.trans_le hv.1, hv.2.trans_lt hab.2.2.2⟩
  have mt : t ∈ Icc a b := ⟨hab.1.le, hab.2.1.le⟩
  have ma : a ∈ Icc a b := ⟨le_rfl, (hab.1.trans hab.2.1).le⟩
  have mb : b ∈ Icc a b := ⟨(hab.1.trans hab.2.1).le, le_rfl⟩
  have la : φ a < φ t := f2 (hI ma) (hI mt) hab.1
  have lb : φ t < φ b := f2 (hI mt) (hI mb) hab.2.1
  obtain ⟨κ, k1, k2, -, k4⟩ := Rid.exists_clock_on (r := φ) (γ := fun u => u) (la.trans lb).le (f1.mono hI) (f2.mono hI).injOn continuousOn_id (injOn_id _)
    (fun u hu => intermediate_value_Icc (hab.1.trans hab.2.1).le (f1.mono hI) hu) rfl
  have hκt : κ (φ t) = t := (f2.mono hI).injOn (k4 _ ⟨la.le, lb.le⟩).1 mt (k4 _ ⟨la.le, lb.le⟩).2
  rw [← hκt]
  refine rides_push (D := ball z r) (F := F) (α := tw x.1.W (T p x.1)) hR isOpen_ball (by rw [Rid.ball_pts]) fd fi (by rw [hpV]; exact mapsTo_image _ _) (tw_in g hB) ?_ (fun w hw => ?_)
    ⟨la, lb⟩ k1 k2.monotoneOn (fun u hu => ?_) fun u hu w hw h => ?_
  · rw [N28_2Fin.restrict_self]
    exact fld_in hp g s (by rw [Rid.ball_pts]; exact hB) ci hVH hVi hm
  · rw [hw0] at hw
    rw [← OnePoint.coe_injective hw]; exact mem_ball_self hr.1
  · have := hI' (k4 u hu).1; exact ⟨this.1, this.2.trans hc.2⟩
  · rw [← f4 _ (hI (k4 u hu).1), (k4 u hu).2, h]; exact hemb w (hB hw)

/-- **`SlitRun` from its two parts.** -/
theorem slitRun_of (h1 : RideRun) (h2 : WallRide) : Inn.SlitRun := by
  intro p hp S hS
  choose C hC hC' using h1 p hp S hS
  have hw : ∀ᵐ x ∂markedLaw p, ∀ s : Side, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d, d.record p x → N72_3Fin.Rec4.Rt p d → ∀ (s' : Side), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ H,
      (d.walls s').run t = pt z → ∃ r ∈ Ioo (0 : ℝ) (1/2), ball z r ⊆ H ∧
        ∃ θ : ℝ, Rides (C s) (dual p.K) θ (N72_4Fin.dfl p (x.1.W (T p x.1)) (fut p x).2 s' (win (ball z r))) (d.walls s') t := by
    have a := wall_cur h2 hp (hC .left)
    have b := wall_cur h2 hp (hC .right)
    filter_upwards [a, b] with x a b s
    cases s
    · exact a
    · exact b
  filter_upwards [hw, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)] with x hx hg hf hs d hd s c hc e t ht hi N hN htN
  obtain ⟨P, hP, e1, W, θ, w1, w2, w3, w4⟩ := bank_rides hp (hg hf) hs hd (hx s hf d hd.rcd hd.root s) hc e ht hi
  obtain ⟨b1, b2⟩ := bank_half hs s
  exact hC' s x _ b1 b2 t ⟨ht.1, ht.2.trans hc.2⟩ P hP e1 W θ w1 w2 w3 w4 N hN htN (Inn.ins d)

end IGBlueprint.Lib.N72_8Fin.Slr
