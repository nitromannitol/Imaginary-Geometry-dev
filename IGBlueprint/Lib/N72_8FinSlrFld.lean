import IGBlueprint.Lib.N72_8FinSlrDefs
import IGBlueprint.Lib.N72_8FinLstFld

/-!
# Node 72.8, `SlitRun`: the fields

`fld_in`: in a window of the open half-plane the field in turns after the collision is the field `plane` of the banks in the chart `Fm`, up to a known constant.
`dfl_turn`: the field in turns after a turn of the disk, on any window. `rides_shift`: a constant of the field goes into the angle of a ride.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_8Fin.Slr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_bij)
open IGBlueprint.Lib.N72_4Fin (dfl crc crc_diff crc_H aff aff_cont cis_crc)
open IGBlueprint.Lib.N72_5Fin (chi_dual')
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Fnr
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open Goi (Rides plane)
open Lst (tw tw_cont fm_diff crc_om)
open QuantumZipper (H Hbar)

variable {T : ℝ≥0}

/-- **The field after the collision in the plane of the banks.** -/
theorem fld_in {p : ConeProfile} (hp : Fit p) {x : DiskPair} (g : AllGen x.1.W) (s : Side) {B V : Window}
    (hBH : points B ⊆ H) (ci : InjOn (crc (x.1.W T)) (points B)) (hV : points V ⊆ H) (hVi : InjOn (localCoord coneProjection) (points V))
    (hm : MapsTo (Fm x.1.W T) (points B) (points V)) :
    dfl p (x.1.W T) (x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) T x.2) s B =
      coordField B (Fm x.1.W T) (tw x.1.W T) (chi (dual p.K)) (shift (plane p x V) (s.θ * chi (dual p.K) - period (dual p.K))) := by
  have hK := hK0 hp
  have g0 := g.gen0 T
  have q1 : points dWin = D := N33_1Fin.points_dWin
  have qi : InjOn (radialInv x.1.W T) (points dWin) := by rw [q1]; exact g0.2.2.1.injOn
  have qd : DifferentiableOn ℂ (radialInv x.1.W T) (points dWin) := by rw [q1]; exact g0.2.1
  have qm : MapsTo (radialInv x.1.W T) (points dWin) (points dWin) := by
    rw [q1]; intro z hz
    exact RadSew.radialDomain_subset_D (g0.2.2.1.mapsTo hz)
  set S := p.circular.strength p.K with hS
  set ρ : ℂ → ℝ := fun z => S * (lr x.1.W T z).im - chi p.K * (ld x.1.W T z).im + -p.b * (lr x.1.W T z).re with hρ
  have c1 := (lr_spec (T := T) g).1.continuousOn
  have c2 := (ld_spec (T := T) g).1.continuousOn
  have hρc : ContinuousOn ρ (points dWin) := by
    rw [q1]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c1)).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c2))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn c1))
  have e1 : x.1.rechart S (chi p.K) (-p.b) T x.2 = pullAdd dWin (radialInv x.1.W T) ρ x.2 := rfl
  have cm : MapsTo (crc (x.1.W T)) (points B) (points dWin) := fun w hw => by rw [q1]; exact crc_H (hBH hw)
  have a3 : dfl p (x.1.W T) (x.1.rechart S (chi p.K) (-p.b) T x.2) s B = pullAdd B (crc (x.1.W T)) (aff p (x.1.W T) s) (pullAdd dWin (radialInv x.1.W T) (fun z => -ρ z) (-x.2)) := by
    rw [← pa_minus qd qi qm hρc, ← e1]; rfl
  rw [a3, N4_6FieldCompose.pullAdd_comp qd qi qm (a := fun z => -ρ z) hρc.neg (crc_diff _).differentiableOn ci cm (aff_cont p _ s).continuousOn]
  have b1 := Goi.proj_facts hV
  have fd : DifferentiableOn ℂ (Fm x.1.W T) (points B) := (fm_diff g).mono hBH
  have fi : InjOn (Fm x.1.W T) (points B) := fun y hy w hw e => (em_bij g).injOn (hBH hy) (hBH hw) (inv_injective (neg_injective e))
  have ac : ContinuousOn (fun y : ℂ => -chi (dual p.K) * tw x.1.W T y) (points B) := continuousOn_const.mul ((tw_cont g).mono hBH)
  have z0 : ∀ {U : Window} (h : Fld U), shift h 0 = h := fun h => by rw [N21_2Fin.shift_zero]
  set κ := s.θ * chi (dual p.K) - period (dual p.K) with hκ
  have b2 := N21_2Fin.pullAdd_shift fd fi hm (g := fun y => -chi (dual p.K) * tw x.1.W T y + κ) (ac.add continuousOn_const) κ κ
    (g' := fun y => -chi (dual p.K) * tw x.1.W T y) (fun y _ => by simp) (plane p x V)
  rw [sub_self, z0] at b2
  unfold coordField
  rw [b2]
  unfold Goi.plane
  rw [N4_6FieldCompose.pullAdd_comp b1.1 hVi b1.2 ((Goi.corr_cont (p := p)).mono hV) fd fi hm (b := fun y => -chi (dual p.K) * tw x.1.W T y + κ) (ac.add continuousOn_const)]
  refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y hy => ?_) _
  · have h := hBH hy
    show radialInv x.1.W T (crc (x.1.W T) y) = localCoord coneProjection (Fm x.1.W T y)
    rw [Goi.proj_plane (hV (hm hy)), turn_em g h, crc_om, Complex.exp_add]
    have h2 : Complex.exp (Complex.I * (x.1.W T + 2 * π * y)) = om x.1.W T y := by
      unfold om cis; rw [← Complex.exp_add]; congr 1; ring
    have hw := om_mem (W := x.1.W) (T := T) h
    have hw0 : om x.1.W T y ≠ 0 := om_ne _
    have h7 := (lr_spec (T := T) g).2.2 _ hw
    rw [ite_eq_right hw0] at h7
    rw [h2, h7, mul_div_cancel₀ _ hw0]
  · have h := hBH hy
    have k1 := turn_em (T := T) g h
    have k2 : (coverTurn (Fm x.1.W T y)).im = x.1.W T + 2 * π * y.re + (lr x.1.W T (om x.1.W T y)).im := by
      rw [k1]; simp [Complex.mul_re, Complex.mul_im]
    have k3 : (coverTurn (Fm x.1.W T y)).re = -(2 * π * y.im) + (lr x.1.W T (om x.1.W T y)).re := by
      rw [k1]; simp [Complex.mul_re, Complex.mul_im]
    have k4 := chi_dual' hK
    have k5 : (((x.1.W T : ℝ) : ℂ) + fullTurn * y).re = x.1.W T + 2 * π * y.re := by unfold fullTurn; simp [Complex.mul_re]
    have k6 : (((x.1.W T : ℝ) : ℂ) + fullTurn * y).im = 2 * π * y.im := by unfold fullTurn; simp [Complex.mul_im]
    dsimp only [Goi.corr, Function.comp, aff, tw]
    rw [k2, k3, k5, k6, crc_om, hρ, hκ]
    unfold mm period
    rw [Complex.sub_im]
    dsimp only
    rw [show chi p.K = -chi (dual p.K) by rw [k4, neg_neg]]
    ring

/-- The field in turns after a turn of the disk (`N72_4Fin.dfl_rot` on any window). -/
theorem dfl_turn (p : ConeProfile) (w θ d : ℝ) (g : DiskField) (s : Side) {B : Window} (hB : points B ⊆ H) (hi : InjOn (crc w) (points B)) :
    dfl p (w + θ) (rot (-θ) d g) s B = shift (dfl p w g s B) (-(chi (dual p.K) + p.circular.strength p.K) * θ - d) := by
  have b := N36_2Fin.Rad.bij_turn (-θ)
  have hi' : InjOn (crc (w + θ)) (points B) := fun z hz z' hz' e => hi hz hz' (by rw [← cis_crc w θ z, ← cis_crc w θ z', e])
  have hm : ∀ w', MapsTo (crc w') (points B) (points dWin) := fun w' z hz => by rw [N46_1Noise.dpts]; exact crc_H (hB hz)
  have hd : ∀ w', DifferentiableOn ℂ (crc w') (points B) := fun w' => (crc_diff w').differentiableOn
  have b1 : DifferentiableOn ℂ (fun z : ℂ => cis (-θ) * z) (points dWin) := by fun_prop
  have b2 : InjOn (fun z : ℂ => cis (-θ) * z) (points dWin) := b.2.injOn
  have b3 : MapsTo (fun z : ℂ => cis (-θ) * z) (points dWin) (points dWin) := b.2.mapsTo
  show pullAdd _ (crc (w + θ)) (aff p (w + θ) s) (-pullAdd dWin (fun z => cis (-θ) * z) (fun _ => d) g) = shift (pullAdd _ (crc w) (aff p w s) (-g)) _
  have e1 : -pullAdd dWin (fun z => cis (-θ) * z) (fun _ => d) g = pullAdd dWin (fun z => cis (-θ) * z) (fun _ => -d) (-g) := by
    rw [N34_5FinDsk.pull_neg b1 b2 b3 continuousOn_const]; simp only [neg_neg]
  rw [e1, N4_6FieldCompose.pullAdd_comp b1 b2 b3 continuousOn_const (hd _) hi' (hm _) (aff_cont p _ s).continuousOn]
  have h := N21_2Fin.pullAdd_shift (hd w) hi (hm w) (aff_cont p w s).continuousOn 0 ((chi (dual p.K) + p.circular.strength p.K) * θ + d)
    (g' := fun z => aff p w s z - ((chi (dual p.K) + p.circular.strength p.K) * θ + d)) (fun z _ => rfl) (-g)
  rw [N25_2Pin.shift_zero] at h
  rw [show -(chi (dual p.K) + p.circular.strength p.K) * θ - d = 0 - ((chi (dual p.K) + p.circular.strength p.K) * θ + d) by ring, ← h]
  refine N21_2Fin.pullAdd_congr_window _ (fun z _ => cis_crc w θ z) fun z _ => ?_
  show -d + aff p (w + θ) s z = _
  unfold aff
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im]
  ring

variable {C : Set Sample} {k θ : ℝ} {W : Window} {g : Fld W} {A : Curve} {t : ℝ}

/-- **A constant of the field goes into the angle.** -/
theorem rides_shift (hk : chi k ≠ 0) {c : ℝ} (h : Rides C k θ (shift g c) A t) : Rides C k (θ + c / chi k) g A t := by
  obtain ⟨v, X, h, φ, a, s₀, ρ, ε, κ, r⟩ := h
  have hp : points (win (ball (X.η s₀.toNNReal) ρ)) = ball (X.η s₀.toNNReal) ρ := isOpen_ball.interior_eq
  refine ⟨v, X, h, φ, a, s₀, ρ, ε, κ, { r with fld := ?_ }⟩
  have hc : ContinuousOn (fun z => -chi k * a z) (points (win (ball (X.η s₀.toNNReal) ρ))) := by rw [hp]; exact continuousOn_const.mul r.lift.1
  have e := N21_2Fin.pullAdd_shift (V := win (ball (X.η s₀.toNNReal) ρ)) (by rw [hp]; exact r.diff) (by rw [hp]; exact r.inj) (by rw [hp]; exact r.maps) hc c 0
    (g' := fun z => -chi k * a z) (fun z _ => by simp) g
  rw [r.fld]
  unfold coordField
  rw [e, N21_2Fin.shift_shift]
  congr 1; field_simp; ring

end IGBlueprint.Lib.N72_8Fin.Slr
