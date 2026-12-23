import IGBlueprint.Lib.N72_7FinFnrFld
import IGBlueprint.Lib.N72_5FinFeq
import IGBlueprint.Lib.N72_4FinMrgAsm
import IGBlueprint.Lib.N72_8FinGoiSee

/-!
# Node 72.8, `LandStage`: the field of a probe in the plane of the banks

A probe has the field after the collision in turns. `fld_eq`: in the chart `y ↦ Fm (y + z)` this is the field `plane` of the banks, with the angle of the side of the wall, if the
argument of the chart is `tw`. `tw_lift`: `tw` is an argument of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_8Fin.Lst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_diff em_bij)
open IGBlueprint.Lib.N72_4Fin (hb dfl mem_hb crc crc_diff crc_inj_ball crc_H aff aff_cont)
open IGBlueprint.Lib.N72_5Fin (chi_dual')
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Fnr
open Goi (corr plane)
open QuantumZipper (H Hbar)

/-- The argument of the chart of a probe. -/
def tw (W : Angle) (T : ℝ≥0) (z : ℂ) : ℝ := 2 * (Fm W T z).arg + mm W T z - 2 * π

variable {W : Angle} {T : ℝ≥0}

theorem crc_om (z : ℂ) : crc (W T) z = om W T z := by
  unfold crc om cis fullTurn; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem em_ne (g : AllGen W) {z : ℂ} (hz : z ∈ H) : em W T z ≠ 0 := fun e => by
  have h : 0 < (em W T z).im := (N23_1.radialCoverInv_spec g.cont (g.gen0 T)).2.2.2.1 (N72_3Fin.Lap.em_pos.2 hz)
  rw [e] at h; exact lt_irrefl (0 : ℝ) h

theorem fm_H (g : AllGen W) {z : ℂ} (hz : z ∈ H) : Fm W T z ∈ H := by
  have h : 0 < (em W T z).im := (N23_1.radialCoverInv_spec g.cont (g.gen0 T)).2.2.2.1 (N72_3Fin.Lap.em_pos.2 hz)
  show 0 < (Fm W T z).im
  unfold Fm
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h (Complex.normSq_pos.2 (em_ne g hz))

theorem fm_hasDeriv (g : AllGen W) {z : ℂ} (hz : z ∈ H) : HasDerivAt (Fm W T) (Fm W T z * Fm W T z * deriv (em W T) z) z := by
  have h1 := ((em_diff (T := T) g).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
  have h2 := (h1.inv (em_ne g hz)).neg
  have h3 := em_ne (T := T) g hz
  refine HasDerivAt.congr_deriv (f := fun z => -(em W T z)⁻¹) h2 ?_
  unfold Fm; field_simp

theorem fm_diff (g : AllGen W) : DifferentiableOn ℂ (Fm W T) H := fun _ hz => (fm_hasDeriv g hz).differentiableAt.differentiableWithinAt

theorem tw_cont (g : AllGen W) : ContinuousOn (tw W T) H :=
  ((continuousOn_const.mul ((fm_arg_cont g).mono fun _ hz => ⟨le_of_lt hz, em_ne g hz⟩)).add (mm_cont g)).sub continuousOn_const

theorem tw_lift (g : AllGen W) {S : Set ℂ} {z : ℝ} (hS : ∀ y ∈ S, y + (z : ℂ) ∈ H) : Lift S (fun y => Fm W T (y + z)) fun y => tw W T (y + z) := by
  refine ⟨(tw_cont g).comp (by fun_prop) hS, fun y hy => ?_⟩
  have h1 := (fm_hasDeriv (T := T) g (hS y hy)).comp_add_const y (z : ℂ)
  rw [h1.deriv]
  have h2 := aarg (fm_ne (em_ne (T := T) g (hS y hy)))
  have h3 := (N29_1.argOf_add_int_mul (-1)).2 (amul (amul h2 h2) (mm_arg (T := T) g (hS y hy)))
  convert h3 using 1
  unfold tw fullTurn; push_cast; ring

/-- **The field of a probe in the plane of the banks.** -/
theorem fld_eq {p : ConeProfile} (hp : Fit p) {x : DiskPair} (g : AllGen x.1.W) (s : Side) {z R : ℝ} (hR2 : R < 1/2) {B V : Window}
    (hB : points B ⊆ points (hCap R)) (hV : points V ⊆ H) (hVi : InjOn (localCoord coneProjection) (points V))
    (hm : MapsTo (fun y : ℂ => Fm x.1.W T (y + z)) (points B) (points V)) {G : HField}
    (hG : restrictField (hCap R) G = coordField (hCap R) (fun y => y + (z : ℂ)) (fun _ => 0) (chi (dual p.K))
      (shift (dfl p (x.1.W T) (x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) T x.2) s (hb z R)) (period (dual p.K)))) :
    restrictField B G = coordField B (fun y => Fm x.1.W T (y + z)) (fun y => tw x.1.W T (y + z)) (chi (dual p.K)) (shift (plane p x V) (s.θ * chi (dual p.K))) := by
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
  have qH : points (hCap R) ⊆ H := by rw [N27_1Q3.points_hCap]; exact inter_subset_left
  have hBH : ∀ y ∈ points B, y + (z : ℂ) ∈ H := fun y hy => by
    have : 0 < y.im := qH (hB hy)
    show 0 < (y + (z : ℂ)).im
    simpa using this
  have hbm : MapsTo (fun y : ℂ => y + (z : ℂ)) (points (hCap R)) (points (hb z R)) := fun y hy => by
    have h1 := hy
    rw [N27_1Q3.points_hCap] at h1
    have h2 : 0 < y.im := h1.1
    exact mem_hb.2 ⟨by simpa using h2, by rw [add_sub_cancel_right]; exact mem_ball_zero_iff.1 h1.2⟩
  have ti : ∀ S : Set ℂ, InjOn (fun y : ℂ => y + (z : ℂ)) S := fun S => (add_left_injective _).injOn
  have td : ∀ S : Set ℂ, DifferentiableOn ℂ (fun y : ℂ => y + (z : ℂ)) S := fun S => by fun_prop
  have ci : InjOn (crc (x.1.W T)) (points (hb z R)) := (crc_inj_ball _ z).mono fun w hw => by
    rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 hw).2.trans hR2
  have cm : MapsTo (crc (x.1.W T)) (points (hb z R)) (points dWin) := fun w hw => by rw [q1]; exact crc_H (mem_hb.1 hw).1
  -- the probe
  have a1 : restrictField B G = restrictField B (restrictField (hCap R) G) := (N21_2Fin.restrict_restrict hB (by exact qH) G).symm
  rw [a1, hG]
  unfold coordField
  rw [N21_2.restrictField_pullAdd hB (td _) (ti _) hbm (by fun_prop)]
  have a2 := N21_2Fin.pullAdd_shift (td (points B)) (ti (points B)) (hbm.mono_left hB) (g := fun _ => period (dual p.K)) continuousOn_const (period (dual p.K)) (period (dual p.K))
    (g' := fun _ => -chi (dual p.K) * 0) (fun y _ => by simp) (dfl p (x.1.W T) (x.1.rechart S (chi p.K) (-p.b) T x.2) s (hb z R))
  have z0 : ∀ {U : Window} (h : Fld U), shift h 0 = h := fun h => by rw [N21_2Fin.shift_zero]
  rw [sub_self, z0] at a2
  rw [a2]
  have a3 : dfl p (x.1.W T) (x.1.rechart S (chi p.K) (-p.b) T x.2) s (hb z R) = pullAdd (hb z R) (crc (x.1.W T)) (aff p (x.1.W T) s) (pullAdd dWin (radialInv x.1.W T) (fun z => -ρ z) (-x.2)) := by
    rw [← pa_minus qd qi qm hρc, ← e1]; rfl
  rw [a3, N4_6FieldCompose.pullAdd_comp qd qi qm (a := fun z => -ρ z) hρc.neg (crc_diff _).differentiableOn ci cm (aff_cont p _ s).continuousOn,
    N4_6FieldCompose.pullAdd_comp (a := fun w => -ρ (crc (x.1.W T) w) + aff p (x.1.W T) s w) (qd.comp (crc_diff _).differentiableOn cm) (qi.comp ci cm) (qm.comp cm)
      ((hρc.neg.comp (crc_diff _).continuous.continuousOn cm).add (aff_cont p _ s).continuousOn) (td _) (ti _) (hbm.mono_left hB) continuousOn_const]
  -- the banks
  have b1 := Goi.proj_facts hV
  have fd : DifferentiableOn ℂ (fun y : ℂ => Fm x.1.W T (y + z)) (points B) := (fm_diff g).comp (td _) hBH
  have fi : InjOn (fun y : ℂ => Fm x.1.W T (y + z)) (points B) := fun y hy w hw e => by
    have h1 : em x.1.W T (y + z) = em x.1.W T (w + z) := inv_injective (neg_injective e)
    exact ti univ trivial trivial ((em_bij g).injOn (hBH y hy) (hBH w hw) h1)
  have ac : ContinuousOn (fun y : ℂ => -chi (dual p.K) * tw x.1.W T (y + z)) (points B) := continuousOn_const.mul ((tw_cont g).comp (td _).continuousOn hBH)
  have b2 := N21_2Fin.pullAdd_shift fd fi hm (g := fun y => -chi (dual p.K) * tw x.1.W T (y + z) + s.θ * chi (dual p.K)) (ac.add continuousOn_const) (s.θ * chi (dual p.K))
    (s.θ * chi (dual p.K)) (g' := fun y => -chi (dual p.K) * tw x.1.W T (y + z)) (fun y _ => by simp) (plane p x V)
  rw [sub_self, z0] at b2
  rw [b2]
  unfold Goi.plane
  rw [N4_6FieldCompose.pullAdd_comp b1.1 hVi b1.2 ((Goi.corr_cont (p := p)).mono hV) fd fi hm (b := fun y => -chi (dual p.K) * tw x.1.W T (y + z) + s.θ * chi (dual p.K))
    (ac.add continuousOn_const)]
  refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y hy => ?_) _
  · have h := hBH y hy
    show radialInv x.1.W T (crc (x.1.W T) (y + z)) = localCoord coneProjection (Fm x.1.W T (y + z))
    rw [Goi.proj_plane (hV (hm hy)), turn_em g h, crc_om, Complex.exp_add]
    have h2 : Complex.exp (Complex.I * (x.1.W T + 2 * π * (y + z))) = om x.1.W T (y + z) := by
      unfold om cis; rw [← Complex.exp_add]; congr 1; ring
    have hw := om_mem (W := x.1.W) (T := T) h
    have hw0 : om x.1.W T (y + z) ≠ 0 := om_ne _
    have h7 := (lr_spec (T := T) g).2.2 _ hw
    rw [ite_eq_right hw0] at h7
    rw [h2, h7, mul_div_cancel₀ _ hw0]
  · have h := hBH y hy
    have k1 := turn_em (T := T) g h
    have k2 : (coverTurn (Fm x.1.W T (y + z))).im = x.1.W T + 2 * π * (y + z).re + (lr x.1.W T (om x.1.W T (y + z))).im := by
      rw [k1]; simp [Complex.mul_re, Complex.mul_im]
    have k3 : (coverTurn (Fm x.1.W T (y + z))).re = -(2 * π * (y + z).im) + (lr x.1.W T (om x.1.W T (y + z))).re := by
      rw [k1]; simp [Complex.mul_re, Complex.mul_im]
    have k4 := chi_dual' hK
    have k5 : (((x.1.W T : ℝ) : ℂ) + fullTurn * (y + z)).re = x.1.W T + 2 * π * (y + z).re := by unfold fullTurn; simp [Complex.mul_re]
    have k6 : (((x.1.W T : ℝ) : ℂ) + fullTurn * (y + z)).im = 2 * π * (y + z).im := by unfold fullTurn; simp [Complex.mul_im]
    dsimp only [Goi.corr, Function.comp, aff, tw]
    rw [k2, k3, k5, k6, crc_om, hρ]
    unfold mm period
    rw [Complex.sub_im]
    dsimp only
    rw [show chi p.K = -chi (dual p.K) by rw [k4, neg_neg]]
    ring

end IGBlueprint.Lib.N72_8Fin.Lst
