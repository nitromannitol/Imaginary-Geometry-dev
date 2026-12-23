import IGBlueprint.Lib.N72_8FinWcaCht

/-!
# Node 72.8, `CarryStep`: the field of the frame in the chart

Both fields are fields in the plane of the turns with the values of `-x.2` in the chart `prj`: the field of the frame (`frame_fld`) and the field after the collision (`disk_fld`).
`fld_same`: so they agree, with the angle `ang p s j j` of the frame against the angle `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Wca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1RestartMean (recW continuous_recW)
open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin (Fit hK0 T markedWord)
open IGBlueprint.Lib.N72_4Fin (crc crc_diff crc_H crc_norm dfl aff aff_cont rcd fut)

variable {p : ConeProfile} {z : Rec} {y c : ℂ} {r : ℝ}

/-- The real part of `logRatio`. -/
def lre (z : Rec) (v : ℂ) : ℝ := (logRatio D (radialInv (recW z) z.1) (-(z.1 : ℝ)) v).re

theorem log_prj (hy : y ∈ H) : Real.log ‖prj z y‖ = lre z (cc z y) - 2 * π * y.im := by
  rw [prj_eq hy, norm_mul, Complex.norm_exp, show ‖cc z y‖ = _ from crc_norm _ _, ← Real.exp_add, Real.log_exp]
  unfold lre fullTurn; ring

/-- The correction of both fields over `-x.2`. -/
def bet (p : ConeProfile) (s : Side) (z : Rec) (y : ℂ) : ℝ :=
  chi (dual p.K) * (s.θ + π / 2) - (chi (dual p.K) + p.circular.strength p.K) * tn z y - p.b * (2 * π * y.im) - p.circular.strength p.K * lrz z (cc z y) -
    chi (dual p.K) * ldz z (cc z y) + p.b * lre z (cc z y)

/-- **The field of the frame** in the chart, on the sheet `j`. -/
theorem frame_fld (hp : p.good) {e : N72_2Fin.Frame} (he : e.Good p) {ω : ℂ → ℝ} (hω : ContinuousOn ω (points e.overlap)) (hA : ∀ z ∈ points e.overlap, ArgOf (ω z) z)
    (hread : ∀ h : DiskField, coordField e.overlap (Gc e) e.θ (chi p.K) (e.field h) =
      restrictField e.overlap h + regular e.overlap (fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖))
    (hr : r < 1/2) (hB : ball c r ⊆ H) {j : ℤ} (hS : Sht e.overlap ω c r j z) (s : Side) (x : DiskPair) :
    coordField (win (ball c r)) (Fc e z) (arc e z) (chi (dual p.K)) (shift (out p e x) ((ang p s j j - 0) * chi (dual p.K))) =
      pullAdd (win (ball c r)) (prj z) (bet p s z) (-x.2) := by
  have hK := N72_6Fin.Gen.K_pos hp
  obtain ⟨hG1, hG2, hG3, -⟩ := he.hol
  change DifferentiableOn ℂ (Gc e) _ at hG1
  change InjOn (Gc e) _ at hG2
  have hneg := N47_2FinLaw.conf_neginv
  have hpt : points (win (ball c r)) = ball c r := Rid.ball_pts _ _
  set κ := chi (dual p.K) with hκ
  have hK' : chi p.K = -κ := by rw [hκ, N72_4Fin.chi_neg hK, neg_neg]
  set m : ℂ → ℝ := fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖ with hm
  have hmc : ContinuousOn m (points e.overlap) := (continuousOn_const.mul hω).sub (continuousOn_const.mul
    (continuousOn_id.norm.log fun z hz => norm_ne_zero_iff.2 (hA z hz).1))
  have hOW : e.overlap ≤ dWin := he.sub
  have fd : DifferentiableOn ℂ (Fc e z) (points (win (ball c r))) := by rw [hpt]; exact fc_diff he hS hB
  have fi : InjOn (Fc e z) (points (win (ball c r))) := by rw [hpt]; exact fc_inj he hS hr hB
  have fm : MapsTo (Fc e z) (points (win (ball c r))) (points hWin) := by rw [hpt]; exact fc_maps he hS
  have ac : ContinuousOn (arc e z) (points (win (ball c r))) := by rw [hpt]; exact (fc_lift he hS hB).1
  have pd : DifferentiableOn ℂ (prj z) (points (win (ball c r))) := by rw [hpt]; exact (prj_diff z).mono hB
  have pin : InjOn (prj z) (points (win (ball c r))) := by rw [hpt]; exact prj_inj hr hB
  have pm : MapsTo (prj z) (points (win (ball c r))) (points e.overlap) := by rw [hpt]; exact hS.1
  have cH : ContinuousOn Complex.arg H := N57_2Fin.arg_contH
  have cχ : ContinuousOn (fun z => chi p.K * e.θ z) (points e.overlap) := continuousOn_const.mul hG3
  have mG : MapsTo (Gc e) (points e.overlap) (points hWin) := fun y hy => (gc_mem he hy).1
  -- the field of the frame over the window
  have f1 : pullAdd e.overlap (Gc e) (fun z => chi p.K * e.θ z) (-(e.field x.2)) = restrictField e.overlap (-x.2) + regular e.overlap (fun z => -m z) := by
    rw [N34_5FinDsk.pull_neg hG1 hG2 mG cχ]
    have := hread x.2
    unfold coordField at this
    simp only [neg_mul] at this
    rw [this]
    refine N25_2.fld_ext fun φ => ?_
    have h1 : ∀ h : DiskField, restrictField e.overlap h φ = h (asTest dWin φ) := fun h => N2_3R.restrictField_apply hOW h φ
    show -(restrictField e.overlap x.2 φ + regular e.overlap m φ) = restrictField e.overlap (-x.2) φ + regular e.overlap (fun z => -m z) φ
    rw [h1, h1, N25_2.regular_apply (hmc.locallyIntegrableOn e.overlap.isOpen.measurableSet), N25_2.regular_apply (f := fun z => -m z) (hmc.neg.locallyIntegrableOn e.overlap.isOpen.measurableSet)]
    simp only [neg_mul, integral_neg]
    show _ = -(x.2 _) + _
    ring
  have cb : ContinuousOn (fun z : ℂ => κ * (2 * z.arg - π)) (points hWin) := continuousOn_const.mul ((continuousOn_const.mul cH).sub continuousOn_const)
  have ca : ContinuousOn (fun y => -κ * arc e z y) (points (win (ball c r))) := continuousOn_const.mul ac
  set b1 : ℂ → ℝ := fun y => κ * (2 * (Fc e z y).arg - π) + -κ * arc e z y + κ * e.θ (prj z y) with hb1
  have cb1 : ContinuousOn b1 (points (win (ball c r))) := ((cb.comp fd.continuousOn fm).add ca).add (continuousOn_const.mul (hG3.comp pd.continuousOn pm))
  have f2 : pullAdd (win (ball c r)) (Fc e z) (fun y => -κ * arc e z y) (out p e x) = pullAdd (win (ball c r)) (prj z) (fun y => b1 y + -m (prj z y)) (-x.2) := by
    unfold out centeredOut
    rw [N4_6FieldCompose.pullAdd_comp hneg.hol hneg.inj hneg.maps cb fd fi fm ca, ← N72_4Fin.pull_reg (m := fun z => -m z) hOW pd pin pm cb1 hmc.neg, ← f1,
      N4_6FieldCompose.pullAdd_comp hG1 hG2 mG cχ pd pin pm cb1]
    refine N14_1.pullAdd_congrOn (fun w hw => fc_back e z w) (fun w hw => ?_) _
    simp only [hb1, hK']; ring
  unfold coordField
  rw [N21_2.pullAdd_shift_window fd fi fm ca, f2]
  have cm' : ContinuousOn (fun y => b1 y + -m (prj z y)) (points (win (ball c r))) := cb1.add (hmc.comp pd.continuousOn pm).neg
  have f4 := N21_2Fin.pullAdd_shift pd pin (fun w hw => hOW (pm hw)) cm' 0 (-((ang p s j j - 0) * κ)) (g' := bet p s z) (fun w hw => ?_) (-x.2)
  · rw [zero_sub, neg_neg] at f4
    rw [← f4, N21_2Fin.shift_zero]
  · rw [hpt] at hw
    have h1 := log_prj (z := z) (hB hw)
    have h2 := hS.2 w hw
    have h3 := Lan.ang_val hp s j
    rw [← hκ] at h3
    have h4 : ω (prj z w) = tn z w + lrz z (cc z w) - 2 * π * j := by linarith
    simp only [hb1, hm, bet, arc, h1, h4, ← hκ]
    linear_combination h3

/-- **The field after the collision** in the turns. -/
theorem disk_fld (hp : Fit p) {x : DiskPair} (g : AllGen x.1.W) (s : Side) (hr : r < 1/2) (hB : ball c r ⊆ H)
    (e1 : radialInv (recW z) z.1 = radialInv x.1.W (T p x.1)) (e2 : (z.1 : ℝ) = T p x.1) (e3 : lastW z = x.1.W (T p x.1)) :
    dfl p (x.1.W (T p x.1)) (fut p x).2 s (win (ball c r)) = pullAdd (win (ball c r)) (prj z) (bet p s z) (-x.2) := by
  have hK := hK0 hp
  set t := T p x.1 with ht
  have hpt : points (win (ball c r)) = ball c r := Rid.ball_pts _ _
  have g0 := g.gen0 t
  have q1 : points dWin = D := N33_1Fin.points_dWin
  have qi : InjOn (radialInv x.1.W t) (points dWin) := by rw [q1]; exact g0.2.2.1.injOn
  have qd : DifferentiableOn ℂ (radialInv x.1.W t) (points dWin) := by rw [q1]; exact g0.2.1
  have qm : MapsTo (radialInv x.1.W t) (points dWin) (points dWin) := by
    rw [q1]; intro z hz
    exact RadSew.radialDomain_subset_D (g0.2.2.1.mapsTo hz)
  set S := p.circular.strength p.K with hS
  set lr := logRatio D (radialInv x.1.W t) (-(t : ℝ)) with hlr
  set ld := logDeriv D (radialInv x.1.W t) (-(t : ℝ)) with hld
  set ρ : ℂ → ℝ := fun z => S * (lr z).im - chi p.K * (ld z).im + -p.b * (lr z).re with hρ
  have c1 := (logRatio_radialInv (RadSew.contW g.cont t)).1.continuousOn
  have c2 := (N21_1Pair.radialInv_logDeriv_spec (RadSew.contW g.cont t)).1.continuousOn
  have hρc : ContinuousOn ρ (points dWin) := by
    rw [q1]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c1)).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c2))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn c1))
  have e0 : x.1.rechart S (chi p.K) (-p.b) t x.2 = pullAdd dWin (radialInv x.1.W t) ρ x.2 := rfl
  have ci : InjOn (crc (x.1.W t)) (points (win (ball c r))) := by rw [hpt]; exact Slr.crc_inj_any _ hr
  have cm : MapsTo (crc (x.1.W t)) (points (win (ball c r))) (points dWin) := fun w hw => by rw [hpt] at hw; rw [q1]; exact crc_H (hB hw)
  have a3 : dfl p (x.1.W t) (fut p x).2 s (win (ball c r)) =
      pullAdd (win (ball c r)) (crc (x.1.W t)) (aff p (x.1.W t) s) (pullAdd dWin (radialInv x.1.W t) (fun z => -ρ z) (-x.2)) := by
    rw [← N72_7Fin.Fnr.pa_minus qd qi qm hρc, ← e0]; rfl
  rw [a3, N4_6FieldCompose.pullAdd_comp qd qi qm (a := fun z => -ρ z) hρc.neg (crc_diff _).differentiableOn ci cm (aff_cont p _ s).continuousOn]
  have k0 : ∀ w, cc z w = crc (x.1.W t) w := fun w => by unfold cc; rw [e3]
  refine N14_1.pullAdd_congrOn (fun w hw => ?_) (fun w hw => ?_) _
  · show radialInv x.1.W t _ = prj z w
    unfold prj; rw [e1, k0]
  · have k4 := N72_5Fin.chi_dual' hK
    have k1 : lrz z (cc z w) = (lr (crc (x.1.W t) w)).im := by unfold lrz; rw [e1, e2, k0]
    have k2 : ldz z (cc z w) = (ld (crc (x.1.W t) w)).im := by unfold ldz; rw [e1, e2, k0]
    have k3 : lre z (cc z w) = (lr (crc (x.1.W t) w)).re := by unfold lre; rw [e1, e2, k0]
    have k5 : (((x.1.W t : ℝ) : ℂ) + fullTurn * w).re = x.1.W t + 2 * π * w.re := by unfold fullTurn; simp [Complex.mul_re]
    have k6 : (((x.1.W t : ℝ) : ℂ) + fullTurn * w).im = 2 * π * w.im := by unfold fullTurn; simp [Complex.mul_im]
    unfold bet tn aff
    rw [k1, k2, k3, k5, k6, e3]
    simp only [hρ]
    rw [show chi p.K = -chi (dual p.K) by rw [k4, neg_neg]]
    ring

/-- **The two fields agree in the chart.** -/
theorem fld_same (hp : Fit p) {e : N72_2Fin.Frame} (he : e.Good p) {ω : ℂ → ℝ} (hω : ContinuousOn ω (points e.overlap)) (hA : ∀ z ∈ points e.overlap, ArgOf (ω z) z)
    (hread : ∀ h : DiskField, coordField e.overlap (Gc e) e.θ (chi p.K) (e.field h) =
      restrictField e.overlap h + regular e.overlap (fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖))
    (hr : r < 1/2) (hB : ball c r ⊆ H) {j : ℤ} (hS : Sht e.overlap ω c r j z) (s : Side) {x : DiskPair} (g : AllGen x.1.W)
    (e1 : radialInv (recW z) z.1 = radialInv x.1.W (T p x.1)) (e2 : (z.1 : ℝ) = T p x.1) (e3 : lastW z = x.1.W (T p x.1)) :
    dfl p (x.1.W (T p x.1)) (fut p x).2 s (win (ball c r)) =
      coordField (win (ball c r)) (Fc e z) (arc e z) (chi (dual p.K)) (shift (out p e x) ((ang p s j j - 0) * chi (dual p.K))) := by
  rw [disk_fld hp g s hr hB e1 e2 e3, frame_fld hp.1 he hω hA hread hr hB hS s x]

/-- The record of a sample has the maps of the sample. -/
theorem rcd_maps {x : DiskPair} (hc : Continuous x.1.W) :
    radialInv (recW (rcd p x)) (rcd p x).1 = radialInv x.1.W (T p x.1) ∧ ((rcd p x).1 : ℝ) = T p x.1 ∧ lastW (rcd p x) = x.1.W (T p x.1) := by
  refine ⟨N21_1RestartMean.recInv_record hc _ _, rfl, ?_⟩
  have h1 : Continuous (x.1.past (T p x.1)).1 := hc.comp (continuous_const.min continuous_id)
  have h2 : recW (rcd p x) = (x.1.past (T p x.1)).1 := N21_1Pair.decodeAngle_enc h1
  show recW (rcd p x) (T p x.1) = _
  rw [h2]
  exact congrArg x.1.W (min_self _)

end IGBlueprint.Lib.N72_8Fin.Wca
