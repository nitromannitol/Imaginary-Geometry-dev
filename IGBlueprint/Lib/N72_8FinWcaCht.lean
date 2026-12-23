import IGBlueprint.Lib.N72_8FinWcaMea
import IGBlueprint.Lib.N72_8FinSlrAsm
import IGBlueprint.Lib.N72_8FinLanAng
import IGBlueprint.Lib.N63_7FinDst

/-!
# Node 72.8, `CarryStep`: the chart from the turns of the collision disk to the plane of the rays of a frame

`z` is a record. `prj z` goes from the turns to the disc, `Fc e z` goes on to the plane of the rays of the frame `e`, `arc e z` is its argument. `Gd`: the set of the records for which the
ball `ball c r` goes into the window of the frame, on the sheet `j`; it is measurable (`meas_gd`). For these records `Fc` is a conformal chart into the half-plane (`fc_diff`, `fc_inj`,
`fc_maps`, `fc_lift`). Only the continuity of the driver is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Wca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1RestartMean (recW continuous_recW)
open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.N72_4Fin (crc crc_diff crc_H)

/-- The records have a continuous driver up to their time. -/
theorem cw (z : Rec) : ContinuousOn (fun r : ℝ => recW z r.toNNReal) (Icc 0 (z.1 : ℝ)) := RadSew.contW (continuous_recW z) z.1

/-- The point of the disc in the turns. -/
def cc (z : Rec) (y : ℂ) : ℂ := crc (lastW z) y

/-- From the turns to the disc. -/
def prj (z : Rec) (y : ℂ) : ℂ := radialInv (recW z) z.1 (cc z y)

/-- The turn of the driver and the point. -/
def tn (z : Rec) (y : ℂ) : ℝ := lastW z + 2 * π * y.re

/-- The logarithm of the derivative of the inverse map. -/
def ldz (z : Rec) (v : ℂ) : ℝ := (logDeriv D (radialInv (recW z) z.1) (-(z.1 : ℝ)) v).im

/-- The inverse of the chart of a frame. -/
def Gc (e : N72_2Fin.Frame) : ℂ → ℂ := localCoord (InverseOn e.chart (closure half))

/-- **The chart.** -/
def Fc (e : N72_2Fin.Frame) (z : Rec) (y : ℂ) : ℂ := -(Gc e (prj z y))⁻¹

/-- **The argument of the chart.** -/
def arc (e : N72_2Fin.Frame) (z : Rec) (y : ℂ) : ℝ := e.θ (prj z y) + ldz z (cc z y) + tn z y + π / 2 + 2 * (Fc e z y).arg - 2 * π

variable {z : Rec} {y c : ℂ} {r : ℝ}

theorem cc_eq (z : Rec) (y : ℂ) : cc z y = cis (lastW z) * Complex.exp (2 * π * Complex.I * y) := by
  unfold cc crc cis fullTurn; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cc_mem (hy : y ∈ H) : cc z y ∈ D := crc_H hy

theorem cc_ne (z : Rec) (y : ℂ) : cc z y ≠ 0 := Complex.exp_ne_zero _

theorem cc_arg (z : Rec) (y : ℂ) : ArgOf (tn z y) (cc z y) := by
  have h := N4_5X.argOf_exp (Complex.I * ((lastW z : ℂ) + fullTurn * y))
  have e : (Complex.I * ((lastW z : ℂ) + fullTurn * y)).im = tn z y := by unfold tn fullTurn; simp [Complex.mul_im, Complex.mul_re]
  rw [e] at h; exact h

theorem cc_deriv (z : Rec) (y : ℂ) : HasDerivAt (cc z) (cc z y * (2 * π * Complex.I)) y := by
  have h1 : HasDerivAt (fun y : ℂ => Complex.I * ((lastW z : ℂ) + fullTurn * y)) (2 * π * Complex.I) y := by
    refine (((hasDerivAt_id y).const_mul (fullTurn : ℂ)).const_add (lastW z : ℂ) |>.const_mul Complex.I).congr_deriv ?_
    unfold fullTurn; push_cast; ring
  exact h1.cexp

/-! ### The projection -/

theorem rad_diff (z : Rec) : DifferentiableOn ℂ (radialInv (recW z) z.1) D := radialInv_differentiableOn (cw z)

theorem prj_diff (z : Rec) : DifferentiableOn ℂ (prj z) H := (rad_diff z).comp (crc_diff _).differentiableOn fun _ hy => cc_mem hy

theorem prj_inj (hr : r < 1/2) (hB : ball c r ⊆ H) : InjOn (prj z) (ball c r) := fun _ ha _ hb h =>
  Slr.crc_inj_any _ hr ha hb ((RadGen.bijOn_radialInv (cw z)).injOn (cc_mem (hB ha)) (cc_mem (hB hb)) h)

/-- The value of the projection, by the lifted argument. -/
theorem prj_eq (hy : y ∈ H) : prj z y = cc z y * Complex.exp (logRatio D (radialInv (recW z) z.1) (-(z.1 : ℝ)) (cc z y)) := by
  rw [(logRatio_radialInv (cw z)).2.2 _ (cc_mem hy), ite_eq_right (cc_ne z y)]
  unfold prj; rw [mul_div_cancel₀ _ (cc_ne z y)]

theorem prj_arg (hy : y ∈ H) : ArgOf (tn z y + lrz z (cc z y)) (prj z y) := by
  rw [prj_eq hy]; exact N4_5X.argOf_mul (cc_arg z y) (N4_5X.argOf_exp _)

theorem prj_deriv (hy : y ∈ H) : ArgOf (ldz z (cc z y) + (tn z y + π / 2)) (deriv (prj z) y) := by
  have h1 : HasDerivAt (radialInv (recW z) z.1) (deriv (radialInv (recW z) z.1) (cc z y)) (cc z y) :=
    ((rad_diff z).differentiableAt (isOpen_ball.mem_nhds (cc_mem hy))).hasDerivAt
  have h2 : HasDerivAt (prj z) _ y := h1.comp y (cc_deriv z y)
  rw [h2.deriv, ← (N21_1Pair.radialInv_logDeriv_spec (cw z)).2.2 _ (cc_mem hy)]
  refine N4_5X.argOf_mul (N4_5X.argOf_exp _) (N4_5X.argOf_mul (cc_arg z y) ?_)
  have h3 : ArgOf (π / 2) Complex.I := by
    have := N27_1Fin.argOf_arg Complex.I_ne_zero
    rwa [Complex.arg_I] at this
  refine ⟨mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero, ?_⟩
  have h4 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h4]
  have h5 := h3.2
  rw [Complex.norm_I, Complex.ofReal_one, one_mul] at h5
  rw [← h5]; push_cast; ring

theorem ldz_cont (z : Rec) : ContinuousOn (fun y => ldz z (cc z y)) H :=
  Complex.continuous_im.comp_continuousOn ((N21_1Pair.radialInv_logDeriv_spec (cw z)).1.continuousOn.comp (crc_diff _).continuous.continuousOn fun _ hy => cc_mem hy)

theorem lrz_cont (z : Rec) : ContinuousOn (fun y => lrz z (cc z y)) H :=
  Complex.continuous_im.comp_continuousOn ((logRatio_radialInv (cw z)).1.continuousOn.comp (crc_diff _).continuous.continuousOn fun _ hy => cc_mem hy)

theorem tn_cont (z : Rec) : Continuous (tn z) := by unfold tn; fun_prop

/-! ### The good records -/

/-- A closed part of a window. -/
def Ks (O : Set ℂ) (n : ℕ) : Set ℂ := {w | ∀ u ∉ O, 1 / ((n : ℝ) + 1) ≤ dist w u}

theorem ks_closed (O : Set ℂ) (n : ℕ) : IsClosed (Ks O n) := by
  unfold Ks; simp only [ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

theorem ks_sub (O : Set ℂ) (n : ℕ) : Ks O n ⊆ O := fun w hw => by
  by_contra h
  have h1 := hw w h
  rw [dist_self] at h1
  exact absurd h1 (not_le.2 (by positivity))

/-- **The good records**: the ball goes to a closed part of the window of the frame, on the sheet `j`. -/
def Gd (e : N72_2Fin.Frame) (ω : ℂ → ℝ) (c : ℂ) (r : ℝ) (n : ℕ) (j : ℤ) : Set Rec :=
  {z | (∀ i, TopologicalSpace.denseSeq ℂ i ∈ ball c r → prj z (TopologicalSpace.denseSeq ℂ i) ∈ Ks (points e.overlap) n) ∧
    tn z c + lrz z (cc z c) = (points e.overlap).piecewise ω 0 (prj z c) + 2 * π * j}

theorem meas_cc (y : ℂ) : Measurable fun z => cc z y := by
  have h : Continuous fun w : ℝ => crc w y := by unfold crc; fun_prop
  exact h.measurable.comp meas_last

theorem meas_prj (hy : y ∈ H) : Measurable fun z => prj z y := meas_inv (meas_cc y) fun _ => cc_mem hy

theorem meas_gd {e : N72_2Fin.Frame} {ω : ℂ → ℝ} (hω : ContinuousOn ω (points e.overlap)) (hr : 0 < r) (hB : ball c r ⊆ H) (n : ℕ) (j : ℤ) : MeasurableSet (Gd e ω c r n j) := by
  have hc : c ∈ H := hB (mem_ball_self hr)
  refine MeasurableSet.inter ?_ ?_
  · show MeasurableSet {z : Rec | ∀ i, _ → _}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => meas_prj (hB hi) (ks_closed _ n).measurableSet
  · refine measurableSet_eq_fun ((meas_last.add_const _).add (meas_lr (meas_cc c) fun _ => cc_mem hc)) (Measurable.add_const ?_ _)
    exact (hω.measurable_piecewise continuousOn_const e.overlap.isOpen.measurableSet).comp (meas_prj hc)

/-- The two arguments of the projection on the sheet `j`. -/
def Sht (O : Window) (ω : ℂ → ℝ) (c : ℂ) (r : ℝ) (j : ℤ) (z : Rec) : Prop :=
  MapsTo (prj z) (ball c r) (points O) ∧ ∀ y ∈ ball c r, tn z y + lrz z (cc z y) = ω (prj z y) + 2 * π * j

theorem sht_of_gd {e : N72_2Fin.Frame} {ω : ℂ → ℝ} (hω : ContinuousOn ω (points e.overlap)) (hA : ∀ z ∈ points e.overlap, ArgOf (ω z) z) (hr : 0 < r) (hB : ball c r ⊆ H)
    {n : ℕ} {j : ℤ} (h : z ∈ Gd e ω c r n j) : Sht e.overlap ω c r j z := by
  obtain ⟨h1, h2⟩ := h
  have cp : ContinuousOn (prj z) (ball c r) := (prj_diff z).continuousOn.mono hB
  have hm : MapsTo (prj z) (ball c r) (points e.overlap) := fun y hy => by
    refine ks_sub _ n ?_
    by_contra hn
    have hO : IsOpen (ball c r ∩ prj z ⁻¹' (Ks (points e.overlap) n)ᶜ) := cp.isOpen_inter_preimage isOpen_ball (ks_closed _ n).isOpen_compl
    obtain ⟨_, ⟨a, b⟩, ⟨i, rfl⟩⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ hO ⟨y, hy, hn⟩
    exact b (h1 i a)
  refine ⟨hm, fun y hy => ?_⟩
  have hc := mem_ball_self (x := c) hr
  have cf : ContinuousOn (fun y => tn z y + lrz z (cc z y) - ω (prj z y)) (ball c r) :=
    ((tn_cont z).continuousOn.add ((lrz_cont z).mono hB)).sub (hω.comp cp hm)
  have hk : ∀ y ∈ ball c r, ∃ n : ℤ, tn z y + lrz z (cc z y) - ω (prj z y) = n * (2 * π) := fun y hy => by
    obtain ⟨n, hn⟩ := N72_4Fin.arg_int (prj_arg (hB hy)) (hA _ (hm hy))
    exact ⟨n, by rw [hn]; ring⟩
  have h4 := N63_7Fin.const_of (convex_ball c r).isPreconnected cf (by positivity) hk hy hc
  rw [piecewise_eq_of_mem _ _ _ (hm hc)] at h2
  linarith

/-! ### The chart -/

section
variable {p : ConeProfile} {e : N72_2Fin.Frame} (he : e.Good p) {ω : ℂ → ℝ} {j : ℤ} (hS : Sht e.overlap ω c r j z)
include he

theorem gc_mem {w : ℂ} (hw : w ∈ points e.overlap) : Gc e w ∈ H ∧ InverseOn e.chart (closure half) (pt w) = pt (Gc e w) := by
  obtain ⟨-, -, hwm⟩ := he.window
  obtain ⟨u, hu, e1⟩ := hwm ⟨w, hw, rfl⟩
  have e2 : Gc e w = u := by show value (InverseOn e.chart (closure half) (pt w)) = u; rw [← e1]; rfl
  rw [e2]; exact ⟨hu, e1.symm⟩

include hS

theorem fc_maps : MapsTo (Fc e z) (ball c r) H := fun _ hy => N47_2FinLaw.conf_neginv.maps (gc_mem he (hS.1 hy)).1

omit he hS in
theorem fc_back (e : N72_2Fin.Frame) (z : Rec) (y : ℂ) : -(Fc e z y)⁻¹ = Gc e (prj z y) := by unfold Fc; rw [inv_neg, neg_neg, inv_inv]

theorem fc_diff (hB : ball c r ⊆ H) : DifferentiableOn ℂ (Fc e z) (ball c r) :=
  N47_2FinLaw.conf_neginv.hol.comp (he.hol.1.comp ((prj_diff z).mono hB) hS.1) fun _ hy => (gc_mem he (hS.1 hy)).1

theorem fc_inj (hr : r < 1/2) (hB : ball c r ⊆ H) : InjOn (Fc e z) (ball c r) := fun _ ha _ hb h =>
  prj_inj hr hB ha hb (he.hol.2.1 (hS.1 ha) (hS.1 hb) (N47_2FinLaw.conf_neginv.inj (gc_mem he (hS.1 ha)).1 (gc_mem he (hS.1 hb)).1 h))

theorem fc_lift (hB : ball c r ⊆ H) : Lift (ball c r) (Fc e z) (arc e z) := by
  have cp : ContinuousOn (prj z) (ball c r) := (prj_diff z).continuousOn.mono hB
  refine ⟨((((he.hol.2.2.1.comp cp hS.1).add ((ldz_cont z).mono hB)).add (tn_cont z).continuousOn).add continuousOn_const).add
    (continuousOn_const.mul (N57_2Fin.arg_contH.comp (fc_diff he hS hB).continuousOn (fc_maps he hS))) |>.sub continuousOn_const, fun y hy => ?_⟩
  have hG := (gc_mem he (hS.1 hy)).1
  have dG : HasDerivAt (Gc e) (deriv (Gc e) (prj z y)) (prj z y) := (he.hol.1.differentiableAt (e.overlap.isOpen.mem_nhds (hS.1 hy))).hasDerivAt
  have dp : HasDerivAt (prj z) (deriv (prj z) y) y := (((prj_diff z).mono hB).differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt
  have dN : HasDerivAt N7_1F.J (deriv N7_1F.J (Gc e (prj z y))) (Gc e (prj z y)) := (hasDerivAt_inv (Goi.ne0 hG)).neg.differentiableAt.hasDerivAt
  have h0 := dN.comp y (dG.comp y dp)
  have h1 : HasDerivAt (Fc e z) (deriv N7_1F.J (Gc e (prj z y)) * (deriv (Gc e) (prj z y) * deriv (prj z) y)) y := h0
  rw [h1.deriv]
  have h2 := N4_5X.argOf_mul (N9_5Fin.argOf_J' (Goi.ne0 hG)) (N4_5X.argOf_mul (he.hol.2.2.2 _ (hS.1 hy)) (prj_deriv (z := z) (hB hy)))
  have h3 : (Fc e z y).arg = π - (Gc e (prj z y)).arg := N72_6Fin.Car.arg_ninv hG
  have h4 : arc e z y = -(2 * (Gc e (prj z y)).arg) + (e.θ (prj z y) + (ldz z (cc z y) + (tn z y + π / 2))) := by unfold arc; rw [h3]; ring
  rw [h4]; exact h2

end

end IGBlueprint.Lib.N72_8Fin.Wca
