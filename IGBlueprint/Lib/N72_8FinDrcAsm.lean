import IGBlueprint.Lib.N72_8FinDrcCha
import IGBlueprint.Lib.N72_8FinDrcPin
import IGBlueprint.Lib.N72_8FinDryFit
import IGBlueprint.Lib.N72_0FinJrm

/-!
# Node 72.8, `PastChart`: the field given the past, and the assembly

`Ps`: the field of a sheet on a disc, as a function of the restarted field, the hull and the driver, up to the period and a countable constant. `one_ac`: the joint law of the past and the field of the
sheet, for one inverse chart. **`pastChart`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Drc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_3Fin.Roo (StripLaw Nr)
open IGBlueprint.Lib.N72_4Fin
open IGBlueprint.Lib.N72_8Fin.Dry

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

variable {p : ConeProfile} {z₀ : ℂ} {r : ℝ} {G E : Set Xs} {f : Xs → ℂ → ℂ} {J : Dsc} {F : Xs → ℂ → ℂ} {A : Xs → ℂ → ℝ}

/-- The chart into the punctured disk, for all values. -/
def Cf (E : Set Xs) (F : Xs → ℂ → ℂ) (y : Xs) (w : ℂ) : ℂ := if y ∈ E then crc y.2 (F y w) else w / 4

/-- The regular part, for all values. -/
def Ch (p : ConeProfile) (E : Set Xs) (F : Xs → ℂ → ℂ) (A : Xs → ℂ → ℝ) (c : ℝ) (y : Xs) (w : ℂ) : ℝ := if y ∈ E then hF p .right y.2 (F y) (A y) c w else 0

/-- The field read in the chart. -/
def Ps (p : ConeProfile) (E : Set Xs) (F : Xs → ℂ → ℂ) (A : Xs → ℂ → ℝ) (c : ℝ) (v : Fld punctured × Xs) : Fld (win uB) :=
  pullAdd (win uB) (Cf E F v.2) (Ch p E F A c v.2) v.1

theorem uB_H' : uB ⊆ H := ball_two_H (by norm_num)

theorem quarter_punc {w : ℂ} (hw : w ∈ uB) : w / 4 ∈ points punctured := by
  rw [N26_4Fin.points_punctured]
  have h1 : ‖w‖ < 4 := by
    have h2 := norm_add_le (w - 2 * Complex.I) (2 * Complex.I)
    rw [sub_add_cancel] at h2
    have h3 : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
    have h4 : ‖w - 2 * Complex.I‖ < 1 := mem_ball_iff_norm.1 hw
    linarith
  refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · rw [norm_div]; norm_num; linarith
  · intro h
    have h0 : w = 0 := by
      have h5 : w / 4 = 0 := h
      simpa using h5
    have h6 : (0 : ℝ) < w.im := uB_H' hw
    rw [h0] at h6; exact lt_irrefl _ h6

section Fam
variable (hI : Inv G z₀ r f J E F A) (hr2 : r < 1/2) (hB : ball z₀ r ⊆ H)
include hI hr2 hB

theorem Cf_ok (y : Xs) : DifferentiableOn ℂ (Cf E F y) uB ∧ InjOn (Cf E F y) uB ∧ MapsTo (Cf E F y) uB (points punctured) := by
  have hVp : points (win (ball z₀ r)) = ball z₀ r := Rid.ball_pts _ _
  by_cases hy : y ∈ E
  · have e : Cf E F y = fun w => crc y.2 (F y w) := funext fun w => ite_eq_left hy
    rw [e]
    exact ⟨(crc_diff y.2).comp_differentiableOn ((hI.diff y hy).mono uB_uC),
      fun v hv w hw h => hI.inj y hy (uB_uC hv) (uB_uC hw) (Slr.crc_inj_any _ hr2 (hI.maps y hy (uB_uC hv)) (hI.maps y hy (uB_uC hw)) h),
      fun w hw => crc_punc (V := win (ball z₀ r)) (by rw [hVp]; exact hB) (by rw [hVp]; exact hI.maps y hy (uB_uC hw))⟩
  · have e : Cf E F y = fun w => w / 4 := funext fun w => ite_eq_right hy
    rw [e]
    exact ⟨by fun_prop, fun v _ w _ h => div_left_injective₀ (by norm_num : (4 : ℂ) ≠ 0) h, fun w hw => quarter_punc hw⟩

omit hr2 hB in
theorem Ch_cont (c : ℝ) (y : Xs) : ContinuousOn (Ch p E F A c y) uB := by
  by_cases hy : y ∈ E
  · have e : Ch p E F A c y = hF p .right y.2 (F y) (A y) c := funext fun w => ite_eq_left hy
    rw [e]; exact (hF_cont (hI.diff y hy).continuousOn (hI.lift y hy).1 c).mono uB_uC
  · have e : Ch p E F A c y = fun _ => 0 := funext fun w => ite_eq_right hy
    rw [e]; exact continuousOn_const

theorem Ps_meas (c : ℝ) : Measurable (Ps p E F A c) := by
  have ce : Continuous fun z : ℝ × ℂ => crc z.1 z.2 := by unfold crc; fun_prop
  have ca : Continuous fun z : ℝ × ℂ => aff p z.1 .right z.2 := by unfold aff; fun_prop
  refine N29_2.measurable_pullAdd_chartFamily (U := punctured) (V := win uB) (Cf E F) (Ch p E F A c) (fun y => by rw [pts_uB]; exact (Cf_ok hI hr2 hB y).1) (fun y => by rw [pts_uB]; exact (Cf_ok hI hr2 hB y).2.1)
    (fun y => by rw [pts_uB]; exact (Cf_ok hI hr2 hB y).2.2) ?_ (fun y => by rw [pts_uB]; exact Ch_cont hI c y) ?_
  · rw [pts_uB]; intro w hw
    exact Measurable.ite hI.meas (ce.measurable.comp (measurable_snd.prodMk (hI.mF w (uB_uC hw)))) measurable_const
  · rw [pts_uB]; intro w hw
    exact Measurable.ite hI.meas (((ca.measurable.comp (measurable_snd.prodMk (hI.mF w (uB_uC hw)))).add measurable_const).add ((hI.mA w (uB_uC hw)).const_mul _)) measurable_const

/-- **The field read in the chart does not see the choice of the representative**, modulo the period. -/
theorem Ps_red (hR : 0 < (srcP p).r) {R : ℝ} (hRr : R = (srcP p).r) {y : Xs} (hy : y ∈ E) (c : ℝ) {m : ModField punctured R} {g : DiskField}
    (hg : reduceField R (restrictField punctured g) = m) :
    pn p (Ps p E F A c (-m.rep, y)) = pn p (pullAdd (win uB) (fun w => crc y.2 (F y w)) (hF p .right y.2 (F y) (A y) c) (-g)) := by
  subst hRr
  obtain ⟨o1, o2, o3⟩ := Cf_ok hI hr2 hB y
  have o4 := Ch_cont (p := p) hI c y
  rw [← pts_uB] at o1 o2 o3 o4
  have e1 : Cf E F y = fun w => crc y.2 (F y w) := funext fun w => ite_eq_left hy
  have e2 : Ch p E F A c y = hF p .right y.2 (F y) (A y) c := funext fun w => ite_eq_left hy
  have hrep : reduceField (srcP p).r (restrictField punctured g) = reduceField (srcP p).r m.rep := hg.trans (N25_2Pin.rep_spec Fact.out hR m).1.symm
  obtain ⟨k, hk⟩ := N25_2Pin.reduce_eq_iff.1 hrep
  have e3 : -m.rep = shift (restrictField punctured (-g)) (((-k : ℤ) : ℝ) * (srcP p).r) := by
    rw [hk, N72_0Fin.Ltc.restrict_neg N21_2Fin.punctured_le]
    refine N25_2.fld_ext fun φ => ?_
    show -(shift (restrictField punctured g) _ φ) = shift (-restrictField punctured g) _ φ
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]
    show _ = -(restrictField punctured g φ) + _
    push_cast; ring
  unfold Ps
  show pn p (pullAdd (win uB) (Cf E F y) (Ch p E F A c y) (-m.rep)) = _
  rw [e3, N21_2.pullAdd_shift_window o1 o2 o3 o4]
  refine (N25_2Pin.pin_turns_shift uB_ne hR _ _).trans ?_
  rw [N25_6Fin.pullAdd_restr o1 o2 o3 N21_2Fin.punctured_le o4, e1, e2]
  rfl

/-- **The joint law of the past and the field of the sheet**, for one inverse chart. -/
theorem one_ac (hS : StripLaw) (hp : Fit p) (hpl : ∀ᵐ x ∂wpField (srcP p).r, ∀ u t, AtTurn p x u t → ro p x ∈ E → ∀ w ∈ uB, pl p x u t (F (ro p x) w) = J.to w) (hr : 0 < r) :
    ((wpField (srcP p).r).restrict (ro p ⁻¹' E)).map (fun x => (ro p x, sfl p J x)) ≪ ((wpField (srcP p).r).map (ro p)).prod ((wpField (srcP p).r).map (sfl p J)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := src_facts hp
  obtain ⟨hq, hav, hrr⟩ := ext_facts hp
  have hpr := N42_4Fin.prob_wp h4
  have hR : 0 < (srcP p).r := N21_2.seed_r_pos h4.2.2.1
  have hbv : (N63_3Fin.two 0 0).valid := N63_3Fin.two_valid _ _
  have mρ := ro_meas hS hp
  obtain ⟨mS, -⟩ := sheetAc p hp J hI.ok _ hbv
  have mpn : Measurable (pn p) := N25_2Pin.measurable_pin_turns uB_ne hR
  have mk : Measurable fun z : Fld (win uB) => ⌊z (unitTest (win uB)) / (srcP p).r⌋ := ((N25_2.measurable_eval _).div_const _).floor
  refine joint_pin mρ mS mpn mk (σ := fun n z => shift z (n * (srcP p).r)) (fun n => N25_2.measurable_add_fld _) (fun z => ?_) hI.meas ?_
  · show shift ((Gauge.turns (srcP p).r).pin z) _ = z
    rw [N25_2Pin.pin_turns uB_ne hR]
    unfold N25_2Pin.canon
    rw [N25_2Pin.shift_shift]
    push_cast
    rw [neg_mul, neg_add_cancel, N25_2Pin.shift_zero]
  -- modulo the period
  set l := ((wpField (srcP p).r).map (sfl p J)).map (pn p) with hl
  have p1 : IsProbabilityMeasure ((wpField (srcP p).r).map (sfl p J)) := (Measure.isProbabilityMeasure_map_iff mS).2 inferInstance
  have p2 : IsProbabilityMeasure l := (Measure.isProbabilityMeasure_map_iff mpn.aemeasurable).2 inferInstance
  have nE : NullMeasurableSet (ro p ⁻¹' E) (wpField (srcP p).r) := mρ.nullMeasurableSet_preimage hI.meas
  have mj : AEMeasurable (fun x => (ro p x, pn p (sfl p J x))) ((wpField (srcP p).r).restrict (ro p ⁻¹' E)) := (mρ.prodMk (mpn.comp_aemeasurable mS)).restrict
  refine Measure.AbsolutelyContinuous.mk fun C hC h0 => ?_
  rw [Measure.map_apply_of_aemeasurable mj hC, Measure.restrict_apply₀' nE]
  have hC0 : ∀ᵐ x ∂wpField (srcP p).r, l (Prod.mk (ro p x) ⁻¹' C) = 0 := ae_of_ae_map mρ (Measure.measure_ae_null_of_prod_null h0)
  let cn : ℤ → ℝ := fun n => n * period (dual p.K) - chi (dual p.K) * (Side.right.θ + π)
  have mneg : Measurable fun v : Fld punctured => -v := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  have mrep : Measurable (ModField.rep (U := punctured) (r := (xs p).r)) := N21_2Fin.measurable_rep (hrr ▸ hR)
  have mT : ∀ n, Measurable fun z : Xs × Radial × ModField punctured (xs p).r => pn p (Ps p E F A (cn n) (-z.2.2.rep, z.1)) := fun n =>
    mpn.comp ((Ps_meas hI hr2 hB (cn n)).comp ((mneg.comp (mrep.comp measurable_snd.snd)).prodMk measurable_fst))
  have key : ∀ n : ℤ, ∀ᵐ x ∂entrance (xs p), l (Prod.mk (hb (x.1.record (xs p).ρ (ft x.1))) ⁻¹' C) = 0 →
      (hb (x.1.record (xs p).ρ (ft x.1)), rst x (ft x.1)) ∈ {z : Xs × Radial × ModField punctured (xs p).r | z.1 ∈ E → (z.1, pn p (Ps p E F A (cn n) (-z.2.2.rep, z.1))) ∉ C} := fun n => by
    refine cond_ft hq hav ?_ (A := fun y => l (Prod.mk y ⁻¹' C) = 0) fun y hy => ?_
    · have h6 : MeasurableSet {z : Xs × Radial × ModField punctured (xs p).r | z.1 ∈ E ∧ (z.1, pn p (Ps p E F A (cn n) (-z.2.2.rep, z.1))) ∈ C} :=
        (measurable_fst hI.meas).inter ((measurable_fst.prodMk (mT n)) hC)
      convert h6.compl using 1
      ext z; simp only [mem_ofPred_eq, mem_compl_iff, not_and]
    by_cases hyE : y ∈ E
    swap
    · exact ae_of_all _ fun u h => absurd h hyE
    have hle := (tw_legal hq y.2).1
    have hsnd : (diskK (xs p).q (xs p).b (xs p).C (tw (xs p) y.2)).map Prod.snd = gffLaw dWin ((tw (xs p) y.2).harmonic (xs p).q (xs p).C) :=
      ((RepDisk.diskKernels_diskK (q := (xs p).q) (b := (xs p).b) (C := (xs p).C) hq.1).2 _ hle).1.2
    have ac := ((fib_ac (p := p) (s := .right) (θ := y.2) hr2 hB (hI.diff y hyE) (hI.inj y hyE) (hI.maps y hyE) (hI.lift y hyE) (cn n) hbv
      (m := (tw (xs p) y.2).harmonic (xs p).q (xs p).C) (by rw [N40_2Rep.points_dWin]; exact N21_1.harmonic_harmonic _ _ _)).map mpn).trans (pin_ac hp hI.ok hbv)
    have h7 := ac hy
    have d1 : DifferentiableOn ℂ (fun w => crc y.2 (F y w)) (points (win uB)) := by rw [pts_uB]; exact (crc_diff y.2).comp_differentiableOn ((hI.diff y hyE).mono uB_uC)
    have d2 : InjOn (fun w => crc y.2 (F y w)) (points (win uB)) := by
      rw [pts_uB]; exact fun v hv w hw h => hI.inj y hyE (uB_uC hv) (uB_uC hw) (Slr.crc_inj_any _ hr2 (hI.maps y hyE (uB_uC hv)) (hI.maps y hyE (uB_uC hw)) h)
    have d3 : MapsTo (fun w => crc y.2 (F y w)) (points (win uB)) (points dWin) := by
      rw [pts_uB, N46_1Noise.dpts]; exact fun w hw => crc_H (hB (hI.maps y hyE (uB_uC hw)))
    have d4 : ContinuousOn (hF p .right y.2 (F y) (A y) (cn n)) (points (win uB)) := by
      rw [pts_uB]; exact (hF_cont (hI.diff y hyE).continuousOn (hI.lift y hyE).1 _).mono uB_uC
    have mP : Measurable fun g : DiskField => pullAdd (win uB) (fun w => crc y.2 (F y w)) (hF p .right y.2 (F y) (A y) (cn n)) (-g) :=
      (N25_6Fin.measurable_pull d1 d2 d3 d4).comp N72_0Fin.Ltc.meas_neg
    rw [← hsnd, Measure.map_map mpn mP, Measure.map_map (mpn.comp mP) measurable_snd, Measure.map_apply ((mpn.comp mP).comp measurable_snd) (measurable_prodMk_left hC)] at h7
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h7] with u hu _ hin
    refine hu ?_
    show (y, pn p (pullAdd (win uB) (fun w => crc y.2 (F y w)) (hF p .right y.2 (F y) (A y) (cn n)) (-u.2))) ∈ C
    rw [← Ps_red hI hr2 hB hR hrr hyE (cn n) (m := reduceField (xs p).r (restrictField punctured u.2)) rfl]
    exact hin
  have key' := ae_all_iff.2 fun n => ae_pull hS hp (key n)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [key', hC0, ae_tn hS hp, ae_pull hS hp (ae_ext hq hav), ae_pull hS hp (ae_nr hp), fieldFit hS p hp, hpl] with x k1 k2 k3 k4 k5 k6 k7 hx
  obtain ⟨hxC, hxE⟩ := hx
  have hxE' : ro p x ∈ E := hxE
  obtain ⟨g, hg⟩ := k4
  have a : AtTurn p x ((ry p x).inward (ft (ry p x)), g) (ft (ry p x)) := ⟨k3.spec.1, k3.spec.2.1, k3.spec.2.2, rfl, hg, k5⟩
  have lB : Lift uB (F (ro p x)) (A (ro p x)) := ⟨(hI.lift _ hxE').1.mono uB_uC, fun w hw => (hI.lift _ hxE').2 w (uB_uC hw)⟩
  have dB := (hI.diff _ hxE').mono uB_uC
  have iB := (hI.inj _ hxE').mono uB_uC
  have tB : MapsTo (F (ro p x)) uB (ball z₀ r) := fun w hw => hI.maps _ hxE' (uB_uC hw)
  obtain ⟨m, n, e⟩ := k6 _ _ a .right J hI.ok z₀ r hr hr2 hB (F (ro p x)) (A (ro p x)) dB iB tB lB (k7 _ _ a hxE')
  rw [k3.start a] at e
  have e1 : lat p m n - chi (dual p.K) * (Side.right.θ + π) = cn n + ((-m : ℤ) : ℝ) * (srcP p).r := by
    show -m * p.r + n * period (dual p.K) - _ = n * period (dual p.K) - chi (dual p.K) * (Side.right.θ + π) + _
    rw [h5]; push_cast; ring
  have hVp : points (win (ball z₀ r)) = ball z₀ r := Rid.ball_pts _ _
  have e2 : pn p (sfl p J x) = pn p (Ps p E F A (cn n) (-(rst (ry p x, yo p x) (ft (ry p x))).2.rep, ro p x)) := by
    rw [Ps_red hI hr2 hB hR hrr hxE' (cn n) hg, e, e1, ← N25_2Pin.shift_shift, ← fib_form hr2 hB dB iB tB lB]
    unfold coordField
    rw [N21_2.pullAdd_shift_window (by rw [pts_uB]; exact dB) (by rw [pts_uB]; exact iB) (by rw [pts_uB, hVp]; exact tB) (by rw [pts_uB]; exact continuousOn_const.mul lB.1)]
    exact N25_2Pin.pin_turns_shift uB_ne hR _ _
  have h8 : (ro p x, pn p (sfl p J x)) ∈ C := hxC
  rw [e2] at h8
  exact k1 n k2 hxE' h8

end Fam

/-- **`PastChart`.** -/
theorem pastChart (hS : StripLaw) : PastChart := by
  intro p hp z₀ r hr hr2 hB
  have hB' : ball z₀ r ⊆ H := ball_subset_closedBall.trans hB
  obtain ⟨G, mG, hG, aG⟩ := exists_goodset hS hp
  obtain ⟨J, E, F, A, hI, hc⟩ := exists_inv mG (z₀ := z₀) (r := r) (f := cx) (fun w _ => cx_meas w) (fun y hy => cx_diff (hG y hy) hB') (fun y hy => cx_inj (hG y hy) hB' hr2)
    (fun y hy w hw => cx_ne (hG y hy) hB' hw)
  have hpl : ∀ᵐ x ∂wpField (srcP p).r, ∀ u t, AtTurn p x u t → ∀ n, ro p x ∈ E n → ∀ w ∈ uB, pl p x u t (F n (ro p x) w) = (J n).to w := by
    filter_upwards [ae_tn hS hp] with x hx u t a n hn w hw
    rw [pl_cx hx a (hB' ((hI n).maps _ hn (uB_uC hw)))]
    exact (hI n).right _ hn w (uB_uC hw)
  refine ⟨Xs, inferInstance, ro p, J, E, F, A, ro_meas hS hp, fun n => ⟨(hI n).ok, (hI n).meas, fun w hw => (hI n).mF w (uB_uC hw), fun y hy => ⟨((hI n).diff y hy).mono uB_uC,
    ((hI n).inj y hy).mono uB_uC, fun w hw => (hI n).maps y hy (uB_uC hw), ((hI n).lift y hy).1.mono uB_uC, fun w hw => ((hI n).lift y hy).2 w (uB_uC hw)⟩,
    one_ac (hI n) hr2 hB' hS hp (hpl.mono fun x hx u t a => hx u t a n) hr⟩, ?_⟩
  filter_upwards [hpl, aG] with x h1 h2 u t a
  exact ⟨h1 u t a, fun w hw => hc _ h2 w hw⟩

end IGBlueprint.Lib.N72_8Fin.Drc
