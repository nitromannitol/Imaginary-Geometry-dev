import IGBlueprint.Lib.N64_1FinTrn
import IGBlueprint.Lib.N60_2FinLift
import IGBlueprint.Lib.N60_3FinPer
import IGBlueprint.Lib.N61_2FinNst

/-!
# Node 64.1: the birth visits and the perimeter in the cover (`MinusStep`, `LapStep`)

`log_congr`: two logarithms along one curve of the parent half-plane have the same total change. The perimeter has the logarithm
`I * F_T (W_T + χ t)`, where `χ` runs once over a full turn, down for the right side and up for the left side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run toH continuous_toH norm_tip tip_zero)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec radialCoverTip_zero radialInv_circle_mem_frontier)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)
open IGBlueprint.Lib.N59_2Fin (wc wc_pole wc_pt continuousAt_wc continuous_run)
open IGBlueprint.Lib.N62_7Fin (up up_inj up_ne exists_clocked map_ofFun ofFun_congr ofFun_run)
open IGBlueprint.Lib.N60_2Fin (cover_up up_wc lift_congr gam toH_inj mem0 mem1 cis_ne contOn_up contOn_base lift_eq)
open IGBlueprint.Lib.N47_2Fin (arcF arc_def)
open IGBlueprint.Lib.N60_3Fin (per yy per_in per_zero per_one perimeter_eq ang_mem)

/-! ### The birth visits -/

theorem minusStep : MinusStep := by
  intro d hu hR h0 hT hone
  have hA : AllGen (Fusion.r d).W := hR.gen
  have hL0 : radialCoverTip (Fusion.r d).W 0 = (2 * d.u.arg : ℝ) := by
    rw [radialCoverTip_zero hA.cont (hA.gen0 0), h0]
  have hT' : (0 : ℝ) < Fusion.time d := hT
  set E : ℝ → ℂ := fun s => Complex.I * (radialCoverTip (Fusion.r d).W ((Fusion.time d : ℝ) * s).toNNReal - radialCoverTip (Fusion.r d).W 0) with hEdef
  have hE : ContinuousOn E (Icc 0 1) := (continuous_const.mul (((continuous_coverTip hA).comp
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))).sub continuous_const)).continuousOn
  have hE0 : E 0 = 0 := by simp [hEdef]
  have hexp : ∀ s, cis (2 * d.u.arg) * Complex.exp (E s) = gam d s := fun s => by
    show _ = radialTip (Fusion.r d).W _
    rw [← exp_path hA, ← cis_I, ← Complex.exp_add, hEdef]
    congr 1
    simp only [hL0]; ring
  have harc : (Fusion.r d).arc (Fusion.time d) = Curve.ofFun fun s => pt (cis (2 * d.u.arg) * Complex.exp (E s)) := by
    rw [arc_def]
    exact ofFun_congr (contOn_base hE) fun s hs => by rw [hexp s]; rfl
  have hold : old d = Curve.ofFun fun s => up (E s) := lift_eq hE hE0 (harc ▸ hone.1)
  obtain ⟨φ, hφ⟩ := exists_clocked (contOn_up hE)
  have hin : ∀ s, coverIn d.u (up (E s)) = toH d.u (gam d s) := fun s => by
    show diskToHalf d.u (coverDisk d.u (up (E s))) = _
    rw [cover_up, hexp s]; rfl
  have hHc : ContinuousOn (fun s => toH d.u (gam d s)) (Icc 0 1) :=
    ((continuous_toH hu).comp
      (hR.whole.tip_cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
  have hfin : (Fusion.past d).finish = toH d.u (gam d 1) := by
    have hpast : Fusion.past d = Curve.ofFun fun s => toH d.u (gam d s) := by
      show ((Fusion.r d).arc (Fusion.time d)).map (diskToHalf d.u) = _
      rw [arc_def]; exact map_ofFun (hR.whole.cont_arc _) hHc
    obtain ⟨ψ, hψ⟩ := exists_clocked hHc
    rw [hpast, hψ.finish]
  have e1 : E 1 = Complex.I * (radialCoverTip (Fusion.r d).W (Fusion.time d) - radialCoverTip (Fusion.r d).W 0) := by
    simp only [hEdef, mul_one, Real.toNNReal_coe]
  have g1 : gam d 1 = (Fusion.r d).tip (Fusion.time d) := by unfold gam; rw [mul_one, Real.toNNReal_coe]
  obtain ⟨-, -, ⟨⟨hs, hs'⟩, -⟩, -⟩ := hone
  obtain ⟨v, hv, hv'⟩ := hφ.surj ⟨hs.1, hs.2.le⟩
  have hv1 : v < 1 := lt_of_le_of_ne hv.2 (by rintro rfl; rw [hφ.one] at hv'; exact hs.2.ne hv'.symm)
  have hrun : rMinus d = up (E v) := by unfold rMinus; rw [← hv', hold]; exact hφ.run v hv
  refine ⟨((Fusion.time d : ℝ) * v).toNNReal, ?_, ?_, hrun, ?_⟩
  · rw [Real.toNNReal_lt_iff_lt_coe (mul_nonneg hT'.le hv.1)]; nlinarith
  · rw [show (old d).run (sSup (birthTimes d)) = up (E v) from hrun, hin, hfin] at hs'
    rw [← g1]
    exact toH_inj hu (norm_tip hA _) (norm_tip hA _) hs'
  · show (old d).run 1 = _
    have h := hφ.run 1 mem1
    rw [hφ.one] at h
    rw [hold, h, e1]; rfl

/-! ### The perimeter -/

theorem wc_im {x : Sph} (hx : x ∈ closure half) (h0 : x ≠ pt 0) : 0 ≤ (wc x).im := by
  induction x using OnePoint.rec with
  | infty => rw [show (OnePoint.infty : Sph) = pole from rfl, wc_pole]; simp
  | coe v =>
    have hv : 0 ≤ v.im := N9_4Fin.mem_shut.1 hx
    have hv0 : v ≠ 0 := fun h => h0 (by rw [h]; rfl)
    show 0 ≤ (wc (pt v)).im
    rw [wc_pt hv0, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_nonneg hv (Complex.normSq_nonneg _)

/-- **Two logarithms along one curve.** -/
theorem log_congr {u : ℂ} (hu : u ∈ H) {E E' : ℝ → ℂ} (hE : ContinuousOn E (Icc 0 1)) (hE' : ContinuousOn E' (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖Complex.exp (E t)‖ ≤ 1) (hn' : ∀ t ∈ Icc (0 : ℝ) 1, ‖Complex.exp (E' t)‖ ≤ 1)
    (h0 : Complex.exp (E 0) = Complex.exp (E' 0))
    (h : Curve.ofFun (fun t => toH u (Complex.exp (E t))) = Curve.ofFun fun t => toH u (Complex.exp (E' t))) :
    E 1 - E 0 = E' 1 - E' 0 := by
  have hdisc : ∀ {F : ℝ → ℂ}, ContinuousOn F (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, ‖Complex.exp (F t)‖ ≤ 1) →
      (Curve.ofFun fun t => toH u (Complex.exp (F t))).map (roundIn u) =
        Curve.ofFun fun t => pt (Complex.exp (F 0) * Complex.exp (F t - F 0)) := fun {F} hF hF' => by
    have e : ∀ t ∈ Icc (0 : ℝ) 1, roundIn u (toH u (Complex.exp (F t))) = pt (Complex.exp (F 0) * Complex.exp (F t - F 0)) :=
      fun t ht => by
        rw [← Complex.exp_add, add_sub_cancel]
        exact N47_2Fin.roundIn_dth hu (N47_2Fin.mem_cdisc.2 (hF' t ht))
    have hc : ContinuousOn (fun t => pt (Complex.exp (F 0) * Complex.exp (F t - F 0))) (Icc 0 1) :=
      OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (hF.sub continuousOn_const)))
    rw [map_ofFun (F := fun t => toH u (Complex.exp (F t))) ((continuous_toH hu).comp_continuousOn
      (Complex.continuous_exp.comp_continuousOn hF)) (hc.congr e)]
    exact ofFun_congr hc fun t ht => (e t ht).symm
  have h1 := lift_congr (c := Complex.exp (E 0)) (E := fun t => E t - E 0) (E' := fun t => E' t - E' 0) (Complex.exp_ne_zero _)
    (hE.sub continuousOn_const) (hE'.sub continuousOn_const) (sub_self _) (sub_self _) (by
      rw [← hdisc hE hn, h, hdisc hE' hn', h0])
  obtain ⟨φ, hφ⟩ := exists_clocked (contOn_up (E := fun t => E t - E 0) (hE.sub continuousOn_const))
  obtain ⟨φ', hφ'⟩ := exists_clocked (contOn_up (E := fun t => E' t - E' 0) (hE'.sub continuousOn_const))
  have h2 := hφ.finish.symm.trans ((congrArg Curve.finish h1).trans hφ'.finish)
  exact up_inj h2

theorem norm_exp_im {z : ℂ} (h : 0 ≤ z.im) : ‖Complex.exp (Complex.I * z)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  simp; exact h

/-- The angle of the chart along the perimeter. -/
def chi' (s : Side) (t : ℝ) : ℝ := π + s.sign * π - s.sign * (2 * π) * t

theorem ang_yy (s : Side) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : N61_2Fin.ang Complex.I (yy s t) = chi' s t := by
  have h1 := Real.arctan_tan (ang_mem ht).1 (ang_mem ht).2
  rw [N61_2Fin.ang_formula N51_1Fin.Tre.I_mem]
  unfold yy chi'
  rw [Complex.I_re, Complex.I_im, sub_zero, div_one]
  rcases s with _ | _ <;> simp only [Side.sign]
  · rw [neg_neg, one_mul, h1]; ring
  · rw [neg_one_mul, Real.arctan_neg, h1]; ring

theorem lapStep : LapStep := by
  intro d s I p hu hR h0 htr hst hfi hmap
  have hA : AllGen (Fusion.r d).W := hR.gen
  set W := (Fusion.r d).W with hW
  set T := Fusion.time d with hT
  have hs := radialCoverInv_spec hA.cont (hA.gen0 T)
  have hL0 : radialCoverTip W 0 = (2 * d.u.arg : ℝ) := by
    rw [radialCoverTip_zero hA.cont (hA.gen0 0), h0]
  have hne : ∀ v ∈ Icc (0 : ℝ) 1, I.run v ∈ closure half ∧ I.run v ≠ pt 0 := fun v hv => htr ⟨v, hv, rfl⟩
  -- the logarithm along `I`
  set E : ℝ → ℂ := fun v => Complex.I * (radialCoverTip W 0 + wc (I.run v)) with hEdef
  have hwc : ContinuousOn (fun v => wc (I.run v)) (Icc 0 1) := fun v hv =>
    ContinuousAt.comp_continuousWithinAt (g := wc) (continuousAt_wc (hne v hv).2) (continuous_run I).continuousWithinAt
  have hE : ContinuousOn E (Icc 0 1) := continuousOn_const.mul (continuousOn_const.add hwc)
  have hE1 : ∀ v ∈ Icc (0 : ℝ) 1, coverIn d.u (I.run v) = toH d.u (Complex.exp (E v)) := fun v hv => by
    rw [← up_wc (hne v hv).2]
    show diskToHalf d.u (coverDisk d.u (up _)) = diskToHalf d.u (pt _)
    rw [cover_up, ← cis_I, ← Complex.exp_add, hEdef]
    congr 3
    simp only [hL0]; ring
  have hEn : ∀ v ∈ Icc (0 : ℝ) 1, ‖Complex.exp (E v)‖ ≤ 1 := fun v hv => norm_exp_im (by
    rw [Complex.add_im, hL0, Complex.ofReal_im, zero_add]; exact wc_im (hne v hv).1 (hne v hv).2)
  have hEc : ContinuousOn (fun v => toH d.u (Complex.exp (E v))) (Icc 0 1) :=
    (continuous_toH hu).comp_continuousOn (Complex.continuous_exp.comp_continuousOn hE)
  have hI : I.map (coverIn d.u) = Curve.ofFun fun v => toH d.u (Complex.exp (E v)) := by
    conv_lhs => rw [← ofFun_run I]
    rw [map_ofFun (continuous_run I).continuousOn (hEc.congr hE1)]
    exact ofFun_congr hEc fun v hv => (hE1 v hv).symm
  have hsp : ∀ t v, I.run v = spot d t → v ∈ Icc (0 : ℝ) 1 → E v = Complex.I * radialCoverTip W t := fun t v h hv => by
    have h1 : Complex.I * wc (I.run v) = Complex.I * (radialCoverTip W t - radialCoverTip W 0) :=
      up_inj ((up_wc (hne v hv).2).trans h)
    simp only [hEdef]; linear_combination h1
  have hE0 : E 0 = Complex.I * radialCoverTip W T := hsp T 0 hst mem0
  have hE1' : E 1 = Complex.I * radialCoverTip W p := hsp p 1 hfi mem1
  -- the logarithm along the perimeter
  set E' : ℝ → ℂ := fun t => Complex.I * radialCoverInv W T ((W T + chi' s t : ℝ) : ℂ) with hEdef'
  have hE' : ContinuousOn E' (Icc 0 1) := by
    refine continuousOn_const.mul ?_
    exact (hs.1.comp (Complex.continuous_ofReal.comp (by unfold chi'; fun_prop : Continuous fun t => W T + chi' s t)).continuousOn
      fun y _ => by simp)
  have hE'n : ∀ t ∈ Icc (0 : ℝ) 1, ‖Complex.exp (E' t)‖ ≤ 1 := fun t _ => norm_exp_im (hs.2.2.1 (by simp))
  have hturn : ∀ n : ℤ, radialCoverInv W T ((W T + 2 * π * n : ℝ) : ℂ) = radialCoverTip W T + 2 * π * n := fun n => by
    have := hs.2.2.2.2.2.2 (W T : ℂ) n
    push_cast; exact this
  have hb : ∃ n : ℤ, chi' s 0 = 2 * π * n ∧ chi' s 1 = 2 * π * n - s.sign * (2 * π) := by
    rcases s with _ | _ <;> unfold chi' <;> simp only [Side.sign]
    · exact ⟨0, by push_cast; ring, by push_cast; ring⟩
    · exact ⟨1, by push_cast; ring, by push_cast; ring⟩
  obtain ⟨n, hn0, hn1⟩ := hb
  have hsg : ∃ m : ℤ, (s.sign : ℝ) = m := by
    rcases s with _ | _ <;> simp only [Side.sign]
    · exact ⟨-1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  obtain ⟨m, hm⟩ := hsg
  have hF0 : E' 0 = Complex.I * (radialCoverTip W T + 2 * π * n) := by simp only [hEdef', hn0]; rw [hturn]
  have hF1 : E' 1 = Complex.I * (radialCoverTip W T + 2 * π * (n - m : ℤ)) := by
    simp only [hEdef', hn1, hm]
    rw [show W T + (2 * π * n - m * (2 * π)) = W T + 2 * π * (n - m : ℤ) by push_cast; ring, hturn]
  have hperiod : ∀ j : ℤ, Complex.exp (Complex.I * (radialCoverTip W T + 2 * π * j)) = radialTip W T := fun j => by
    rw [mul_add, Complex.exp_add, exp_path hA, show Complex.I * (2 * π * j) = (j : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hfin : (Fusion.past d).finish = toH d.u (radialTip W T) := by
    have hc := hR.whole.cont_arc T
    have hHc : ContinuousOn (fun s => diskToHalf d.u (arcF (Fusion.r d) T s)) (Icc 0 1) :=
      ((continuous_toH hu).comp
        (hR.whole.tip_cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
    obtain ⟨ψ, hψ⟩ := exists_clocked hHc
    show (((Fusion.r d).arc T).map (diskToHalf d.u)).finish = _
    rw [arc_def, map_ofFun hc hHc, hψ.finish]
    show toH d.u (radialTip W ((T : ℝ) * 1).toNNReal) = _
    rw [mul_one, Real.toNNReal_coe]
  have hper : ∀ t ∈ Icc (0 : ℝ) 1, toH d.u (Complex.exp (E' t)) = per d s t := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · subst h; rw [per_zero, hfin, hF0, hperiod]
    rcases ht.2.eq_or_lt with h' | h'
    · subst h'; rw [per_one, hfin, hF1, hperiod]
    rw [per_in ⟨h, h'⟩]
    show _ = N51_1Fin.Tre.KK d.u W T (realPt (yy s t))
    rw [N61_2Fin.KK_real, ang_yy s ⟨h, h'⟩, ← exp_inv hA]
  have hE'c : ContinuousOn (fun v => toH d.u (Complex.exp (E' v))) (Icc 0 1) :=
    (continuous_toH hu).comp_continuousOn (Complex.continuous_exp.comp_continuousOn hE')
  have h3 := log_congr hu hE hE' hEn hE'n (by rw [hE0, hF0, exp_path hA, hperiod]) (by
    rw [← hI, hmap, perimeter_eq]
    exact ofFun_congr hE'c hper)
  rw [hE0, hE1', hF0, hF1] at h3
  have h4 := mul_left_cancel₀ Complex.I_ne_zero (show Complex.I * (radialCoverTip W p - radialCoverTip W T) =
    Complex.I * (-(m * (2 * π))) by push_cast at h3; linear_combination h3)
  have h5 : ((s.sign : ℝ) : ℂ) = m := by rw [hm]; norm_cast
  rw [h5]; linear_combination -h4

end IGBlueprint.Lib.N64_1Fin
