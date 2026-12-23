import IGBlueprint.Lib.N49_2FinMov
import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N27_1Q9
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N36_2FinWidCod

/-!
# Node 49.2, step `LawStep`: the laws of the fields

`rootSigned K x` is minus a conformal pull-back plus a multiple of the argument. So the law is that of the word with the weight `K - 6` at zero
(`law_root`), the inverse coordinate change gives back the field (`rec_root`), and an affine change of the chart is a scaling (`aff_root`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib LQGMetric SupercriticalConformalCovariance

variable {K x a : ℝ} {s : Side}

/-- The coordinate change at `x`, and what it adds. -/
def rtc (x : ℝ) (z : ℂ) : ℂ := (x : ℂ) - z⁻¹
def rta (K : ℝ) (z : ℂ) : ℝ := 2 * chi (dual K) * z.arg - period (dual K)

theorem rtc_bk {z : ℂ} : rtc x (bk x z) = z := by unfold rtc bk; rw [inv_neg, inv_inv]; ring
theorem bk_rtc {z : ℂ} : bk x (rtc x z) = z := by unfold rtc bk; rw [show (x : ℂ) - z⁻¹ - x = -z⁻¹ by ring, inv_neg, inv_inv, neg_neg]

theorem rtc_bij (x : ℝ) : IsConformalBijection (rtc x) (points hWin) (points hWin) := by
  refine ⟨fun z hz => ((differentiableAt_inv (ne_zero_H hz)).const_sub (x : ℂ)).differentiableWithinAt, ?_, ?_, ?_⟩
  · intro z hz
    have := add_real_H (neg_inv_H hz) x
    rwa [neg_add_eq_sub] at this
  · intro z _ w _ h
    rw [← bk_rtc (x := x) (z := z), h, bk_rtc]
  · exact fun z hz => ⟨bk x z, bk_mem hz x, rtc_bk⟩

theorem bk_bij (x : ℝ) : IsConformalBijection (bk x) (points hWin) (points hWin) := by
  refine ⟨fun z hz => ((differentiableAt_id.sub_const (x : ℂ)).inv (ne_zero_H (sub_real_H hz x))).neg.differentiableWithinAt, ?_, ?_, ?_⟩
  · exact fun z hz => bk_mem hz x
  · intro z _ w _ h
    rw [← rtc_bk (x := x) (z := z), h, rtc_bk]
  · exact fun z hz => ⟨rtc x z, (rtc_bij x).2.mapsTo hz, bk_rtc⟩

theorem aff_bij (ha : 0 < a) (x : ℝ) : IsConformalBijection (fun z : ℂ => a * z + x) (points hWin) (points hWin) := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine ⟨((differentiable_id.const_mul (a : ℂ)).add_const (x : ℂ)).differentiableOn, fun z hz => aff_H ha x hz, ?_, ?_⟩
  · intro z _ w _ h
    exact mul_left_cancel₀ h0 (add_right_cancel h)
  · refine fun z hz => ⟨((a⁻¹ : ℝ) : ℂ) * (z - x), smul_H (inv_pos.2 ha) (sub_real_H hz x), ?_⟩
    simp only [Complex.ofReal_inv]
    field_simp
    ring

theorem rta_cont (K : ℝ) : ContinuousOn (rta K) (points hWin) := fun z hz =>
  ((continuousAt_const.mul (Complex.continuousAt_arg (Or.inr (show z.im ≠ 0 from (show 0 < z.im from hz).ne')))).sub continuousAt_const).continuousWithinAt

theorem rs_eq (h : HField) : rootSigned K x h = -pullAdd hWin (rtc x) (rta K) h := rfl

theorem meas_neg' : Measurable fun T : HField => -T := N34_5FinDsk.meas_neg

theorem meas_rs (K x : ℝ) : Measurable (rootSigned K x) := meas_neg'.comp (N9_5Fin.meas_pull (rtc_bij x) (rta_cont K))

/-! ### The law -/

/-- The mean of the word with the weight at the root. -/
theorem root_mean (hK : 0 < K) : EqOn ((s.rootWord K).mean K) (fun z => -(s.rootHeight K + rta K z)) H := by
  have h1 : 0 < √K := Real.sqrt_pos.2 hK
  have h2 : √K * √K = K := Real.mul_self_sqrt hK.le
  have h3 : √(16 / K) = 4 / √K := by
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 * 4 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have h4 : chi (dual K) = (K - 4) / (2 * √K) := by
    show 2 / √(16 / K) - √(16 / K) / 2 = _
    rw [h3]; field_simp
    rw [show √K ^ 2 = K by rw [sq, h2]]; ring
  have h5 : lam K = π / √K := rfl
  intro z hz
  cases s
  · refine (N9_5Fin.mean_adj K (K-6) 0 hz).trans ?_
    show N9_5Fin.two _ _ z = -(period (dual K) - lam K + rta K z)
    unfold N9_5Fin.two rta period
    rw [h4, h5]; field_simp; ring
  · refine (N9_5Fin.mean_adj K 0 (K-6) hz).trans ?_
    show N9_5Fin.two _ _ z = -(lam K + rta K z)
    unfold N9_5Fin.two rta period
    rw [h4, h5]; field_simp; ring

theorem law_root (hK : 0 < K) (x : ℝ) : HasLawOn (s.rootLaw K) (rootSigned K x) (JR K s) := by
  have hU : LQGMetric.ZBAdmissible hWin := N7_1F.hWin_adm
  refine ⟨(meas_rs K x).aemeasurable, ?_⟩
  have e1 : (s.rootLaw K).map (rootSigned K x) = ((s.rootLaw K).map (pullAdd hWin (rtc x) (rta K))).map fun T => -T :=
    (Measure.map_map meas_neg' (N9_5Fin.meas_pull (rtc_bij x) (rta_cont K))).symm
  rw [e1]
  have e2 : (s.rootLaw K).map (pullAdd hWin (rtc x) (rta K)) = gffLaw hWin fun z => s.rootHeight K + rta K z :=
    N9_5Fin.pull_law hU hU (rtc_bij x) continuousOn_const (rta_cont K)
  have hc : ContinuousOn (fun z => s.rootHeight K + rta K z) (points hWin) := continuousOn_const.add (rta_cont K)
  rw [e2, N34_5FinDsk.neg_law hU hc]
  exact (N15_6.gffLaw_congr fun z hz => root_mean hK hz).symm

/-! ### The inverse and the affine change -/

theorem rs_inv (h : HField) : pullAdd hWin (bk x) (fun z => -rta K (bk x z)) (-rootSigned K x h) = h := by
  have hc : ContinuousOn (fun z => -rta K (bk x z)) (points hWin) := ((rta_cont K).comp (bk_bij x).1.continuousOn (bk_bij x).2.mapsTo).neg
  rw [rs_eq, neg_neg, N4_6FieldCompose.pullAdd_comp (rtc_bij x).1 (rtc_bij x).2.injOn (rtc_bij x).2.mapsTo (rta_cont K) (bk_bij x).1
    (bk_bij x).2.injOn (bk_bij x).2.mapsTo hc]
  refine (N14_1.pullAdd_congrOn (g := fun z => z) (b := fun _ => 0) (fun z _ => rtc_bk) (fun z _ => add_neg_cancel _) h).trans (N27_1Q9.pull_id h)

theorem rec_root (K x : ℝ) : Recovers (s.rootLaw K) (rootSigned K x) id :=
  ⟨(meas_rs K x).aemeasurable, fun g => pullAdd hWin (bk x) (fun z => -rta K (bk x z)) (-g),
    (N9_5Fin.meas_pull (bk_bij x) ((rta_cont K).comp (bk_bij x).1.continuousOn (bk_bij x).2.mapsTo).neg).comp meas_neg',
    ae_of_all _ fun h => rs_inv h⟩

theorem aff_root (ha : 0 < a) (h : HField) :
    rootSigned K 0 (pullAdd hWin (fun z : ℂ => a * z + x) 0 h) = scaleField a⁻¹ (rootSigned K x h) := by
  have hb := aff_bij ha x
  have h0 : ContinuousOn (0 : ℂ → ℝ) (points hWin) := continuousOn_const
  have hs := aff_bij (inv_pos.2 ha) 0
  have hs0 : IsConformalBijection (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) (points hWin) := by
    simpa only [Complex.ofReal_zero, add_zero] using hs
  have e1 : rootSigned K 0 (pullAdd hWin (fun z : ℂ => a * z + x) 0 h) =
      -pullAdd hWin ((fun z : ℂ => a * z + x) ∘ rtc 0) (fun z => (0 : ℂ → ℝ) (rtc 0 z) + rta K z) h := by
    rw [rs_eq, N4_6FieldCompose.pullAdd_comp hb.1 hb.2.injOn hb.2.mapsTo h0 (rtc_bij 0).1 (rtc_bij 0).2.injOn (rtc_bij 0).2.mapsTo (rta_cont K)]
  have e2 : scaleField a⁻¹ (rootSigned K x h) =
      -pullAdd hWin (rtc x ∘ fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (fun z => rta K (((a⁻¹ : ℝ) : ℂ) * z) + (0 : ℂ → ℝ) z) h := by
    show pullAdd hWin (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) 0 (rootSigned K x h) = _
    rw [rs_eq, N34_5FinDsk.pull_neg hs0.1 hs0.2.injOn hs0.2.mapsTo h0]
    rw [← N4_6FieldCompose.pullAdd_comp (rtc_bij x).1 (rtc_bij x).2.injOn (rtc_bij x).2.mapsTo (rta_cont K) hs0.1 hs0.2.injOn hs0.2.mapsTo h0]
    simp only [Pi.zero_apply, neg_zero]
    rfl
  rw [e1, e2]
  refine congrArg Neg.neg (N14_1.pullAdd_congrOn (fun z _ => ?_) (fun z _ => ?_) h)
  · show (a : ℂ) * (((0 : ℝ) : ℂ) - z⁻¹) + x = (x : ℂ) - (((a⁻¹ : ℝ) : ℂ) * z)⁻¹
    rw [mul_inv, Complex.ofReal_inv, inv_inv, Complex.ofReal_zero]; ring
  · show 0 + rta K z = rta K (((a⁻¹ : ℝ) : ℂ) * z) + 0
    unfold rta
    rw [Complex.arg_real_mul _ (inv_pos.2 ha)]; ring

/-- **The step `LawStep`.** -/
theorem lawStep : LawStep := by
  intro K s hK
  have h0 : 0 < K := by linarith [hK.1]
  refine ⟨fun x => ⟨law_root h0 x, rec_root K x⟩, fun x a ha => ?_⟩
  have hb := aff_bij ha x
  have e : ∀ h : HField, pullAdd hWin (localCoord (translate x ∘ dilation a)) 0 h = pullAdd hWin (fun z : ℂ => a * z + x) 0 h := fun h =>
    N14_1.pullAdd_congrOn (fun z _ => rfl) (fun _ _ => rfl) h
  refine ⟨?_, ae_of_all _ fun h => ?_⟩
  · have hU : LQGMetric.ZBAdmissible hWin := N7_1F.hWin_adm
    have e' : (pullAdd hWin (localCoord (translate x ∘ dilation a)) 0 : HField → HField) = pullAdd hWin (fun z : ℂ => a * z + x) 0 := funext e
    rw [e']
    refine ⟨(N9_5Fin.meas_pull hb continuousOn_const).aemeasurable, ?_⟩
    refine (N9_5Fin.pull_law hU hU hb (m := fun _ => s.rootHeight K) continuousOn_const continuousOn_const).trans ?_
    exact N15_6.gffLaw_congr fun z _ => add_zero _
  · rw [e]; exact aff_root ha h

end IGBlueprint.Lib.N49_2Fin
