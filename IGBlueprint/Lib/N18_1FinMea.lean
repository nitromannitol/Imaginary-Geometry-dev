import IGBlueprint.Lib.N18_1FinChrFacts
import IGBlueprint.Lib.N18_1FinRefl
import IGBlueprint.Lib.N18_1FinPth
import IGBlueprint.Lib.N9_5FinGeo

/-!
# Node 18.1: the mean of the critical stage by three angles

The images of the two marks of the critical word are the ends `lEnd`, `rEnd` (`gap_left`, `gap_right`). The
stage mean at `z` is an affine function of the angles of `f_t z`, `f_t z - lEnd`, `f_t z - rEnd` and of the
argument of the derivative (`mean_eq`). Near the closing time of a point on the left it is `-λ - χ L`
(`mean_near_left`), on the right it is `λ - χ L` (`mean_near_right`).
-/

set_option autoImplicit false
noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open QuantumZipper (H fwdHull fwdMap logDerivFwd)

variable {K : ℝ} {a : Stage}

theorem gap_left (hf : Fine (cw K) a) (t : ℝ≥0) :
    a.V .left 0 t - a.W t = lEnd a.toDrive.realDriver t := by
  obtain ⟨v, hv, he⟩ := (hf.trans t (by rw [hf.life]; exact ENNReal.coe_lt_top)).1 (iL K)
  have hag : EqOn (fun s : ℝ => a.stopW t s.toNNReal) a.toDrive.realDriver (Icc 0 (t : ℝ)) :=
    fun s hs => (N4_5ZH.stop_agree a t s hs).symm
  have h1 : a.V .left 0 t = v t := he ⟨bot_le, le_rfl⟩
  have h2 : a.stopW t t = a.W t := by simp [Drive.stopW]
  rw [h1, hv.2.2.2 t, h2, add_sub_cancel_left]
  unfold lEnd
  congr 1
  ext c
  refine exists_congr fun y => and_congr Iff.rfl (and_congr ⟨fun ⟨u, hu⟩ => ⟨u, ?_⟩, fun ⟨u, hu⟩ => ⟨u, ?_⟩⟩ ?_)
  · exact QuantumZipper.B5.isForwardSol_of_eqOn hu hag
  · exact QuantumZipper.B5.isForwardSol_of_eqOn hu hag.symm
  · have e : fwdMap (fun s : ℝ => a.stopW t s.toNNReal) t y = fwdMap a.toDrive.realDriver t y :=
      InteractingSLE.fwdMap_eq_of_eqOn t.2 hag
    rw [← e]

theorem gap_right (hf : Fine (cw K) a) (t : ℝ≥0) :
    a.V .right 0 t - a.W t = rEnd a.toDrive.realDriver t := by
  obtain ⟨v, hv, he⟩ := (hf.trans t (by rw [hf.life]; exact ENNReal.coe_lt_top)).2 (iR K)
  have hag : EqOn (fun s : ℝ => a.stopW t s.toNNReal) a.toDrive.realDriver (Icc 0 (t : ℝ)) :=
    fun s hs => (N4_5ZH.stop_agree a t s hs).symm
  have h1 : a.V .right 0 t = v t := he ⟨bot_le, le_rfl⟩
  have h2 : a.stopW t t = a.W t := by simp [Drive.stopW]
  rw [h1, hv.2.2.2 t, h2, add_sub_cancel_left]
  unfold rEnd
  congr 1
  ext c
  refine exists_congr fun y => and_congr Iff.rfl (and_congr ⟨fun ⟨u, hu⟩ => ⟨u, ?_⟩, fun ⟨u, hu⟩ => ⟨u, ?_⟩⟩ ?_)
  · exact QuantumZipper.B5.isForwardSol_of_eqOn hu hag
  · exact QuantumZipper.B5.isForwardSol_of_eqOn hu hag.symm
  · have e : fwdMap (fun s : ℝ => a.stopW t s.toNNReal) t y = fwdMap a.toDrive.realDriver t y :=
      InteractingSLE.fwdMap_eq_of_eqOn t.2 hag
    rw [← e]

theorem ends_sign (hf : Fine (cw K) a) (t : ℝ≥0) :
    lEnd a.toDrive.realDriver t ≤ 0 ∧ 0 ≤ rEnd a.toDrive.realDriver t := by
  have h := N4_5MeanObserveCorrect.mark_order hf.trans (t := t) (by rw [hf.life]; exact ENNReal.coe_lt_top)
  rw [← gap_left hf, ← gap_right hf]
  exact ⟨sub_nonpos.2 (h.1 (iL K)), sub_nonneg.2 (h.2 (iR K))⟩

/-- **The mean of the critical stage.** -/
theorem mean_eq (hf : Fine (cw K) a) {t : ℝ≥0} {z : ℂ} (hz : z ∈ H \ fwdHull a.toDrive.realDriver t) :
    let W := a.toDrive.realDriver
    let w := fwdMap W t z
    N4_5W.stageMean K (cw K) a t z = lam K * (1 - 2 * (w.arg / π)) -
      lam K * crit K * ((w - lEnd W t).arg / π) + lam K * crit K * (1 - (w - rEnd W t).arg / π) -
      chi K * (logDerivFwd W t z).im := by
  intro W w
  have hW : Continuous W := hf.frozen.1.comp continuous_real_toNNReal
  have hw : w ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW t.2 hz
  have h := N4_5W.uExt_eqOn_jumpSum K (cw K) (fun _ : Unit => a) () t hw
  show N2_2Integrand.uExt K (cw K) (fun _ : Unit => a) () t w - chi K * (logDerivFwd W t z).im = _
  rw [h]
  have e1 : min 0 (a.V .left 0 t - a.W t) = lEnd W t := by
    rw [gap_left hf]; exact min_eq_right (ends_sign hf t).1
  have e2 : max 0 (a.V .right 0 t - a.W t) = rEnd W t := by
    rw [gap_right hf]; exact max_eq_right (ends_sign hf t).2
  have h1 : N4_5Y.jumpSum (N4_5W.fconst K (cw K)) (N4_5W.fweights K (cw K))
      (N4_5W.fjumps (cw K) (fun _ : Unit => a) () t) w =
      N4_5W.fconst K (cw K) + (2 * lam K * InteractingSLE.Impl.jumpExt 0 w +
        (lam K * crit K * InteractingSLE.Impl.jumpExt (min 0 (a.V .left 0 t - a.W t)) w +
         lam K * crit K * InteractingSLE.Impl.jumpExt (max 0 (a.V .right 0 t - a.W t)) w)) := by
    unfold N4_5Y.jumpSum
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have s1 : ∀ f : Fin (cw K).left.length → ℝ, ∑ i, f i = f (iL K) := fun f => Fin.sum_univ_one f
    have s2 : ∀ f : Fin (cw K).right.length → ℝ, ∑ i, f i = f (iR K) := fun f => Fin.sum_univ_one f
    rw [s1, s2, Fintype.sum_unique]
    rfl
  have h2 : N4_5W.fconst K (cw K) = lam K * (-1 - crit K) := by
    have s1 : ∀ f : Fin (cw K).left.length → ℝ, ∑ i, f i = f (iL K) := fun f => Fin.sum_univ_one f
    unfold N4_5W.fconst
    rw [s1]; rfl
  rw [h1, h2, e1, e2, InteractingSLE.Impl.jumpExt_eq, InteractingSLE.Impl.jumpExt_eq, InteractingSLE.Impl.jumpExt_eq,
    ofReal_zero, sub_zero]
  ring

/-- The constant of the two estimates. -/
def cst (K : ℝ) : ℝ := lam K * (2 + 2 * |crit K|)

theorem abs_comb {l c u v w ε : ℝ} (hl : 0 ≤ l) (hu : |u| ≤ ε) (hv : |v| ≤ ε) (hw : |w| ≤ ε) :
    |2 * l * u - l * c * v + l * c * w| ≤ l * (2 + 2 * |c|) * ε := by
  have h1 : |2 * l * u| ≤ 2 * l * ε := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
  have h2 : ∀ x : ℝ, |x| ≤ ε → |l * c * x| ≤ l * |c| * ε := fun x hx => by
    rw [abs_mul, abs_mul, abs_of_nonneg hl]; gcongr
  calc _ ≤ |2 * l * u - l * c * v| + |l * c * w| := abs_add_le _ _
    _ ≤ |2 * l * u| + |l * c * v| + |l * c * w| := by gcongr; exact abs_sub _ _
    _ ≤ 2 * l * ε + l * |c| * ε + l * |c| * ε := add_le_add (add_le_add h1 (h2 v hv)) (h2 w hw)
    _ = _ := by ring

theorem lam_nonneg (K : ℝ) : 0 ≤ lam K := div_nonneg Real.pi_pos.le (Real.sqrt_nonneg K)

/-- A small angle, in units of `π`. -/
theorem small_ang {x ε : ℝ} (h0 : 0 ≤ x) (h : x ≤ ε) : |x / π| ≤ ε := by
  rw [abs_of_nonneg (div_nonneg h0 Real.pi_pos.le), div_le_iff₀ Real.pi_pos]
  nlinarith [Real.pi_gt_three]

theorem large_ang {x ε : ℝ} (h0 : x ≤ π) (h : π - ε ≤ x) : |1 - x / π| ≤ ε := by
  have e : 1 - x / π = (π - x) / π := by field_simp
  rw [e]; exact small_ang (by linarith) (by linarith)

/-- **The mean near the closing time on the left.** -/
theorem mean_near_left (hf : Fine (cw K) a) {t : ℝ≥0} {z : ℂ} (hz : z ∈ H \ fwdHull a.toDrive.realDriver t) {ε : ℝ}
    (h1 : π - ε ≤ (fwdMap a.toDrive.realDriver t z).arg)
    (h2 : (fwdMap a.toDrive.realDriver t z - lEnd a.toDrive.realDriver t).arg ≤ ε) :
    |N4_5W.stageMean K (cw K) a t z - (-lam K - chi K * (logDerivFwd a.toDrive.realDriver t z).im)| ≤
      cst K * ε := by
  have hW : Continuous a.toDrive.realDriver := hf.frozen.1.comp continuous_real_toNNReal
  have hw : fwdMap a.toDrive.realDriver t z ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW t.2 hz
  have h3 := arg_mono hw (ends_sign hf t).2
  rw [ofReal_zero, sub_zero] at h3
  rw [mean_eq hf hz]
  refine le_of_eq_of_le (congrArg _ ?_) (abs_comb (c := crit K) (lam_nonneg K)
    (large_ang (arg_le_pi _) h1) (small_ang (arg_mem (sub_mem_H hw _)).1.le h2)
    (large_ang (arg_le_pi _) (h1.trans h3)))
  ring

/-- **The mean near the closing time on the right.** -/
theorem mean_near_right (hf : Fine (cw K) a) {t : ℝ≥0} {z : ℂ} (hz : z ∈ H \ fwdHull a.toDrive.realDriver t) {ε : ℝ}
    (h1 : (fwdMap a.toDrive.realDriver t z).arg ≤ ε)
    (h2 : π - ε ≤ (fwdMap a.toDrive.realDriver t z - rEnd a.toDrive.realDriver t).arg) :
    |N4_5W.stageMean K (cw K) a t z - (lam K - chi K * (logDerivFwd a.toDrive.realDriver t z).im)| ≤
      cst K * ε := by
  have hW : Continuous a.toDrive.realDriver := hf.frozen.1.comp continuous_real_toNNReal
  have hw : fwdMap a.toDrive.realDriver t z ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW t.2 hz
  have h3 := arg_mono hw (ends_sign hf t).1
  rw [ofReal_zero, sub_zero] at h3
  have h4 := small_ang (arg_mem hw).1.le h1
  rw [← abs_neg] at h4
  rw [mean_eq hf hz]
  refine le_of_eq_of_le (congrArg _ ?_) (abs_comb (c := crit K) (lam_nonneg K) h4
    (small_ang (arg_mem (sub_mem_H hw _)).1.le (h3.trans h1)) (large_ang (arg_le_pi _) h2))
  ring

end IGBlueprint.Lib.N18_1Fin
