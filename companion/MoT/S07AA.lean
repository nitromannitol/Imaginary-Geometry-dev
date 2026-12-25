import MoT.S07ADef

/-!
# Proof of 7.1 (a), (b), (c) for a driver continuous on the whole line, and the extension of a driver
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open QuantumZipper
open InteractingSLE (IsHPHull)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S07A

variable {U W : ℝ → ℝ} {T s t u : ℝ}

/-! ### Only the values on the interval count -/

theorem exists_ext (hU : ContinuousOn U (Icc 0 T)) (hT : 0 ≤ T) :
    ∃ W : ℝ → ℝ, Continuous W ∧ EqOn U W (Icc 0 T) := by
  refine ⟨fun x => U (max 0 (min T x)), hU.comp_continuous (by fun_prop) fun x =>
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩, fun x hx => ?_⟩
  simp only [min_eq_right hx.2, max_eq_right hx.1]

theorem FRev_congr (h : EqOn U W (Icc 0 T)) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    FRev U s t = FRev W s t := by
  funext z
  refine ReverseFlow.revMap_congr_drive z fun r hr => ?_
  rw [h ⟨by linarith [hr.1], by linarith [hr.2]⟩, h ⟨hs, hst.trans htT⟩]

theorem gRev_congr (h : EqOn U W (Icc 0 T)) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    gRev U s t = gRev W s t := by
  funext z
  simp only [gRev, FRev_congr h hs hst htT, h ⟨hs, hst.trans htT⟩, h ⟨hs.trans hst, htT⟩]

theorem revDrive_congr (h : EqOn U W (Icc 0 T)) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    revDrive U s t = revDrive W s t := by
  funext v
  have h1 : 0 ≤ min (max v 0) (t - s) := le_min (le_max_right _ _) (by linarith)
  have h2 : min (max v 0) (t - s) ≤ t - s := min_le_right _ _
  simp only [revDrive, B2.vrev]
  rw [h ⟨by linarith, by linarith⟩, h ⟨by linarith, by linarith⟩]

theorem revDrive_of_mem {v : ℝ} (hv : v ∈ Icc 0 (t - s)) :
    revDrive U s t v = U (t - v) - U t := by
  rw [revDrive, B2.vrev_of_mem hv]
  congr 2 <;> ring

/-! ### The increments of the driver -/

theorem cont_inc (hU : Continuous U) (s : ℝ) : Continuous fun r => U (s + r) - U s := by fun_prop

theorem mem_H_sub {z : ℂ} (hz : z ∈ H) (a : ℝ) : z - a ∈ H := by
  show 0 < (z - a).im
  simpa using (show 0 < z.im from hz)

theorem mem_H_add {z : ℂ} (hz : z ∈ H) (a : ℝ) : z + a ∈ H := by
  show 0 < (z + a).im
  simpa using (show 0 < z.im from hz)

theorem FRev_mem (hU : Continuous U) (hst : s ≤ t) {z : ℂ} (hz : z ∈ H) : FRev U s t z ∈ H :=
  lt_of_lt_of_le (show 0 < z.im from hz)
    (im_le_im_revMap _ (cont_inc hU s) z hz (sub_nonneg.2 hst))

theorem gRev_mem (hU : Continuous U) (hst : s ≤ t) {z : ℂ} (hz : z ∈ H) : gRev U s t z ∈ H :=
  mem_H_add (FRev_mem hU hst (mem_H_sub hz _)) _

/-! ### (a) the equation -/

theorem gRev_self (hU : Continuous U) {z : ℂ} (hz : z ∈ H) : gRev U s s z = z := by
  have hz' := mem_H_sub hz (U s)
  obtain ⟨v, hv⟩ := exists_isReverseSol _ (cont_inc hU s) _ hz' 0 le_rfl
  have h0 := (hv.2 0 ⟨le_rfl, le_rfl⟩).2
  simp only [gRev, FRev, sub_self]
  rw [revMap_eq _ (cont_inc hU s) _ le_rfl le_rfl hv, h0]
  simp

theorem gRev_deriv (hU : Continuous U) (hsT : s ≤ T) {z : ℂ} (hz : z ∈ H) (ht : t ∈ Icc s T) :
    HasDerivWithinAt (fun t => gRev U s t z) (-2 / (gRev U s t z - U t)) (Icc s T) t := by
  have hz' := mem_H_sub hz (U s)
  obtain ⟨v, hv⟩ := exists_isReverseSol _ (cont_inc hU s) _ hz' (T - s) (sub_nonneg.2 hsT)
  have hF : ∀ r ∈ Icc s T, FRev U s r (z - U s) = v (r - s) := fun r hr =>
    revMap_eq _ (cont_inc hU s) _ (sub_nonneg.2 hr.1) (by linarith [hr.2]) hv
  have hts : t - s ∈ Icc 0 (T - s) := ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
  have hd := isReverseSol_hasDerivWithinAt _ _ _ hv hts
  have hm : MapsTo (fun r => r - s) (Icc s T) (Icc 0 (T - s)) := fun r hr =>
    ⟨sub_nonneg.2 hr.1, by linarith [hr.2]⟩
  have hi : HasDerivWithinAt (fun r : ℝ => r - s) 1 (Icc s T) t :=
    ((hasDerivAt_id t).sub_const s).hasDerivWithinAt
  have hc := (hd.scomp t hi hm).add_const
    ((U s : ℝ) : ℂ)
  rw [show gRev U s t z - U t = v (t - s) by rw [gRev, hF t ht]; ring]
  rw [one_smul] at hc
  refine hc.congr (fun r hr => ?_) ?_
  · simp only [gRev, Function.comp, hF r hr, add_sub_cancel]
    push_cast; ring
  · simp only [gRev, Function.comp, hF t ht, add_sub_cancel]
    push_cast; ring

theorem gRev_im_mono (hU : Continuous U) {z : ℂ} (hz : z ∈ H) :
    StrictMonoOn (fun t => (gRev U s t z).im) (Icc s T) := by
  intro a ha b hb hab
  have := LoewnerAlgebra.strictMonoOn_im_revMap _ (cont_inc hU s) _ (mem_H_sub hz (U s))
    (show a - s ∈ Ici 0 from sub_nonneg.2 ha.1) (show b - s ∈ Ici 0 from sub_nonneg.2 hb.1)
    (by linarith)
  simpa [gRev, FRev] using this

/-- A solution of the uncentered equation which starts in `ℍ` stays in `ℍ`: `(Im v)²` increases. -/
theorem sol_im_pos {v : ℝ → ℂ} (hv0 : 0 < (v s).im)
    (hv : ∀ t ∈ Icc s T, HasDerivWithinAt v (-2 / (v t - U t)) (Icc s T) t) :
    ∀ t ∈ Icc s T, 0 < (v t).im := by
  have hd : ∀ t ∈ Icc s T, HasDerivWithinAt (fun t => (v t).im) ((-2 / (v t - U t)).im)
      (Icc s T) t := fun t ht =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht))
  have hc : ContinuousOn (fun t => (v t).im) (Icc s T) := fun t ht => (hd t ht).continuousWithinAt
  have him : ∀ t, (-2 / (v t - U t)).im = 2 * (v t).im / Complex.normSq (v t - U t) := by
    intro t
    rw [div_eq_mul_inv, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul,
      Complex.inv_im]
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  have hmono : MonotoneOn (fun t => (v t).im ^ 2) (Icc s T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s T) (hc.pow 2)
      (f' := fun t => 2 * (v t).im * (-2 / (v t - U t)).im) (fun t ht => ?_) (fun t _ => ?_)
    · refine (((hd t (interior_subset ht)).mono interior_subset).pow 2).congr_deriv ?_
      norm_num
    · rw [him]
      have := Complex.normSq_nonneg (v t - U t)
      have e : 2 * (v t).im * (2 * (v t).im / Complex.normSq (v t - U t)) =
        (2 * (v t).im) ^ 2 / Complex.normSq (v t - U t) := by ring
      rw [e]; positivity
  intro t ht
  by_contra hneg
  have hsub : Icc s t ⊆ Icc s T := Icc_subset_Icc_right ht.2
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' ht.1 (hc.mono hsub)
    (show (0 : ℝ) ∈ Icc (v t).im (v s).im from ⟨not_lt.1 hneg, hv0.le⟩)
  have := hmono ⟨le_rfl, ht.1.trans ht.2⟩ (hsub hx) hx.1
  simp only at this hx0
  rw [hx0] at this
  nlinarith

theorem gRev_unique (hU : Continuous U) {z : ℂ} (hz : z ∈ H) {v : ℝ → ℂ}
    (hv0 : v s = z) (hv : ∀ t ∈ Icc s T, HasDerivWithinAt v (-2 / (v t - U t)) (Icc s T) t) :
    EqOn v (fun t => gRev U s t z) (Icc s T) := by
  have hpos := sol_im_pos (U := U) (by rw [hv0]; exact hz) hv
  have hc : ContinuousOn v (Icc s T) := fun t ht => (hv t ht).continuousWithinAt
  have hne : ∀ t ∈ Icc s T, v t - U t ≠ 0 := by
    intro t ht h0
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
    exact (hpos t ht).ne' this
  have hc' : ContinuousOn (fun t => v t - U t) (Icc s T) :=
    hc.sub (Complex.continuous_ofReal.comp hU).continuousOn
  have hq : ContinuousOn (fun t => -2 / (v t - U t)) (Icc s T) := continuousOn_const.div hc' hne
  have hm : MapsTo (fun r => s + r) (Icc 0 (T - s)) (Icc s T) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hsol : IsReverseSol (fun r => U (s + r) - U s) (z - U s) (T - s)
      (fun r => v (s + r) - U (s + r)) := by
    refine ⟨hc'.comp (by fun_prop) hm, fun r hr => ⟨?_, ?_⟩⟩
    · simpa using hpos _ (hm hr)
    · have hsub : Icc s (s + r) ⊆ Icc s T := Icc_subset_Icc_right (hm hr).2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        (show s ≤ s + r by linarith [hr.1]) (hc.mono hsub)
        (fun x hx => ((hv x (hsub (Ioo_subset_Icc_self hx))).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGT_of_mem ⟨hx.1.le, hx.2⟩) hsub)))
        ((hq.mono hsub).intervalIntegrable_of_Icc (by linarith [hr.1]))
      have hcomp : (∫ x in (0 : ℝ)..r, (2 : ℂ) / (v (s + x) - U (s + x))) =
          ∫ x in s..s + r, (2 : ℂ) / (v x - U x) := by
        rw [intervalIntegral.integral_comp_add_left (fun x => (2 : ℂ) / (v x - U x)) s, add_zero]
      have hneg : (∫ x in s..s + r, -2 / (v x - U x)) =
          -∫ x in s..s + r, (2 : ℂ) / (v x - U x) := by
        rw [← intervalIntegral.integral_neg]
        simp only [neg_div]
      rw [hcomp]
      rw [hneg, hv0] at hftc
      push_cast
      linear_combination -hftc
  intro t ht
  have h := revMap_eq _ (cont_inc hU s) (z - U s) (sub_nonneg.2 ht.1)
    (show t - s ≤ T - s by linarith [ht.2]) hsol
  simp only [gRev, FRev, h, add_sub_cancel, sub_add_cancel]

/-! ### (b) composition -/

theorem FRev_comp (hU : Continuous U) (hst : s ≤ t) (htu : t ≤ u) {z : ℂ} (hz : z ∈ H) :
    FRev U t u (FRev U s t z) = FRev U s u z := by
  have h := ReverseFlow.revMap_add _ (cont_inc hU s) z hz (sub_nonneg.2 hst) (sub_nonneg.2 htu)
  simp only [FRev]
  rw [show u - s = t - s + (u - t) by ring, h]
  congr 1
  funext r
  rw [show s + (t - s + r) = t + r by ring, add_sub_cancel]
  ring

theorem gRev_comp (hU : Continuous U) (hst : s ≤ t) (htu : t ≤ u) {z : ℂ} (hz : z ∈ H) :
    gRev U t u (gRev U s t z) = gRev U s u z := by
  simp only [gRev, add_sub_cancel_right]
  rw [FRev_comp hU hst htu (mem_H_sub hz _)]

end MoT.S07A
