import IGBlueprint.Lib.N8_3S58Prefix
import IGBlueprint.Lib.N8_2FarPath
import InteractingSLE.Foundations.Loewner.YuanSimpleApproxTrans
import InteractingSLE.Spec.Sec7.Lemma71PTrace
import InteractingSLE.Spec.Sec7.R5FreshBase
import InteractingSLE.Spec.Sec5.Prop59NodeTreeFlow
import InteractingSLE.Spec.Sec5.Prop51HQNoContact
import InteractingSLE.Spec.ZhanGT4.A2Part3PC

/-!
# Node 8.3, S58 part A: the real points which the chart sends back inside

Let the trace stay outside radius `4 B` on `[s, q]`. A real point which the chart at time `q` sends
within `4 B` is not a middle point of the increment after `s`, and is not far outside the images of
the passive sites `±A`. So it lies within `20 D` of one of these two images.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open QuantumZipper (Hbar fwdMapInv)
open QuantumZipper.RS (shiftDrive)

theorem continuous_negV {V : ℝ → ℝ} (hc : Continuous V) : Continuous (negV V) := hc.neg

theorem shiftDrive_negV (V : ℝ → ℝ) (s : ℝ) :
    shiftDrive (negV V) s = fun r => -shiftDrive V s r := by
  funext r
  simp only [shiftDrive, negV]
  ring

open InteractingSLE.YuanSimpleApprox in
theorem middle_late {V : ℝ → ℝ} {γ : ℝ → ℂ} (hg : IsLoewnerTrace V γ) (hc : Continuous V)
    (hz : V 0 = 0) {s q x : ℝ} (hs : 0 ≤ s) (hsq : s ≤ q)
    (hl : -incEdge (negV V) s q < x) (hr : x < incEdge V s q) :
    extQ V q x ∈ γ '' Set.Icc s q := by
  have hσ := isLoewnerTrace_shift' hg hc hz hs
  have hsc := QuantumZipper.RS.continuous_shiftDrive hc s
  have hsz := QuantumZipper.RS.shiftDrive_zero V s
  have hsR : x < rightImg (shiftDrive V s) 0 (q - s) - shiftDrive V s (q - s) := hr
  have hsL : -rightImg (fun r => -shiftDrive V s r) 0 (q - s) - shiftDrive V s (q - s) < x := by
    unfold incEdge edge at hl
    rw [shiftDrive_negV] at hl
    linarith only [hl]
  obtain ⟨r, hrm, hreq⟩ := Sec7.Lemma71P.mem_image_of_mid hσ hsc hsz (sub_nonneg.2 hsq) hsL hsR
  have hxbar : ((x : ℝ) : ℂ) ∈ Hbar := show (0 : ℝ) ≤ ((x : ℝ) : ℂ).im by rw [ofReal_im]
  have hcomp := trMap_trMap hg hc hz le_rfl hs hsq hxbar
  rw [trMap_zero_left hz s, trMap_zero_left hz q] at hcomp
  have htr : trMap V s q (x : ℂ) = loewnerTip (shiftDrive V s) r := hreq.symm
  rw [htr, (hg.extendFrom_shift_tip hc hz hs hrm.1).2.1] at hcomp
  exact ⟨s + r, ⟨by linarith [hrm.1], by linarith [hrm.2]⟩, hcomp⟩

theorem increment_gap {V : ℝ → ℝ} (hc : Continuous V) {s q A : ℝ} (hs : 0 ≤ s) (hsq : s ≤ q) :
    0 ≤ edge V A q - incEdge V s q ∧ edge V A q - incEdge V s q ≤ edge V A s := by
  have hqs : 0 ≤ q - s := sub_nonneg.2 hsq
  have h := Sec5.Prop59NodeTree.rightImg_shiftDrv hc hs hqs A
  rw [add_sub_cancel] at h
  have e : Sec5.Prop59NodeTree.shiftDrv V s = shiftDrive V s := rfl
  rw [e] at h
  have h0 : 0 ≤ rightImg V A s - V s := sub_nonneg.2 (le_rightImg hc A hs)
  have hsc := QuantumZipper.RS.continuous_shiftDrive hc s
  have h1 := rightImg_mono_index hsc hqs h0
  have h2 := Sec7.R5Fresh.rightImg_le_add_index hsc hqs h0
  have e2 : shiftDrive V s (q - s) = V q - V s := by
    simp only [shiftDrive, add_sub_cancel]
  unfold incEdge edge
  rw [e2]
  constructor <;> linarith only [h, h1, h2]

theorem first_edge {V : ℝ → ℝ} (hc : Continuous V) (hz : V 0 = 0) {s A D : ℝ} (hs : 0 ≤ s)
    (hA : 0 < A) (ha : A ≤ D) (ht : 2 * s ≤ D ^ 2) (hw : ∀ r ∈ Set.Icc 0 s, |V r| ≤ 7 * D) :
    edge V A s ≤ 17 * D := by
  have hD : 0 < D := hA.trans_le ha
  have h0 : rightImg V A 0 = A := rightImg_zero hc hz hA.le
  have h := rightImg_le_add hc (x := A) (s := 0) (t := s) (M := 7 * D) (ε := D) le_rfl hs hD
    (by rw [h0]; linarith) fun u hu => (le_abs_self _).trans (hw u hu)
  rw [sub_zero] at h
  have hsq : Real.sqrt s ≤ D := by
    rw [Real.sqrt_le_left hD.le]
    nlinarith only [ht, hs]
  have hV := (neg_le_abs (V s)).trans (hw s ⟨hs, le_rfl⟩)
  unfold edge
  linarith only [h, hsq, hV]

theorem outer_exit {V : ℝ → ℝ} {γ : ℝ → ℂ} (hg : IsLoewnerTrace V γ) (hc : Continuous V)
    (hz : V 0 = 0) {q A D x : ℝ} (hq : 0 ≤ q) (hA : 0 < A) (ha : A ≤ D)
    (hx : edge V A q + D < x) : D < ‖extQ V q x‖ := by
  have hD : 0 < D := hA.trans_le ha
  have h1 := Sec7.R5Fresh.rightImg_le_add_index hc hq ha
  have h2 : rightImg V D q < x + V q := by
    unfold edge at hx
    linarith only [hx, h1, hA]
  obtain ⟨y, hDy, hy, hyu⟩ := ZhanGT4.A2X.P3.exists_alive_gImg_eq_of_rightImg_lt hc hq h2
  have hExt := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' (hg.hasBdryLimits hc hz hq) hc hz hq
    (show (y : ℂ) ∈ Hbar by simp only [Hbar, mem_ofPred_eq, ofReal_im, le_refl])
    (WangWu.isForwardSol_of_alive hc hy)
  have e : cflow V y q = x := by
    dsimp only [gImg] at hyu
    linarith only [hyu]
  rw [e] at hExt
  change extQ V q x = (y : ℂ) at hExt
  rw [hExt, Complex.norm_real, Real.norm_of_nonneg (hD.trans hDy).le]
  exact hDy

theorem outer_exit_left {V : ℝ → ℝ} {γ : ℝ → ℂ} (hg : IsLoewnerTrace V γ) (hc : Continuous V)
    (hz : V 0 = 0) {q A D x : ℝ} (hq : 0 ≤ q) (hA : 0 < A) (ha : A ≤ D)
    (hx : edge (negV V) A q + D < -x) : D < ‖extQ V q x‖ := by
  have hD : 0 < D := hA.trans_le ha
  have hn := continuous_negV hc
  have h1 := Sec7.R5Fresh.rightImg_le_add_index hn hq ha
  have h2 : rightImg (negV V) D q < -x + negV V q := by
    unfold edge at hx
    linarith only [hx, h1, hA]
  obtain ⟨y, hDy, hy, hyu⟩ := ZhanGT4.A2X.P3.exists_alive_gImg_eq_of_rightImg_lt hn hq h2
  have hy' : Alive (fun s => -V s) (- -y) q := by
    rw [neg_neg]; exact hy
  have hExt := Sec5.Prop51H.extendFrom_eq_of_alive_neg hc hz hq (hg.hasBdryLimits hc hz hq) hy'
  have e : -rightImg (fun s => -V s) (- -y) q - V q = x := by
    rw [neg_neg]
    change -rightImg (negV V) y q - V q = x
    rw [rightImg_eq_gImg hn hq hy, hyu]
    simp only [negV]
    ring
  rw [e] at hExt
  change extQ V q x = ((-y : ℝ) : ℂ) at hExt
  rw [hExt, Complex.norm_real, norm_neg, Real.norm_of_nonneg (hD.trans hDy).le]
  exact hDy

theorem two_bands {V : ℝ → ℝ} {γ : ℝ → ℂ} (hg : IsLoewnerTrace V γ) (hc : Continuous V)
    (hz : V 0 = 0) {s q A D B : ℝ} (hs : 0 ≤ s) (hsq : s ≤ q) (hA : 0 < A) (ha : A ≤ D)
    (hB : 4 * B < D) (ht : 2 * s ≤ D ^ 2) (hw : ∀ r ∈ Set.Icc 0 s, |V r| ≤ 7 * D)
    (hout : ∀ r ∈ Set.Icc s q, 4 * B < ‖γ r‖) :
    exitBands (extQ V q) B (20 * D) (edge V A q) (-edge (negV V) A q) := by
  intro x hx
  have hD : 0 < D := hA.trans_le ha
  have hq : 0 ≤ q := hs.trans hsq
  have hn := continuous_negV hc
  have hR : x ≤ edge V A q + D := by
    by_contra h
    have := outer_exit hg hc hz hq hA ha (not_le.1 h)
    linarith only [this, hx, hB]
  have hL : -x ≤ edge (negV V) A q + D := by
    by_contra h
    have := outer_exit_left hg hc hz hq hA ha (not_le.1 h)
    linarith only [this, hx, hB]
  have hmid : incEdge V s q ≤ x ∨ x ≤ -incEdge (negV V) s q := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    obtain ⟨r, hr, he⟩ := middle_late hg hc hz hs hsq h.2 h.1
    have := hout r hr
    rw [he] at this
    exact absurd hx (not_le.2 this)
  have hcast : ∀ p : ℝ, |x - p| ≤ 20 * D → ‖(x : ℂ) - (p : ℂ)‖ ≤ 20 * D := by
    intro p h
    rwa [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases hmid with h | h
  · refine Or.inl (hcast _ (abs_le.2 ⟨?_, ?_⟩))
    · have h1 := (increment_gap hc (A := A) hs hsq).2
      have h2 := first_edge hc hz hs hA ha ht hw
      linarith only [h, h1, h2, hD]
    · linarith only [hR, hD]
  · refine Or.inr (hcast _ (abs_le.2 ⟨?_, ?_⟩))
    · linarith only [hL, hD]
    · have h1 := (increment_gap hn (A := A) hs hsq).2
      have h2 := first_edge hn (by simp [negV, hz]) hs hA ha ht fun r hr => by
        rw [negV, abs_neg]; exact hw r hr
      linarith only [h, h1, h2, hD]

theorem stage_bands {c : Stage} (hc : c ∈ IGBlueprint.Lib.N4_6Gen.Gen) {s q : ℝ≥0}
    (hq : (q : ℝ≥0∞) < c.life) (hsq : s ≤ q) {A B D : ℝ} (hA : 0 < A) (ha : A ≤ D)
    (hB : 4 * B < D) (hsmall : ∀ r ≤ s, ‖c.η r‖ ≤ D)
    (hout : ∀ r, s ≤ r → r ≤ q → 4 * B < ‖c.η r‖) :
    exitBands (extendFrom QuantumZipper.H (c.unzip q)) B (20 * D)
      (passR A c q - c.W q) (passL A c q - c.W q) := by
  have hD : 0 < D := hA.trans_le ha
  obtain ⟨r, V, γ, hr, hV, hV0, hg, heq, hγ, hun⟩ := stage_prefix hc hq
  have hsqR : (s : ℝ) ≤ q := NNReal.coe_le_coe.2 hsq
  have hgen := IGBlueprint.Lib.N4_6Gen.generated_of_mem hc
  have hcW : Continuous c.toDrive.realDriver := hc.1.1.1.comp continuous_real_toNNReal
  have hc0 : c.toDrive.realDriver 0 = 0 := by
    show c.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero]; exact hc.1.2.1
  have hsl : (s : ℝ≥0∞) < c.life := (ENNReal.coe_le_coe.2 hsq).trans_lt hq
  obtain ⟨htime, hdrv⟩ := IGBlueprint.Lib.N8_2FarPath.window_bounds (a := c) hgen hcW hc0 hsl hD
    hsmall
  have hwV : ∀ u ∈ Set.Icc (0 : ℝ) s, |V u| ≤ 7 * D := fun u hu => by
    rw [heq ⟨hu.1, hu.2.trans (hsqR.trans hr.le)⟩]; exact hdrv u hu
  have hoV : ∀ u ∈ Set.Icc (s : ℝ) q, 4 * B < ‖γ u‖ := fun u hu => by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1
    rw [hγ ⟨hu0, hu.2.trans hr.le⟩]
    refine hout _ ((Real.le_toNNReal_iff_coe_le hu0).2 hu.1) (Real.toNNReal_le_iff_le_coe.2 hu.2)
  have h := two_bands hg hV hV0 s.coe_nonneg hsqR hA ha hB htime hwV hoV
  have hqV : V q = c.W q := by
    rw [heq ⟨q.coe_nonneg, hr.le⟩]
    show c.W (Real.toNNReal q) = c.W q
    rw [Real.toNNReal_coe]
  have hR : edge V A q = passR A c q - c.W q := by
    unfold edge passR
    rw [hqV, InteractingSLE.Supp8.GB6.rightImg_congr (w := V) (w' := c.realDriver) hcW
      q.coe_nonneg fun u hu => heq ⟨hu.1, hu.2.trans hr.le⟩]
  have hL : -edge (negV V) A q = passL A c q - c.W q := by
    unfold edge passL IGBlueprint.Lib.N6_1.limg
    rw [neg_neg, InteractingSLE.Supp8.GB6.rightImg_congr (w := negV V)
      (w' := fun u => -c.realDriver u) hcW.neg q.coe_nonneg fun u hu => by
        simp only [negV]
        rw [heq ⟨hu.1, hu.2.trans hr.le⟩]]
    simp only [negV, hqV]
    ring
  rw [hR, hL] at h
  rwa [hun]

end IGBlueprint.Lib.N8_3
