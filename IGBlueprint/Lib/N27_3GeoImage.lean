import IGBlueprint.Lib.N27_3SlitChart
import InteractingSLE.Spec.Sec2.MartingaleFinalImage
import InteractingSLE.WangWu.SideValues
import InteractingSLE.Spec.Sec7.Lemma76EJunction
import QuantumZipper.Proofs.RS.RealAlive
import QuantumZipper.Proofs.Zipper.F1Side

/-! A boundary point of the slit chart which the chart sends into the open half
plane lies strictly below the right image of the starting point, for node 27.3. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology Complex
open scoped NNReal

namespace IGBlueprint.Lib.N27_3
open QuantumZipper InteractingSLE InteractingSLE.MartChar.RealFlow

/-- Past the right image of the start the signed driving function has an alive
point at every value of the centred forward map. -/
theorem exists_alive_cflow {V : ℝ → ℝ} (hV : Continuous V) {t c : ℝ} (ht : 0 ≤ t)
    (hc : rightImg V 0 t - V t < c) : ∃ z, 0 < z ∧ Alive V z t ∧ cflow V z t = c := by
  have htt : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  obtain ⟨y0, hy0, hal, hlt⟩ := exists_lt_of_rightImg_lt (w := V) (x := 0) (t := t)
    (c := c + V t) hV ht (by linarith)
  have hc0 : cflow V y0 t < c := by
    simp only [gImg] at hlt
    linarith
  set y1 : ℝ := max (y0 + 1) (c + V t + 1) with hy1
  have h01 : y0 ≤ y1 := (by linarith : y0 ≤ y0 + 1).trans (le_max_left _ _)
  have hal' : ∀ y, y0 ≤ y → Alive V y t := fun y hy => hal.of_le hV hy ht
  have hge : y1 ≤ gImg V y1 t := by
    have hal1 := hal' y1 h01
    rw [hal1.gImg_eq hV htt]
    have : 0 ≤ ∫ r in (0 : ℝ)..t, 2 / cflow V y1 r :=
      intervalIntegral.integral_nonneg ht fun r hr =>
        div_nonneg (by norm_num) (hal1.cflow_pos hV hr).le
    linarith
  have hc1 : c < cflow V y1 t := by
    have hb : c + V t + 1 ≤ y1 := le_max_right _ _
    simp only [gImg] at hge
    linarith
  have hlip : LipschitzOnWith 1 (fun y => cflow V y t) (Icc y0 y1) := by
    refine LipschitzOnWith.of_le_add fun a ha b hb => ?_
    rcases lt_trichotomy a b with hab | hab | hab
    · have h := (cflow_lt_and_sub_le hV (hal' a ha.1) hab ht htt).1
      linarith [dist_nonneg (x := a) (y := b)]
    · subst hab
      linarith [dist_self a]
    · have h := (cflow_lt_and_sub_le hV (hal' b hb.1) hab ht htt).2
      have hd : a - b ≤ dist a b := le_abs_self _
      linarith
  obtain ⟨z, hz, hzc⟩ := intermediate_value_Icc h01 hlip.continuousOn
    (show c ∈ Icc (cflow V y0 t) (cflow V y1 t) from ⟨hc0.le, hc1.le⟩)
  exact ⟨z, hy0.trans_le hz.1, hal' z hz.1, hzc⟩

/-- The chart is real at every value of the centred forward map of an alive
real point. -/
theorem chart_im_of_alive {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {q x0 w : ℝ}
    (hq : 0 ≤ q) (hx0 : x0 ≠ 0) (halive : ∃ u, IsForwardSol W (x0 : ℂ) q u)
    (hw : fwdMap W q x0 = (w : ℂ))
    (hΦc : ContinuousOn (extendFrom H (fwdMapInv W q)) {z : ℂ | 0 ≤ z.im}) :
    (extendFrom H (fwdMapInv W q) (w : ℂ)).im = 0 := by
  obtain ⟨σ, φ, r, hσ, hr, hφ, hinv, -, -⟩ := slit_chart hW hW0 hq hx0 halive
  have hσw : σ = w := by
    exact_mod_cast hσ.symm.trans hw
  subst hσw
  set Φ := extendFrom H (fwdMapInv W q) with hΦ
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have hinv' : ∀ u ∈ H, fwdMapInv W q u = φ (u - (σ : ℂ)) + (x0 : ℂ) := by
    intro u hu
    have hu' : u - (σ : ℂ) ∈ H := by
      change 0 < (u - (σ : ℂ)).im
      simpa using (show 0 < u.im from hu)
    rw [hinv _ hu', sub_add_cancel]
  have hφd : ∀ z ∈ H ∪ Metric.ball (0 : ℂ) r, ContinuousAt φ z := fun z hz =>
    (hφ.diff.differentiableAt ((hHo.union isOpen_ball).mem_nhds hz)).continuousAt
  have hcontH : ∀ u ∈ H, ContinuousAt (fwdMapInv W q) u := by
    intro u hu
    have hu' : u - (σ : ℂ) ∈ H := by
      change 0 < (u - (σ : ℂ)).im
      simpa using (show 0 < u.im from hu)
    have h1 : ContinuousAt (fun v => φ (v - (σ : ℂ)) + (x0 : ℂ)) u :=
      ((hφd _ (Or.inl hu')).comp (f := fun v : ℂ => v - (σ : ℂ)) (by fun_prop)).add
        continuousAt_const
    exact h1.congr (Filter.eventuallyEq_of_mem (hHo.mem_nhds hu) fun v hv => (hinv' v hv).symm)
  have hΦH : ∀ u ∈ H, Φ u = fwdMapInv W q u := fun u hu =>
    extendFrom_eq (subset_closure hu) ((hcontH u hu).continuousWithinAt)
  have hmaps : MapsTo (fun ω : ℂ => ω + (σ : ℂ)) H H := by
    intro ω hω
    change 0 < (ω + (σ : ℂ)).im
    simpa using (show 0 < ω.im from hω)
  have hne : (𝓝[H] (0 : ℂ)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    have : (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
      rw [Complex.closure_setOf_lt_im]
      simp
    exact this
  have h1 : Tendsto (fun ω : ℂ => Φ (ω + (σ : ℂ))) (𝓝[H] 0) (𝓝 (x0 : ℂ)) := by
    have h0 : Tendsto (fun ω : ℂ => φ ω + (x0 : ℂ)) (𝓝[H] 0) (𝓝 (x0 : ℂ)) := by
      have := ((hφd 0 (Or.inr (mem_ball_self hr))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := H))).add_const (x0 : ℂ)
      simpa [hφ.zero] using this
    refine h0.congr' (eventually_nhdsWithin_of_forall fun ω hω => ?_)
    have hm : ω + (σ : ℂ) ∈ H := hmaps hω
    show φ ω + (x0 : ℂ) = Φ (ω + (σ : ℂ))
    rw [hΦH _ hm, hinv' _ hm, add_sub_cancel_right]
  have h2 : Tendsto (fun ω : ℂ => Φ (ω + (σ : ℂ))) (𝓝[H] 0) (𝓝 (Φ (σ : ℂ))) := by
    have hcw : ContinuousWithinAt Φ {z : ℂ | 0 ≤ z.im} (σ : ℂ) :=
      hΦc _ (show 0 ≤ ((σ : ℂ)).im by simp)
    refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun ω : ℂ => ω + (σ : ℂ)) (𝓝 0) (𝓝 (0 + (σ : ℂ))) :=
        tendsto_id.add_const _
      rw [zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun ω hω => ?_
      have h := hmaps hω
      change 0 < (ω + (σ : ℂ)).im at h
      exact h.le
  rw [tendsto_nhds_unique h2 h1, Complex.ofReal_im]

/-- The right image of the start lies before the value at every alive point on the
signed side. -/
theorem rightImg_sub_le {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {q X σ s : ℝ}
    (hq : 0 ≤ q) (hs : s = 1 ∨ s = -1) (hX : 0 < s * X) {u : ℝ → ℂ}
    (hu : IsForwardSol W (X : ℂ) q u) (huq : u q = (σ : ℂ)) :
    rightImg (fun r => s * W r) 0 q - s * W q ≤ s * σ := by
  have hV : Continuous fun r => s * W r := continuous_const.mul hW
  have hv : ∃ v, IsForwardSol (fun r => s * W r) ((s * X : ℝ) : ℂ) q v ∧
      v q = ((s * σ : ℝ) : ℂ) := by
    rcases hs with rfl | rfl
    · refine ⟨u, ?_, by rw [one_mul]; exact huq⟩
      have hVW : (fun r => (1 : ℝ) * W r) = W := funext fun r => one_mul _
      rw [hVW, one_mul]
      exact hu
    · refine ⟨fun t => -u t, ?_, by simp [huq]⟩
      have hVW : (fun r => (-1 : ℝ) * W r) = fun r => -W r := funext fun r => neg_one_mul _
      rw [hVW, neg_one_mul, Complex.ofReal_neg]
      exact QuantumZipper.RS.isForwardSol_neg hu
  obtain ⟨v, hv, hvq⟩ := hv
  have hal : Alive (fun r => s * W r) (s * X) q :=
    InteractingSLE.Sec7.Lemma76E.alive_of_isForwardSol hV hq
      (show s * W 0 < s * X by rw [hW0, mul_zero]; exact hX) hv
  have h1 := rightImg_le_gImg (x := 0) hV hq hX hal
  have h2 : cflow (fun r => s * W r) (s * X) q = s * σ := by
    have h3 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol
      (InteractingSLE.WangWu.isForwardSol_of_alive hV hal) (t := q) ⟨hq, le_rfl⟩
    have h4 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv (t := q) ⟨hq, le_rfl⟩
    exact_mod_cast (h3.symm.trans (h4.trans hvq))
  simp only [gImg] at h1
  linarith

/-- A real point which the chart sends into the open half plane lies strictly
below the right image of the start, in the signed coordinate. -/
theorem image_lt_rightImg {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hΦc : ContinuousOn (extendFrom H (fwdMapInv W q)) {z : ℂ | 0 ≤ z.im}) {y : ℝ}
    (hy : 0 < (extendFrom H (fwdMapInv W q) (y : ℂ)).im) :
    s * y < rightImg (fun r => s * W r) 0 q - s * W q := by
  by_contra hcon
  push Not at hcon
  set Φ := extendFrom H (fwdMapInv W q) with hΦ
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hV : Continuous fun r => s * W r := continuous_const.mul hW
  have hzero : ∀ w : ℝ, rightImg (fun r => s * W r) 0 q - s * W q < s * w →
      (Φ (w : ℂ)).im = 0 := by
    intro w hw
    obtain ⟨z, hz0, hal, hzc⟩ := exists_alive_cflow (V := fun r => s * W r) hV hq hw
    have hsol : ∃ u, IsForwardSol W ((s * z : ℝ) : ℂ) q u ∧ u q = (w : ℂ) := by
      rcases hs with rfl | rfl
      · have hVW : (fun r => (1 : ℝ) * W r) = W := funext fun r => one_mul _
        rw [hVW] at hal hzc
        rw [one_mul] at hzc
        refine ⟨fun r => (cflow W z r : ℂ), ?_, by simp [hzc]⟩
        rw [one_mul]
        exact InteractingSLE.WangWu.isForwardSol_of_alive hW hal
      · have hVW : (fun r => (-1 : ℝ) * W r) = fun r => -W r := funext fun r => neg_one_mul _
        rw [hVW] at hal hzc
        have hzc' : cflow (fun r => -W r) z q = -w := by rw [hzc]; ring
        refine ⟨fun r => -(cflow (fun r => -W r) z r : ℂ), ?_, by simp [hzc']⟩
        rw [neg_one_mul, Complex.ofReal_neg]
        exact InteractingSLE.WangWu.isForwardSol_neg_of_alive hW hal
    obtain ⟨u, hu, huq⟩ := hsol
    have hfwd : fwdMap W q ((s * z : ℝ) : ℂ) = (w : ℂ) :=
      (QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨hq, le_rfl⟩).trans huq
    have hx0 : s * z ≠ 0 := by
      rcases hs with rfl | rfl <;> intro h <;> linarith
    exact chart_im_of_alive hW hW0 hq hx0 ⟨u, hu⟩ hfwd hΦc
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let wn : ℕ → ℝ := fun n => y + s * (1 / ((n : ℝ) + 1))
  have hwn : ∀ n, (Φ (wn n : ℂ)).im = 0 := by
    intro n
    apply hzero
    have h1 : s * wn n = s * y + 1 / ((n : ℝ) + 1) := by
      simp only [wn]
      rw [mul_add, ← mul_assoc, hss, one_mul]
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [h1]
    linarith
  have hlim : Tendsto wn atTop (𝓝 y) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s
    have h' := h.const_add y
    rw [mul_zero, add_zero] at h'
    exact h'
  have hΦlim : Tendsto (fun n => Φ (wn n : ℂ)) atTop (𝓝 (Φ (y : ℂ))) := by
    have hcw : ContinuousWithinAt Φ {z : ℂ | 0 ≤ z.im} (y : ℂ) :=
      hΦc _ (show 0 ≤ ((y : ℂ)).im by simp)
    refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(Complex.continuous_ofReal.tendsto y).comp hlim, Eventually.of_forall fun n => ?_⟩)
    show 0 ≤ ((wn n : ℂ)).im
    simp
  have him : Tendsto (fun n => (Φ (wn n : ℂ)).im) atTop (𝓝 (Φ (y : ℂ)).im) :=
    (Complex.continuous_im.tendsto _).comp hΦlim
  simp only [hwn] at him
  exact hy.ne' (tendsto_nhds_unique him tendsto_const_nhds)

end IGBlueprint.Lib.N27_3
