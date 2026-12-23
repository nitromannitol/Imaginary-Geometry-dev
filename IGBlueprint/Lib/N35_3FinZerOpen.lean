import IGBlueprint.Lib.N35_3FinZerCurve
import IGBlueprint.Lib.N24_2_Clock
import IGBlueprint.Lib.N20_2ColD

/-!
# Node 35.3: the common window

* `tip_removed`: the tip at a time is a limit of points which are removed at any later time.
* `time_ge`: if what is removed by the time `q` lies in the window, the exit time is at least `q`.
* `exists_openings`: two valid openings with one window, whose charts differ by a given automorphism of the disk, and
  the window contains the cap of radius `(1-|c|)/50` at the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N35_3Zer

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

theorem tip_removed {W : Angle} (hW : Continuous W) (hg : ∀ t, diskGenerated W t) {t q : ℝ≥0} (htq : t < q) :
    radialTip W t ∈ closure {y : ℂ | y ∈ D ∧ y ∉ radialDomain W q} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcl : cis (W t) ∈ closure D := by
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis_one]
  have hc := (hg t).1 _ hcl
  obtain ⟨d, hd, hd'⟩ := Metric.continuousWithinAt_iff.1 hc ε hε
  obtain ⟨e, he, hsm⟩ := N35_3.hullSmall35 W hW t d hd
  set q1 : ℝ≥0 := min q (t + ⟨e, he.le⟩) with hq1
  have ht1 : t < q1 := lt_min htq (lt_add_of_pos_right _ he)
  have hex : ∃ z ∈ radialDomain W t, z ∉ radialDomain W q1 := by
    by_contra hcon
    push Not at hcon
    have h1 : radialDomain W t = radialDomain W q1 := Subset.antisymm hcon (N20_2.radialDomain_anti ht1.le)
    exact ht1.ne (N24_2.clock hW hW (hg t) (hg q1) h1).1
  obtain ⟨z, hz, hz'⟩ := hex
  have h2 := hsm t q1 ht1.le (by linarith) (by
    have : (q1 : ℝ≥0) ≤ t + ⟨e, he.le⟩ := min_le_right _ _
    exact_mod_cast NNReal.coe_le_coe.2 this) z hz hz'
  have hbij := (hg t).2.2.1
  obtain ⟨y, hy, rfl⟩ := hbij.surjOn hz
  rw [(hg t).2.2.2.1.1 hy] at h2
  have h3 := hd' (subset_closure hy) (by rw [dist_eq_norm]; exact h2)
  refine ⟨radialInv W t y, ⟨?_, fun h => hz' (N20_2.radialDomain_anti (min_le_left _ _) h)⟩, ?_⟩
  · have h4 := (hg t).2.2.2.2.2
    exact (connectedComponentIn_subset _ _ (h4 ▸ hz)).1
  · rw [dist_comm]; exact h3

/-- The exit from the window comes after every time at which only a cap in the window is removed. -/
theorem time_ge {o : Opening} (g : Geo o) {r : Radial} (h : Reg o r) {q : ℝ≥0} {δ : ℝ}
    (hcap : ∀ y ∈ D, y ∉ r.dom q → ‖y - cis o.a.w‖ < δ)
    (hwin : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖v - cis o.a.w‖ ≤ δ → ‖o.inv v‖ < o.R) : q ≤ o.time r := by
  by_contra hc
  rw [not_le] at hc
  have h1 := tip_removed h.cont h.gen hc
  have h2 : closure {y : ℂ | y ∈ D ∧ y ∉ radialDomain r.W q} ⊆ closedBall (cis o.a.w) δ :=
    closure_minimal (fun y hy => by
      rw [mem_closedBall, dist_eq_norm]; exact (hcap y hy.1 hy.2).le) isClosed_closedBall
  have h3 := h2 h1
  rw [mem_closedBall, dist_eq_norm] at h3
  have h4 := hwin _ (norm_tip_le (h.gen _)) h3
  rw [(h.exit_spec g.z_big g.R_pos).2.2.1] at h4
  exact lt_irrefl _ h4

theorem aut_closed {θ : ℝ} {c : ℂ} (hc : ‖c‖ < 1) {d : ℂ} (hd : ‖d‖ ≤ 1) : ‖aut θ c d‖ ≤ 1 := by
  have h1 : ContinuousOn (aut θ c) (closure D) := fun x hx =>
    (aut_diff hc (mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall hx))).continuousAt.continuousWithinAt
  have h2 := h1.image_closure ⟨d, by rwa [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff], rfl⟩
  exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall (closure_mono (aut_mem hc).image_subset h2))

theorem norm_f_le {o : Opening} (hz : 0 < o.z.im) {y : ℂ} (hy : 0 ≤ y.im) : ‖o.f y‖ ≤ 1 := by
  have h1 : y - star o.z ≠ 0 := sub_conj_ne' hz hy
  unfold Opening.f
  rw [norm_div, norm_mul, norm_pole hz, one_mul, div_le_one (norm_pos_iff.2 h1)]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  nlinarith [mul_nonneg hy hz.le]

/-- The change of chart carries the pole to the pole. -/
theorem pole_match {o o' : Opening} {θ : ℝ} {c : ℂ} (hc : ‖c‖ < 1) (hz : 0 < o.z.im) (hz' : 0 < o'.z.im)
    (hm : ∀ w : ℂ, 0 ≤ w.im → aut θ c (o'.f w) = o.f w) : aut θ c o'.poleImage = o.poleImage := by
  by_contra hne
  have h1 : ‖aut θ c o'.poleImage‖ ≤ 1 := aut_closed hc (norm_pole hz').le
  have h2 := inv_im hz h1 hne
  have h3 := f_inv hz hne
  rw [← hm _ h2] at h3
  have h4 := congrArg (autI θ c) h3
  rw [autI_aut hc (norm_f_le hz' h2), autI_aut hc (norm_pole hz').le] at h4
  exact f_ne_pole hz' h2 h4

theorem pole_inj (w R x : ℝ) (l : List (ℝ × ℝ × ℤ)) :
    Function.Injective fun t : ℝ => (Opening.mk ⟨w, l⟩ (t + Complex.I) R x).poleImage := by
  intro t s h
  have ht : (t : ℂ) + Complex.I ≠ 0 := fun h0 => by simpa using congrArg Complex.im h0
  have hs : (s : ℂ) + Complex.I ≠ 0 := fun h0 => by simpa using congrArg Complex.im h0
  have h1 : cis w * star ((t : ℂ) + Complex.I) / (t + Complex.I) =
      cis w * star ((s : ℂ) + Complex.I) / (s + Complex.I) := h
  rw [div_eq_div_iff ht hs, mul_assoc, mul_assoc] at h1
  have h2 := congrArg Complex.im (mul_left_cancel₀ (Complex.exp_ne_zero _ : cis w ≠ 0) h1)
  simp at h2
  linarith

/-- **The common window.** -/
theorem exists_openings {a a' : CircleWord} (ha : a.legal) (ha' : a'.legal) {θ : ℝ} {c : ℂ} (hc : ‖c‖ < 1)
    (h0 : cis a.w = aut θ c (cis a'.w)) :
    ∃ (z z' : ℂ) (R x : ℝ), (Opening.mk a z R x).valid ∧ (Opening.mk a' z' R x).valid ∧
      Match (Opening.mk a z R x) (Opening.mk a' z' R x) (aut θ c) ∧
      ∀ v : ℂ, ‖v‖ ≤ 1 → ‖v - cis a.w‖ ≤ (1 - ‖c‖)/50 → ‖(Opening.mk a z R x).inv v‖ < R := by
  set R : ℝ := (1 - ‖c‖)/50 with hR
  have hR0 : 0 < R := div_pos (by linarith) (by norm_num)
  have hR1 : R ≤ 1/50 := by rw [hR]; linarith [norm_nonneg c]
  -- a pole away from the marks
  let B : Set ℂ := range (fun i : a.Idx => cis (a.v i)) ∪ range (fun i : a'.Idx => aut θ c (cis (a'.v i)))
  have hB : B.Finite := (finite_range _).union (finite_range _)
  have hbad := hB.preimage (pole_inj a.w R 0 a.data).injOn
  obtain ⟨t, ht, htB⟩ := (Ioo_infinite (show (0:ℝ) < 1/10 by norm_num)).exists_notMem_finite hbad
  set z : ℂ := t + Complex.I with hz
  have hzi : z.im = 1 := by simp [hz]
  have hzr : z.re = t := by simp [hz]
  have hz0 : 0 < z.im := by rw [hzi]; norm_num
  let o0 := Opening.mk a z R 0
  set u := aut θ c 0 with hu
  have hun : ‖u‖ = ‖c‖ := norm_aut_zero
  set z' : ℂ := o0.inv u with hz'
  have hzD := N24_1Fin.f_inv_D (o := o0) hz0 (v := u) (by rw [D, mem_ball_zero_iff, hun]; exact hc)
  have hz'0 : 0 < z'.im := hzD.2
  let o0' := Opening.mk a' z' R 0
  obtain ⟨x, hx, hxB⟩ := (Ioo_infinite (show 3*R/2 < 2*R by linarith)).exists_notMem_finite
    ((finite_marks o0.word).union (finite_marks o0'.word))
  have hm : ∀ w : ℂ, 0 ≤ w.im → aut θ c ((Opening.mk a' z' R x).f w) = (Opening.mk a z R x).f w :=
    fun w hw => chart_match hc a a' z R x hz0 h0 hw
  have hP : ∀ i, cis (a.v i) ≠ (Opening.mk a z R x).poleImage := fun i h =>
    htB (Or.inl ⟨i, h⟩)
  have hpole := pole_match (o := Opening.mk a z R x) (o' := Opening.mk a' z' R x) hc hz0 hz'0 hm
  have hP' : ∀ i, cis (a'.v i) ≠ (Opening.mk a' z' R x).poleImage := fun i h =>
    htB (Or.inr ⟨i, by
      show aut θ c (cis (a'.v i)) = (Opening.mk a z R x).poleImage
      rw [h, hpole]⟩)
  have hxa : |x| ∈ Ioo (3*R/2) (2*R) := by rwa [abs_of_pos (by linarith [hx.1])]
  -- the height of the second pole point
  have hq : (1 - ‖c‖)/2 ≤ z'.im := by
    have h1 : ‖o0.f z'‖ = ‖c‖ := by rw [hzD.1, hun]
    have h2 : z' - star z ≠ 0 := sub_conj_ne' hz0 hz'0.le
    have h3 : ‖z' - z‖ = ‖c‖ * ‖z' - star z‖ := by
      rw [← h1]
      show _ = ‖o0.poleImage * (z' - z)/(z' - star z)‖ * _
      rw [norm_div, norm_mul, norm_pole (o := o0) hz0, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h2)]
    have h4 : Complex.normSq (z' - z) = ‖c‖^2 * Complex.normSq (z' - star z) := by
      rw [Complex.normSq_eq_norm_sq, h3, mul_pow, Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, hzi, hzr] at h4
    have hc0 := norm_nonneg c
    have hc2 : ‖c‖^2 < 1 := pow_lt_one₀ hc0 hc two_ne_zero
    have h5 : (1 - z'.im)^2 ≤ (‖c‖*(1 + z'.im))^2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hc2.le) (mul_self_nonneg (z'.re - t))]
    have h6 := abs_le_of_sq_le_sq' h5 (mul_nonneg hc0 (by linarith))
    nlinarith [h6.2]
  have hv : (Opening.mk a z R x).valid :=
    ⟨ha, hR0, by show 8*R < z.im; rw [hzi]; linarith, hP, hxa, fun h => hxB (Or.inl h)⟩
  have hv' : (Opening.mk a' z' R x).valid :=
    ⟨ha', hR0, by show 8*R < z'.im; linarith, hP', hxa, fun h => hxB (Or.inr h)⟩
  refine ⟨z, z', R, x, hv, hv', ⟨geo_of_valid hv, geo_of_valid hv', hm, fun d hd =>
    aut_diff hc (mem_ball_zero_iff.1 hd).le⟩, fun v hv1 hvd => ?_⟩
  -- the cap at the tip in the window
  set P := (Opening.mk a z R x).poleImage with hPdef
  have hzn0 : z ≠ 0 := fun h => by rw [h] at hz0; simp at hz0
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hzn0
  have hzsq : ‖z‖^2 = t^2 + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hzi, hzr]; ring
  have hzle : ‖z‖^2 ≤ 1.01 := by rw [hzsq]; nlinarith [ht.1, ht.2]
  have hzle' : ‖z‖ ≤ 1.01 := by nlinarith
  have hPz : P * z = cis a.w * conj z := poleImage_conj (Opening.mk a z R x) hz0
  have h1 : ‖cis a.w - P‖ = 2/‖z‖ := by
    have e : cis a.w - P = cis a.w * (2 * Complex.I) / z := by
      rw [eq_div_iff hzn0, sub_mul, hPz, ← mul_sub, Complex.sub_conj, hzi]; push_cast; ring
    rw [e, norm_div, norm_mul, norm_cis_one, norm_mul, Complex.norm_I]; norm_num
  have h2 : 2/‖z‖ - R ≤ ‖v - P‖ := by
    have := norm_sub_norm_le (cis a.w - P) (cis a.w - v)
    rw [show cis a.w - P - (cis a.w - v) = v - P by ring, h1, norm_sub_rev (cis a.w) v] at this
    linarith
  have h3 : ‖z‖ * R < R * (2/‖z‖ - R) := by
    have h4 : ‖z‖ < 2/‖z‖ - R := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hzn]
      nlinarith
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left h4 hR0
  have h5 : 0 < ‖v - P‖ := by
    have : 0 < 2/‖z‖ - R := by
      by_contra hc'
      rw [not_lt] at hc'
      nlinarith [mul_pos hzn hR0, mul_nonneg hR0.le (neg_nonneg.2 hc')]
    linarith
  show ‖(v * star z - P * z)/(v - P)‖ < R
  rw [hPz, ← Complex.star_def, ← sub_mul, norm_div, norm_mul, norm_star, div_lt_iff₀ h5]
  calc ‖v - cis a.w‖ * ‖z‖ ≤ R * ‖z‖ := mul_le_mul_of_nonneg_right hvd hzn.le
    _ = ‖z‖ * R := mul_comm _ _
    _ < R * (2/‖z‖ - R) := h3
    _ ≤ R * ‖v - P‖ := mul_le_mul_of_nonneg_left h2 hR0.le

end IGBlueprint.Lib.N35_3Zer
