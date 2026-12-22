import IGBlueprint.Lib.N11_1FinDat

/-! # Node 11.1: the means of two charts in a gate -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinDec
open QuantumZipper (H)

namespace IGBlueprint.Lib.N11_1FinRail

variable {D D' : Set ℂ} {N N' F P P' : ℂ → ℂ} {a a' : ℂ → ℝ}
variable {b b' : ℂ → ℝ} {B c : ℝ} {Bad Bad' : Finset ℝ} {h h' : ℝ → ℝ}

/-- The rails carry matching readings away from the exceptional points. -/
structure Rails (P P' : ℂ → ℂ) (Bad Bad' : Finset ℝ) (h h' : ℝ → ℝ) (c : ℝ) : Prop where
  good : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = 1) → (P p).re ∉ Bad ∧ (P' p).re ∉ Bad' ∧
    h (P p).re = h' (P' p).re
  top : c ≠ 0 → ∀ x ∈ J, ((P (x + Complex.I)).re < (P q).re ↔ (P' (x + Complex.I)).re < (P' q).re)

/-- The mean on the gate. -/
def mn (c : ℝ) (P : ℂ → ℂ) (b a : ℂ → ℝ) (z : ℂ) : ℝ := b (P z) - c * a z

theorem mn_eq (z : ℂ) : mn c P b a z = be c P b (P z) - c * (a z - 2 * (P z - P q).arg) := by
  unfold mn be
  ring

theorem rail_ne_q (hP : Rail P) {p : ℂ} (hp : p.re ∈ J) (hr : p.im = 0 ∨ p.im = 1) (hq : p ≠ q) :
    (P p).re ≠ (P q).re := fun e => by
  have hpt : p ∈ tall := ⟨hp, by rcases hr with h | h <;> rw [h] <;> norm_num⟩
  refine hq (hP.inj hpt q_low (Complex.ext e ?_))
  rw [hP.real p hp hr, hP.real q q_low.1 (Or.inl (by simp [q]))]

/-- The turned lift has the same boundary values for all maps. -/
theorem turned_lim (hP : Rail P) (ha : Lft P a) {p : ℂ} (hp : |p.re| < 7 / 2)
    (hr : p.im = 0 ∨ p.im = 1) : Tendsto (fun z => a z - 2 * (P z - P q).arg) (𝓝[box J 0 1] p)
      (𝓝 (if p.im = 0 then -(2 * Real.pi) else -Real.pi)) := by
  have hpJ : p.re ∈ J := mem_J.2 (hp.trans (by norm_num))
  have hpt : p ∈ tall := ⟨hpJ, by rcases hr with h | h <;> rw [h] <;> norm_num⟩
  have hpq : p ≠ q := fun e => by
    rw [e, q, Complex.ofReal_re, abs_of_pos (by norm_num)] at hp
    exact lt_irrefl _ hp
  have hne := rail_ne_q hP hpJ hr hpq
  have hPp : P p = ((P p).re : ℂ) :=
    Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact hP.real p hpJ hr)
  have h1 : Tendsto (fun z => P z - P q) (𝓝[box J 0 1] p) (𝓝[{z : ℂ | 0 ≤ z.im}] (P p - P q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((hP.cont p hpt).mono box_tall).sub_const _, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using (up_mem hP hz).le
  have h3 : P p - P q = (((P p).re - (P q).re : ℝ) : ℂ) := by
    conv_lhs => rw [Pq_real hP, hPp]
    push_cast
    ring
  have h6 : (P p - P q).im = 0 := by rw [h3, Complex.ofReal_im]
  have key : Tendsto (fun z => (P z - P q).arg) (𝓝[box J 0 1] p)
      (𝓝 (if (P p).re < (P q).re then Real.pi else 0)) := by
    rcases lt_or_gt_of_ne hne with h4 | h4
    · rw [ite_eq_left h4]
      have h5 : (P p - P q).re < 0 := by
        rw [h3, Complex.ofReal_re]
        linarith
      have := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h5 h6).tendsto.comp h1
      rwa [Complex.arg_eq_pi_iff.2 ⟨h5, h6⟩] at this
    · rw [ite_eq_right (not_lt.2 h4.le)]
      have h5 : 0 < (P p - P q).re := by
        rw [h3, Complex.ofReal_re]
        linarith
      have := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h5))).tendsto.comp
        (tendsto_nhds_of_tendsto_nhdsWithin h1)
      rwa [Complex.arg_eq_zero_iff.2 ⟨h5.le, h6⟩] at this
  rcases hr with hr | hr
  · have hpr : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [hr])
    have h7 : (P p).re < (P q).re := by
      have := hP.mono hpJ q_mem (abs_lt.1 hp).2
      rwa [← hpr] at this
    rw [ite_eq_left h7] at key
    have h8 := ha.rail p.re hpJ
    rw [← hpr] at h8
    have := h8.sub (key.const_mul 2)
    rwa [zero_sub, show -(2 * Real.pi) = if p.im = 0 then -(2 * Real.pi) else -Real.pi by
      rw [ite_eq_left hr]] at this
  · have hpr : p = (p.re : ℂ) + Complex.I := Complex.ext (by simp) (by simp [hr])
    have h8 := ha.top hP q_mem hpJ
    rw [← hpr, show (((7 / 2 : ℝ) : ℝ) : ℂ) = q from rfl] at h8
    have h9 := h8.sub (key.const_mul 2)
    convert h9 using 2
    rw [ite_eq_right (by rw [hr]; norm_num)]
    split_ifs <;> ring

theorem be_rail (hP : Rail P) (hb : Dat b B Bad h) {p : ℂ} (hp : p.re ∈ J)
    (hr : p.im = 0 ∨ p.im = 1) (hq : p ≠ q) (hBad : (P p).re ∉ Bad) :
    Tendsto (fun z => be c P b (P z)) (𝓝[box J 0 1] p) (𝓝 (bv c P h (P p).re)) := by
  have hpt : p ∈ tall := ⟨hp, by rcases hr with h | h <;> rw [h] <;> norm_num⟩
  have hPp : P p = ((P p).re : ℂ) :=
    Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact hP.real p hp hr)
  refine (be_lim hP hb hBad (rail_ne_q hP hp hr hq)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · rw [← hPp]
    exact (hP.cont p hpt).mono box_tall
  · filter_upwards [self_mem_nhdsWithin] with z hz using hP.up z hz

theorem Rails.bv (hP : Rail P) (hP' : Rail P') (hR : Rails P P' Bad Bad' h h' c) {p : ℂ}
    (hp : p.re ∈ J) (hr : p.im = 0 ∨ p.im = 1) : bv c P h (P p).re = N11_1FinRail.bv c P' h' (P' p).re := by
  rw [N11_1FinRail.bv, N11_1FinRail.bv, (hR.good p hp hr).2.2]
  by_cases hc : c = 0
  · simp [hc]
  congr 1
  refine if_congr ?_ rfl rfl
  rcases hr with hr | hr
  · have hpr : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [hr])
    have key : ∀ {Q : ℂ → ℂ}, Rail Q → ((Q p).re < (Q q).re ↔ p.re < 7 / 2) := fun {Q} hQ => by
      constructor
      · intro h1
        by_contra h2
        rcases eq_or_lt_of_le (not_lt.1 h2) with h3 | h3
        · have : p = q := by rw [hpr, ← h3, q]
          rw [this] at h1
          exact lt_irrefl _ h1
        · have h4 := hQ.mono q_mem hp h3
          rw [← hpr] at h4
          exact lt_asymm h1 h4
      · intro h1
        have h4 := hQ.mono hp q_mem h1
        rwa [← hpr] at h4
    rw [key hP, key hP']
  · have hpr : p = (p.re : ℂ) + Complex.I := Complex.ext (by simp) (by simp [hr])
    rw [hpr]
    exact hR.top hc _ hp

theorem v2_rail (hP : Rail P) (hP' : Rail P') (hb : Dat b B Bad h) (hb' : Dat b' B Bad' h')
    (hR : Rails P P' Bad Bad' h h' c) {p : ℂ} (hp : p.re ∈ J) (hr : p.im = 0 ∨ p.im = 1)
    (hq : p ≠ q) : Tendsto (fun z => be c P b (P z) - be c P' b' (P' z)) (𝓝[box J 0 1] p) (𝓝 0) := by
  have h1 := hR.good p hp hr
  have h2 := (be_rail (c := c) hP hb hp hr hq h1.1).sub (be_rail (c := c) hP' hb' hp hr hq h1.2.1)
  rwa [hR.bv hP hP' hp hr, sub_self] at h2

theorem mb_J : mb ⊆ box J 0 1 := box_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) 0 1

theorem lft_harm (hP : Rail P) (ha : Lft P a) : HarmonicOnNhd a (box J 0 1) := fun z hz => by
  have hO := isOpen_box isOpen_J 0 1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO z hz
  have hz0 := (ha.arg z hz).1
  have hdc : ContinuousAt (deriv P) z :=
    ((hP.diff.deriv hO).differentiableAt (hO.mem_nhds hz)).continuousAt
  -- turn the derivative at the point to the positive axis
  set e : ℂ := (deriv P z)⁻¹ with he
  have hsl : ∀ᶠ w in 𝓝 z, e * deriv P w ∈ Complex.slitPlane := by
    refine (continuousAt_const.mul hdc).eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    show e * deriv P z ∈ Complex.slitPlane
    rw [he, inv_mul_cancel₀ hz0]
    exact Complex.one_mem_slitPlane
  obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.1 hsl
  set S := ball z (min r r') with hS
  have hSO : S ⊆ box J 0 1 := (ball_subset_ball (min_le_left _ _)).trans hball
  have hSs : ∀ w ∈ S, e * deriv P w ∈ Complex.slitPlane := fun w hw =>
    hball' (ball_subset_ball (min_le_right _ _) hw)
  have hAn : ∀ w ∈ S, AnalyticAt ℂ (fun w => Complex.log (e * deriv P w)) w := fun w hw =>
    (analyticAt_const.mul ((hP.diff.deriv hO).analyticAt (hO.mem_nhds (hSO hw)))).clog (hSs w hw)
  have hzS : z ∈ S := mem_ball_self (lt_min hr hr')
  have hconst : ∀ w ∈ S, a w = a z + (Complex.log (e * deriv P w)).im := fun w hw => by
    have h1 := N11_1FinCyc.lift_eq (S := S) (convex_ball z _).isPreconnected (w := deriv P)
      (a := a) (b := fun w => a z + (Complex.log (e * deriv P w)).im) (ha.cont.mono hSO)
      (continuousOn_const.add (Complex.continuous_im.comp_continuousOn fun v hv =>
        (hAn v hv).continuousAt.continuousWithinAt)) (fun v hv => ha.arg v (hSO hv))
      (fun v hv => by
        have h2 := (ha.arg z hz).mul (isArg_exp (Complex.log (e * deriv P v)))
        rwa [Complex.exp_log (Complex.slitPlane_ne_zero (hSs v hv)), ← mul_assoc, he,
          mul_inv_cancel₀ hz0, one_mul] at h2) hw hzS
    have h3 : (Complex.log (e * deriv P z)).im = 0 := by
      rw [he, inv_mul_cancel₀ hz0]
      simp
    simp only [h3, add_zero, sub_self] at h1
    linarith
  have h4 : HarmonicAt (fun w => a z + (Complex.log (e * deriv P w)).im) z :=
    (harmonicAt_const _).add (hAn z hzS).harmonicAt_im
  refine (harmonicAt_congr_nhds ?_).2 h4
  filter_upwards [isOpen_ball.mem_nhds hzS] with w hw using hconst w hw

theorem mn_harm (hP : Rail P) (ha : Lft P a) (hb : Dat b B Bad h) :
    HarmonicOnNhd (mn c P b a) (box J 0 1) := fun z hz =>
  (IGBlueprint.Lib.N4_1.harmonicAt_comp (hb.harm (P z) (hP.up z hz))
    (hP.diff.analyticAt ((isOpen_box isOpen_J 0 1).mem_nhds hz))).sub
    ((lft_harm hP ha z hz).const_smul (c := c))

theorem mn_rail (hP : Rail P) (hP' : Rail P') (ha : Lft P a) (ha' : Lft P' a') (hb : Dat b B Bad h)
    (hb' : Dat b' B Bad' h') (hR : Rails P P' Bad Bad' h h' c) {p : ℂ} (hp : |p.re| < 7 / 2)
    (hr : p.im = 0 ∨ p.im = 1) :
    Tendsto (fun z => mn c P b a z - mn c P' b' a' z) (𝓝[box J 0 1] p) (𝓝 0) := by
  have hpJ : p.re ∈ J := mem_J.2 (hp.trans (by norm_num))
  have hpq : p ≠ q := fun e => by
    rw [e, q, Complex.ofReal_re, abs_of_pos (by norm_num)] at hp
    exact lt_irrefl _ hp
  have h1 := v2_rail hP hP' hb hb' hR hpJ hr hpq
  have h2 := ((turned_lim hP ha hp hr).sub (turned_lim hP' ha' hp hr)).const_mul c
  rw [sub_self, mul_zero] at h2
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun z => ?_
  rw [mn_eq, mn_eq]
  ring

/-- **The means differ by a bounded function which vanishes on the rails.** -/
theorem mn_bounded (hP : Rail P) (hP' : Rail P') (ha : Lft P a) (ha' : Lft P' a')
    (hb : Dat b B Bad h) (hb' : Dat b' B Bad' h') (hR : Rails P P' Bad Bad' h h' c) :
    Van (2 * B + 2 * |c| * KR) fun z => mn c P b a z - mn c P' b' a' z where
  harm z hz := (mn_harm hP ha hb z (mb_J hz)).sub (mn_harm hP' ha' hb' z (mb_J hz))
  le z hz := by
    have hx : |z.re| ≤ 18 / 5 := (abs_lt.2 hz.1).le.trans (by norm_num)
    have e1 := hb.le (P z) (hP.up z (mb_J hz))
    have e2 := hb'.le (P' z) (hP'.up z (mb_J hz))
    have e3 := mul_le_mul_of_nonneg_left (ha.le hP (mb_J hz) hx) (abs_nonneg c)
    have e4 := mul_le_mul_of_nonneg_left (ha'.le hP' (mb_J hz) hx) (abs_nonneg c)
    rw [← abs_mul] at e3 e4
    rw [mn, mn]
    refine (abs_sub _ _).trans ?_
    have e5 := abs_sub (b (P z)) (c * a z)
    have e6 := abs_sub (b' (P' z)) (c * a' z)
    linarith
  rail p hp hr := (mn_rail hP hP' ha ha' hb hb' hR (hp.trans (by norm_num)) hr).mono_left
    (nhdsWithin_mono _ mb_J)

end IGBlueprint.Lib.N11_1FinRail
