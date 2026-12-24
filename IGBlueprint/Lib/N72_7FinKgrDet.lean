import IGBlueprint.Lib.N72_7FinKgrMrk

/-!
# Node 72.7, `GridP`: one cell of time, not random

`Drv`: the equations of the gap `T` and the driver `w`, with `β = √K B`. In a cell `[b,a]` with a zero `s` of `T`, the gap at
`b`, and at `a` the gap and the left gap of a point which is close at time `s`, are at most `D (e + O)`: here `e² = a - b` and
`O` bounds the increments of `β` in the cell (last time below `e`, then the drift is small). `mem_sv`: so the increments
after `a` are in the event of `SurvP`, with the start `M` for the left gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ksi.Kgr

/-- The gap and the driver. -/
structure Drv (c ρ : ℝ) (w T β : ℝ → ℝ) : Prop where
  Tc : Continuous T
  wc : Continuous w
  Tnn : ∀ s, 0 ≤ T s
  int : ∀ s t, 0 ≤ s → 0 ≤ t → IntervalIntegrable (fun r => (T r)⁻¹) volume s t
  eT : ∀ s t, 0 ≤ s → 0 ≤ t → T t = T s + c * (∫ r in s..t, (T r)⁻¹) - (β t - β s)
  ew : ∀ s t, 0 ≤ s → 0 ≤ t → w t = w s - ρ * (∫ r in s..t, (T r)⁻¹) + (β t - β s)

/-- The last time below a level. -/
theorem last_le {X : ℝ → ℝ} {p q e : ℝ} (hX : ContinuousOn X (Icc p q)) (hpq : p ≤ q) (h : X p ≤ e) :
    ∃ r ∈ Icc p q, X r ≤ e ∧ ∀ u ∈ Ioc r q, e < X u := by
  have h1 : IsCompact {r ∈ Icc p q | X r ≤ e} := isCompact_Icc.of_isClosed_subset (hX.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (sep_subset _ _)
  obtain ⟨r, hr, hr'⟩ := h1.exists_isGreatest ⟨p, ⟨le_rfl, hpq⟩, h⟩
  refine ⟨r, hr.1, hr.2, fun u hu => ?_⟩
  by_contra h2
  exact absurd (hr' ⟨⟨hr.1.1.trans hu.1.le, hu.2⟩, not_lt.1 h2⟩) (not_le.2 hu.1)

theorem int_inv_le {X : ℝ → ℝ} {r q e : ℝ} (he : 0 < e) (hrq : r ≤ q) (h : ∀ u ∈ Ioc r q, e < X u) : ∫ u in r..q, (X u)⁻¹ ≤ (q - r) / e := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := q) (f := fun u => (X u)⁻¹) (C := e⁻¹) (fun u hu => by
    rw [uIoc_of_le hrq] at hu
    have := h u hu
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (he.trans this))]
    exact inv_anti₀ he this.le)
  rw [abs_of_nonneg (sub_nonneg.2 hrq)] at h1
  refine (le_abs_self _).trans (h1.trans (le_of_eq ?_))
  rw [div_eq_inv_mul]

theorem Drv.J_nonneg {c ρ : ℝ} {w T β : ℝ → ℝ} (h : Drv c ρ w T β) {s t : ℝ} (hst : s ≤ t) : 0 ≤ ∫ r in s..t, (T r)⁻¹ :=
  intervalIntegral.integral_nonneg hst fun r _ => inv_nonneg.2 (h.Tnn r)

/-- The constant of a cell. -/
def Dc (c ρ : ℝ) : ℝ := 4 + c + |ρ| * ((2 + c) / c)

theorem Dc_pos {c ρ : ℝ} (hc : 0 < c) : 0 < Dc c ρ := by unfold Dc; positivity

/-- The left gap of the point `y` seen from the time `s`. -/
def dv (w : ℝ → ℝ) (s : ℝ) : ℝ → ℝ := fun r => -(w (s + r) - w s)

theorem cont_dv {w : ℝ → ℝ} (hw : Continuous w) (s : ℝ) : Continuous (dv w s) := by unfold dv; fun_prop

variable {c ρ : ℝ} {w T β : ℝ → ℝ}

/-- **The bounds in one cell.** -/
theorem Drv.bounds (h : Drv c ρ w T β) (hc : 0 < c) {b s a e O : ℝ} (hb : 0 ≤ b) (hbs : b ≤ s) (hsa : s ≤ a) (he : 0 < e) (hδ : a - b ≤ e ^ 2)
    (hO : ∀ r ∈ Icc b a, ∀ r' ∈ Icc b a, |β r - β r'| ≤ O) (h0 : T s = 0) :
    T b ≤ Dc c ρ * (e + O) ∧ T a ≤ Dc c ρ * (e + O) ∧
      ∀ X, IsPosSol (dv w s) e (a - s) X → X (a - s) ≤ Dc c ρ * (e + O) := by
  have hs0 : 0 ≤ s := hb.trans hbs
  have ha0 : 0 ≤ a := hs0.trans hsa
  have ib : b ∈ Icc b a := ⟨le_rfl, hbs.trans hsa⟩
  have is : s ∈ Icc b a := ⟨hbs, hsa⟩
  have ia : a ∈ Icc b a := ⟨hbs.trans hsa, le_rfl⟩
  have hO0 : 0 ≤ O := (abs_nonneg _).trans (hO b ib b ib)
  have hR : 0 ≤ |ρ| * ((2 + c) / c) := by positivity
  have k1 : 0 ≤ |ρ| * ((2 + c) / c) * (e + O) := by positivity
  have k2 : 0 ≤ c * O := by positivity
  have k3 : 0 ≤ c * e := by positivity
  have hD : Dc c ρ * (e + O) = 4 * e + 4 * O + c * e + c * O + |ρ| * ((2 + c) / c) * (e + O) := by unfold Dc; ring
  obtain ⟨r, hr, hr1, hr2⟩ := last_le (e := e) h.Tc.continuousOn hsa (by rw [h0]; exact he.le)
  have ir : r ∈ Icc b a := ⟨hbs.trans hr.1, hr.2⟩
  have small : ∀ p q, b ≤ p → q ≤ a → (q - p) / e ≤ e := fun p q hp hq => by rw [div_le_iff₀ he]; nlinarith
  have hJ : ∫ u in r..a, (T u)⁻¹ ≤ e := (int_inv_le he hr.2 hr2).trans (small _ _ ir.1 le_rfl)
  have hTa : T a ≤ e + c * e + O := by
    have h1 := h.eT r a (hb.trans ir.1) ha0
    have h2 := (abs_le.1 (hO a ia r ir)).1
    have h3 := mul_le_mul_of_nonneg_left hJ hc.le
    linarith
  refine ⟨?_, by rw [hD]; linarith, fun X hX => ?_⟩
  · have h1 := h.eT b s hb hs0
    have h2 := (abs_le.1 (hO s is b ib)).2
    have h3 := mul_nonneg hc.le (h.J_nonneg hbs)
    rw [hD]; linarith
  · have hJs : ∫ u in s..a, (T u)⁻¹ ≤ (2 + c) / c * (e + O) := by
      have h1 := h.eT s a hs0 ha0
      have h2 := (abs_le.1 (hO a ia s is)).2
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith
    have h00 : X 0 = e := by have := (hX.2 0 ⟨le_rfl, by linarith⟩).2; simpa [dv] using this
    obtain ⟨p, hp, hp1, hp2⟩ := last_le (e := e) hX.1 (by linarith) h00.le
    have has : a - s ∈ Icc 0 (a - s) := ⟨by linarith, le_rfl⟩
    have e1 := (hX.2 _ has).2
    have e2 := (hX.2 _ hp).2
    have hXi : IntervalIntegrable (fun u => 2 / X u) volume 0 (a - s) :=
      (continuousOn_const.div hX.1 fun u hu => (hX.2 u hu).1.ne').intervalIntegrable_of_Icc (by linarith)
    have hXp : IntervalIntegrable (fun u => 2 / X u) volume 0 p := hXi.mono_set (by rw [uIcc_of_le hp.1, uIcc_of_le has.1]; exact Icc_subset_Icc_right hp.2)
    have e3 := intervalIntegral.integral_interval_sub_left hXi hXp
    have e4 : ∫ u in p..(a - s), 2 / X u ≤ 2 * e := by
      have : (fun u => 2 / X u) = fun u => 2 * (X u)⁻¹ := funext fun u => div_eq_mul_inv _ _
      rw [this, intervalIntegral.integral_const_mul]
      have := (int_inv_le he hp.2 hp2).trans (small (s + p) a (by linarith [hp.1]) le_rfl |>.trans' (by rw [show a - s - p = a - (s + p) by ring]))
      linarith
    have isp : s + p ∈ Icc b a := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have e5 := h.ew (s + p) a (by linarith [hp.1]) ha0
    have e6 := (abs_le.1 (hO a ia (s + p) isp)).2
    have e7 : ∫ u in (s + p)..a, (T u)⁻¹ ≤ (2 + c) / c * (e + O) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (h.int s (s + p) hs0 (by linarith [hp.1])) (h.int (s + p) a (by linarith [hp.1]) ha0)
      have h2 := h.J_nonneg (show s ≤ s + p by linarith [hp.1])
      linarith
    have e8 : -ρ * ∫ u in (s + p)..a, (T u)⁻¹ ≤ |ρ| * ((2 + c) / c * (e + O)) :=
      mul_le_mul (neg_le_abs ρ) e7 (h.J_nonneg isp.2) (abs_nonneg _)
    have e9 : X (a - s) = X p + (w a - w (s + p)) + ∫ u in p..(a - s), 2 / X u := by
      rw [e1, e2, ← e3]; simp only [dv, add_sub_cancel]; ring
    rw [hD, e9]
    nlinarith

/-- **From one cell to the event of `SurvP`.** -/
theorem Drv.mem_sv {K : ℝ} {B : ℝ≥0 → ℝ} (h : Drv (crit K + 2) (crit K) w T fun s => √K * B s.toNNReal) {s a q M η y : ℝ} (hs : 0 ≤ s) (hsa : s < a) (haq : a ≤ q)
    (hp : ∀ r ∈ Icc a q, 0 < T r) {X : ℝ → ℝ} (hX : IsPosSol (dv w s) y (q - s) X) (hM : X (a - s) ≤ M) (h1 : η ≤ X (q - s)) (h2 : η ≤ T q) :
    ∃ U T' : ℝ → ℝ, Gaps K M (T a) (fun r => B (a.toNNReal + r) - B a.toNNReal) (q - a) U T' ∧ η ≤ U (q - a) ∧ η ≤ T' (q - a) := by
  have ha : 0 ≤ a := hs.trans hsa.le
  have hta : 0 ≤ q - a := sub_nonneg.2 haq
  have ht : ∀ r, 0 ≤ r → (a + r).toNNReal = a.toNNReal + r.toNNReal := fun r hr => Real.toNNReal_add ha hr
  have hXi : ∀ r, r ∈ Icc 0 (q - s) → IntervalIntegrable (fun u => 2 / X u) volume 0 r := fun r hr =>
    (continuousOn_const.div (hX.1.mono (Icc_subset_Icc_right hr.2)) fun u hu => (hX.2 u ⟨hu.1, hu.2.trans hr.2⟩).1.ne').intervalIntegrable_of_Icc hr.1
  have hX' : IsPosSol (dv w a) (X (a - s)) (q - a) fun r => X (a - s + r) := by
    refine ⟨hX.1.comp (by fun_prop) fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩, fun r hr => ?_⟩
    have i1 : a - s ∈ Icc 0 (q - s) := ⟨by linarith, by linarith⟩
    have i2 : a - s + r ∈ Icc 0 (q - s) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨(hX.2 _ i2).1, ?_⟩
    have e1 := (hX.2 _ i1).2
    have e2 := (hX.2 _ i2).2
    have e3 := intervalIntegral.integral_interval_sub_left (hXi _ i2) (hXi _ i1)
    have e4 : ∫ u in (0 : ℝ)..r, 2 / X (a - s + u) = ∫ u in (a - s)..(a - s + r), 2 / X u := by
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := r) (fun u => 2 / X u) (a - s)
      rw [add_zero] at this
      exact this
    beta_reduce
    rw [e4, ← e3, e2, e1]
    simp only [dv, add_sub_cancel, show s + (a - s + r) = a + r by ring]
    ring
  obtain ⟨Y, hY, hY1⟩ : ∃ Y, IsPosSol (dv w a) M (q - a) Y ∧ X (q - s) ≤ Y (q - a) := by
    have hd := cont_dv h.wc a
    rcases hM.eq_or_lt with e | hlt
    · exact ⟨_, e ▸ hX', by rw [show a - s + (q - a) = q - s by ring]⟩
    · have hA : Alive (dv w a) (X (a - s)) (q - a) := ⟨_, hX'⟩
      have hB := hA.of_le hd hlt.le hta
      refine ⟨_, hB.isPosSol hd, ?_⟩
      have e1 := cflow_eq_of_isPosSol hd hX' (s := q - a) ⟨hta, le_rfl⟩
      rw [show a - s + (q - a) = q - s by ring] at e1
      rw [← e1]
      exact (cflow_lt_and_sub_le hd hA hlt hta ⟨hta, le_rfl⟩).1.le
  have i3 : ∀ r ∈ Icc 0 (q - a), ∫ u in (0 : ℝ)..r, (T (a + u))⁻¹ = ∫ u in a..(a + r), (T u)⁻¹ := fun r _ => by
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := r) (fun u => (T u)⁻¹) a
    rw [add_zero] at this
    exact this
  refine ⟨Y, fun r => T (a + r), ⟨hY.1, (h.Tc.comp (by fun_prop)).continuousOn, fun r hr => ⟨(hY.2 r hr).1, hp _ ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩, fun r hr => ?_, fun r hr => ?_⟩,
    h1.trans hY1, by beta_reduce; rw [add_sub_cancel]; exact h2⟩
  · have e1 := h.eT a (a + r) ha (by linarith [hr.1])
    beta_reduce at e1 ⊢
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    rw [i3 r hr, e1, ht r hr.1]
    ring
  · have e1 := h.ew a (a + r) ha (by linarith [hr.1])
    have e2 := (hY.2 r hr).2
    have j1 : IntervalIntegrable (fun u => 2 / Y u) volume 0 r :=
      (continuousOn_const.div (hY.1.mono (Icc_subset_Icc_right hr.2)) fun u hu => (hY.2 u ⟨hu.1, hu.2.trans hr.2⟩).1.ne').intervalIntegrable_of_Icc hr.1
    have j2 : IntervalIntegrable (fun u => crit K / T (a + u)) volume 0 r :=
      (continuousOn_const.div (h.Tc.comp (by fun_prop)).continuousOn fun u hu => (hp _ ⟨by linarith [hu.1], by linarith [hu.2, hr.2]⟩).ne').intervalIntegrable_of_Icc hr.1
    have j3 : ∫ u in (0 : ℝ)..r, crit K / T (a + u) = crit K * ∫ u in a..(a + r), (T u)⁻¹ := by
      rw [← i3 r hr, ← intervalIntegral.integral_const_mul]; simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_sub j1 j2, j3, e2]
    simp only [dv]
    beta_reduce at e1
    rw [e1, ht r hr.1]
    ring

end IGBlueprint.Lib.N72_7Fin.Ksi.Kgr
