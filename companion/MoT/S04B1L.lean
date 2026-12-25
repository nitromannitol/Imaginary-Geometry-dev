import MoT.S04B1G

/-!
# B1, part L: the clock of a path from `-∞`

Deterministic. `X` is continuous on the line, with `∫_{-∞}^x e^{γX} < ∞`, `∫_{-∞}^x e^{γX/2} < ∞`, `e^{γX/2} → 0` at `-∞`, and infinite total clock
(`TwoGood`). Then `V` = `U` in the time of the clock is continuous, `V_0 = 0`, `V > 0` afterwards, and `1/V` is locally integrable.
From the time `τ(a)` on, `V` is the one-sided object of part F for the path `X(a + ·)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MoT.S04B1

variable {γ v d : ℝ} {X : ℝ → ℝ}

structure TwoGood (γ v : ℝ) (X : ℝ → ℝ) : Prop where
  cont : Continuous X
  int : ∀ x, IntegrableOn (speed γ v X) (Iic x)
  intU : ∀ x, IntegrableOn (uu γ X) (Iic x)
  zero : Tendsto (uu γ X) atBot (𝓝 0)
  top : Tendsto (clock γ v univ X) atTop atTop

/-- The path from the time `a` on (constant before). -/
def sh (a : ℝ) (X : ℝ → ℝ) (x : ℝ) : ℝ := X (a + x.toNNReal)

theorem continuous_sh (hX : Continuous X) (a : ℝ) : Continuous (sh a X) := by unfold sh; fun_prop

theorem clock_univ (x : ℝ) : clock γ v univ X x = ∫ y in Iic x, speed γ v X y := by rw [clock, univ_inter]

theorem clock_add (hX : TwoGood γ v X) (a : ℝ) (y : ℝ≥0) : clock γ v univ X (a + y) = clock γ v univ X a + clk γ v (sh a X) y := by
  have h1 := intervalIntegral.integral_Iic_sub_Iic (hX.int a) (hX.int (a + y))
  have h2 : clk γ v (sh a X) y = ∫ r in a..(a + y), speed γ v X r := by
    have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := y) (fun r => speed γ v X r) a
    rw [add_zero] at this
    rw [← this, clk]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le y.coe_nonneg] at hr
    simp only [speed, sh, Real.coe_toNNReal r hr.1]
  rw [clock_univ, clock_univ, h2, ← h1]; ring

theorem strictMono_clock (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) : StrictMono (clock γ v univ X) := by
  intro a b hab
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = b - a := ⟨(b - a).toNNReal, Real.coe_toNNReal _ (sub_nonneg.2 hab.le)⟩
  have h := clock_add hX a c
  have h1 := strictMono_clk hγ hv (continuous_sh hX.cont a) (show (0 : ℝ≥0) < c from NNReal.coe_pos.1 (by rw [hc]; exact sub_pos.2 hab))
  rw [clk_zero] at h1
  rw [hc, add_sub_cancel] at h
  linarith

theorem tendsto_clock_atBot (hX : TwoGood γ v X) : Tendsto (clock γ v univ X) atBot (𝓝 0) := by
  have h1 := intervalIntegral_tendsto_integral_Iic (μ := volume) 0 (hX.int 0) tendsto_id
  have h2 : ∀ᶠ x : ℝ in atBot, (∫ y in Iic 0, speed γ v X y) - (∫ y in x..0, speed γ v X y) = clock γ v univ X x :=
    Eventually.of_forall fun x => by rw [clock_univ, ← intervalIntegral.integral_Iic_sub_Iic (hX.int x) (hX.int 0)]; ring
  have h3 := (tendsto_const_nhds (x := ∫ y in Iic 0, speed γ v X y)).sub h1
  rw [sub_self] at h3
  exact h3.congr' h2

theorem clock_pos (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) (x : ℝ) : 0 < clock γ v univ X x := by
  have h1 : 0 ≤ clock γ v univ X (x - 1) := (strictMono_clock hγ hv hX).monotone.le_of_tendsto (tendsto_clock_atBot hX) _
  exact h1.trans_lt (strictMono_clock hγ hv hX (sub_one_lt x))

theorem inClock_univ (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) (x : ℝ) (u : ℝ≥0) (h : clock γ v univ X x = u) :
    inClock γ v univ X u = uu γ X x := by
  have hex : ∃ x ∈ univ, clock γ v univ X x = u := ⟨x, trivial, h⟩
  rw [inClock, dite_eq_left hex, (strictMono_clock hγ hv hX).injective (hex.choose_spec.2.trans h.symm)]; rfl

theorem inClock_univ_zero (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) : inClock γ v univ X 0 = 0 := by
  rw [inClock, dite_eq_right]
  rintro ⟨x, -, h⟩
  exact (clock_pos hγ hv hX x).ne' h

theorem tendsto_clk_sh (hX : TwoGood γ v X) (a : ℝ) : Tendsto (clk γ v (sh a X)) atTop atTop := by
  have h1 : Tendsto (fun y : ℝ≥0 => clock γ v univ X (a + y)) atTop atTop := hX.top.comp (tendsto_atTop_add_const_left _ a tendsto_coe_top)
  refine (tendsto_atTop_add_const_right _ (-clock γ v univ X a) h1).congr fun y => ?_
  rw [clock_add hX]; ring

theorem exists_clk_sh (hX : TwoGood γ v X) (a : ℝ) (u : ℝ≥0) : ∃ y, clk γ v (sh a X) y = u := by
  obtain ⟨y₁, h₁⟩ := ((tendsto_clk_sh hX a).eventually_ge_atTop (u : ℝ)).exists
  obtain ⟨y, -, h⟩ := surj_clock (continuous_clk (continuous_sh hX.cont a)) clk_zero h₁
  exact ⟨y, h⟩

/-- `V` after the time `τ(a)`. -/
theorem inClock_shift (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) (a : ℝ) {s : ℝ≥0} (hs : clock γ v univ X a = s) (u : ℝ≥0) :
    inClock γ v univ X (s + u) = inClock γ v (Ici 0) (sh a X) u := by
  obtain ⟨y, hy⟩ := exists_clk_sh hX a u
  rw [inClock_clk hγ hv (continuous_sh hX.cont a) y u hy, inClock_univ hγ hv hX (a + y) (s + u) (by rw [clock_add hX, hs, hy]; push_cast; ring)]
  simp [uu, sh]

theorem exists_clock_lt (hX : TwoGood γ v X) {u : ℝ≥0} (hu : 0 < u) : ∃ a, clock γ v univ X a < u :=
  ((tendsto_order.1 (tendsto_clock_atBot hX)).2 _ (NNReal.coe_pos.2 hu)).exists

theorem inClock_univ_pos (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) {u : ℝ≥0} (hu : 0 < u) : 0 < inClock γ v univ X u := by
  obtain ⟨a, ha⟩ := exists_clock_lt hX hu
  set s : ℝ≥0 := ⟨_, (clock_pos hγ hv hX a).le⟩
  have hs : clock γ v univ X a = s := rfl
  have hsu : s ≤ u := (show (s : ℝ) < u from ha).le
  rw [← add_tsub_cancel_of_le hsu, inClock_shift hγ hv hX a hs]
  obtain ⟨y, hy⟩ := exists_clk_sh hX a (u - s)
  exact inClock_pos hγ hv (continuous_sh hX.cont a) y hy.ge

theorem continuous_inClock_univ (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) : Continuous (inClock γ v univ X) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · rw [ContinuousAt, inClock_univ_zero hγ hv hX]
    refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun u => he.trans_le ?_, fun e he => ?_⟩
    · unfold inClock; split_ifs <;> positivity
    · obtain ⟨x₀, hx₀⟩ := eventually_atBot.1 ((tendsto_order.1 hX.zero).2 e he)
      filter_upwards [(NNReal.continuous_coe.tendsto 0).eventually (gt_mem_nhds (show ((0 : ℝ≥0) : ℝ) < clock γ v univ X x₀ from clock_pos hγ hv hX x₀))]
        with u hu
      by_cases hex : ∃ x, clock γ v univ X x = u
      · obtain ⟨x, hx⟩ := hex
        rw [inClock_univ hγ hv hX x u hx]
        exact hx₀ x ((strictMono_clock hγ hv hX).lt_iff_lt.1 (by rw [hx]; exact hu)).le
      · rw [inClock, dite_eq_right (by simpa using hex)]; exact he
  · obtain ⟨a, ha⟩ := exists_clock_lt hX (pos_iff_ne_zero.2 hu)
    set s : ℝ≥0 := ⟨_, (clock_pos hγ hv hX a).le⟩
    have hs : clock γ v univ X a = s := rfl
    have hsu : s < u := ha
    obtain ⟨y₁, h₁⟩ := ((tendsto_clk_sh hX a).eventually_gt_atTop ((u - s : ℝ≥0) : ℝ)).exists
    have h2 := continuousAt_read (continuous_clk (continuous_sh hX.cont a)) (strictMono_clk hγ hv (continuous_sh hX.cont a)) clk_zero
      ((continuous_uu (γ := γ) (continuous_sh hX.cont a)).comp NNReal.continuous_coe)
      (fun y u h => inClock_clk hγ hv (continuous_sh hX.cont a) y u h) h₁
    have h3 : ContinuousAt (fun w : ℝ≥0 => inClock γ v (Ici 0) (sh a X) (w - s)) u :=
      ContinuousAt.comp (f := fun w : ℝ≥0 => w - s) h2 (by fun_prop)
    refine h3.congr ?_
    filter_upwards [eventually_gt_nhds hsu] with w hw
    rw [← inClock_shift hγ hv hX a hs, add_tsub_cancel_of_le hw.le]

theorem integral_inv_shift (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) (a : ℝ) {s : ℝ≥0} (hs : clock γ v univ X a = s) (u : ℝ≥0) :
    ∫ r in (0 : ℝ)..u, (inClock γ v (Ici 0) (sh a X) r.toNNReal)⁻¹ = ∫ r in (s : ℝ)..(s + u), (inClock γ v univ X r.toNNReal)⁻¹ := by
  have h := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := u) (fun r => (inClock γ v univ X r.toNNReal)⁻¹) (s : ℝ)
  rw [add_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le u.coe_nonneg] at hr
  rw [Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe, inClock_shift hγ hv hX a hs]

/-- `1/V` is integrable near zero, with the bound `(kv/4) ∫ U`. -/
theorem integrableOn_inv (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) (u : ℝ≥0) :
    IntegrableOn (fun r : ℝ => (inClock γ v univ X r.toNNReal)⁻¹) (Ioc 0 u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu0 := pos_iff_ne_zero.2 hu
  have hVc : Continuous fun r : ℝ => inClock γ v univ X r.toNNReal := (continuous_inClock_univ hγ hv hX).comp continuous_real_toNNReal
  obtain ⟨x₁, hx₁⟩ : ∃ x, clock γ v univ X x = u := by
    obtain ⟨a, ha⟩ := exists_clock_lt hX hu0
    obtain ⟨y, hy⟩ := exists_clk_sh hX a (u - clock γ v univ X a).toNNReal
    exact ⟨a + y, by rw [clock_add hX, hy, Real.coe_toNNReal _ (sub_nonneg.2 ha.le), add_sub_cancel]⟩
  have ht := tendsto_clock_atBot hX
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (l := atTop) (a := fun n : ℕ => clock γ v univ X (x₁ - n))
    (I := γ ^ 2 * v / 4 * ∫ x in Iic x₁, uu γ X x) (fun n => ?_)
    (ht.comp (tendsto_atBot_add_const_left _ x₁ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))) (Eventually.of_forall fun n => ?_)
  · have hp := clock_pos hγ hv hX (x₁ - n)
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact hVc.continuousOn.inv₀ fun r hr => (inClock_univ_pos hγ hv hX (Real.toNNReal_pos.2 (hp.trans_le hr.1))).ne'
  · set a := x₁ - n
    set s : ℝ≥0 := ⟨_, (clock_pos hγ hv hX a).le⟩
    have hs : clock γ v univ X a = s := rfl
    have hsu : (s : ℝ) + clk γ v (sh a X) n = u := by
      rw [← hs, ← clock_add hX, ← hx₁]; congr 1; simp [a]
    have hp := clock_pos hγ hv hX a
    have hle : (s : ℝ) ≤ u := by rw [← hsu]; linarith [clk_nonneg (X := sh a X) hγ hv n]
    have e1 : ∫ r in Ioc (clock γ v univ X a) u, ‖(inClock γ v univ X r.toNNReal)⁻¹‖ =
        ∫ r in Ioc (s : ℝ) u, (inClock γ v univ X r.toNNReal)⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr => by
        simp only [Real.norm_eq_abs]
        exact abs_of_pos (inv_pos.2 (inClock_univ_pos hγ hv hX (Real.toNNReal_pos.2 (hp.trans hr.1))))
    refine e1.trans_le ?_
    set c : ℝ≥0 := ⟨clk γ v (sh a X) n, clk_nonneg hγ hv n⟩
    have h1 := integral_inv_shift hγ hv hX a hs c
    have h2 := integral_inv_inClock hγ hv (continuous_sh hX.cont a) n
    have h3 : (s : ℝ) + c = u := hsu
    rw [h3] at h1
    rw [← intervalIntegral.integral_of_le hle, ← h1]
    refine h2.trans_le ?_
    have h4 : ∫ r in (0 : ℝ)..((n : ℝ≥0) : ℝ), γ ^ 2 * v / 4 * uu γ (sh a X) r = γ ^ 2 * v / 4 * ∫ r in a..x₁, uu γ X r := by
      rw [intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := ((n : ℝ≥0) : ℝ)) (fun r => uu γ X r) a
      rw [add_zero, show a + ((n : ℝ≥0) : ℝ) = x₁ by simp [a]] at this
      rw [← this]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg _)] at hr
      simp only [uu, sh, Real.coe_toNNReal r hr.1]
    rw [h4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_of_le (by simp [a])]
    exact setIntegral_mono_set (hX.intU x₁) (ae_of_all _ fun x => (uu_pos γ X x).le) (Eventually.of_forall fun x (hx : x ∈ Ioc _ _) => hx.2)

theorem intervalIntegrable_inv (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => (inClock γ v univ X r.toNNReal)⁻¹) volume a b := by
  have key : ∀ b : ℝ, IntervalIntegrable (fun r : ℝ => (inClock γ v univ X r.toNNReal)⁻¹) volume 0 b := fun b => by
    rcases le_total 0 b with hb | hb
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 (integrableOn_inv hγ hv hX ⟨b, hb⟩)
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun r hr => ?_
      rw [uIoc_of_ge hb] at hr
      simp [Real.toNNReal_of_nonpos hr.2, inClock_univ_zero hγ hv hX]
  exact (key a).symm.trans (key b)

/-- The driving path of a path from `-∞`. -/
def drv2 (γ v d : ℝ) (X : ℝ → ℝ) (u : ℝ≥0) : ℝ :=
  inClock γ v univ X u - coef γ v d * ∫ r in (0 : ℝ)..u, (inClock γ v univ X r.toNNReal)⁻¹

theorem continuous_primitive_inv (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) :
    Continuous fun x : ℝ => ∫ r in (0 : ℝ)..x, (inClock γ v univ X r.toNNReal)⁻¹ :=
  intervalIntegral.continuous_primitive (intervalIntegrable_inv hγ hv hX) 0

theorem continuous_drv2 (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) : Continuous (drv2 γ v d X) :=
  (continuous_inClock_univ hγ hv hX).sub (continuous_const.mul ((continuous_primitive_inv hγ hv hX).comp NNReal.continuous_coe))

/-- The driving path is the limit of the driving paths started at `a n → -∞`. -/
theorem tendsto_drv2 (hγ : 0 < γ) (hv : 0 < v) (hX : TwoGood γ v X) {a : ℕ → ℝ} (ha : Tendsto a atTop atBot) (u : ℝ≥0) {b : ℕ → ℝ}
    (hb : ∀ n, inClock γ v (Ici 0) (sh (a n) X) u =
      uu γ X (a n) + b n + ∫ r in (0 : ℝ)..u, coef γ v d / inClock γ v (Ici 0) (sh (a n) X) r.toNNReal) :
    Tendsto b atTop (𝓝 (drv2 γ v d X u)) := by
  set s : ℕ → ℝ≥0 := fun n => ⟨_, (clock_pos hγ hv hX (a n)).le⟩
  have hs : ∀ n, clock γ v univ X (a n) = s n := fun n => rfl
  have hs0 : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 0) := (tendsto_clock_atBot hX).comp ha
  have hs0' : Tendsto s atTop (𝓝 0) := NNReal.tendsto_coe.1 (by simpa using hs0)
  have hc := continuous_primitive_inv hγ hv hX
  have e : ∀ n, b n = inClock γ v univ X (s n + u) - uu γ X (a n) - coef γ v d *
      ((∫ r in (0 : ℝ)..(s n + u), (inClock γ v univ X r.toNNReal)⁻¹) - ∫ r in (0 : ℝ)..(s n), (inClock γ v univ X r.toNNReal)⁻¹) := fun n => by
    have h := hb n
    simp only [div_eq_mul_inv] at h
    rw [intervalIntegral.integral_const_mul, integral_inv_shift hγ hv hX (a n) (hs n) u, ← inClock_shift hγ hv hX (a n) (hs n) u] at h
    rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_inv hγ hv hX _ _) (intervalIntegrable_inv hγ hv hX _ _), h]
    ring
  have h1 : Tendsto (fun n => inClock γ v univ X (s n + u)) atTop (𝓝 (inClock γ v univ X u)) := by
    have : Tendsto (fun n => s n + u) atTop (𝓝 (0 + u)) := hs0'.add_const u
    rw [zero_add] at this
    exact ((continuous_inClock_univ hγ hv hX).tendsto u).comp this
  have h2 : Tendsto (fun n => ∫ r in (0 : ℝ)..(s n + u), (inClock γ v univ X r.toNNReal)⁻¹) atTop
      (𝓝 (∫ r in (0 : ℝ)..u, (inClock γ v univ X r.toNNReal)⁻¹)) := by
    have : Tendsto (fun n => (s n : ℝ) + u) atTop (𝓝 (0 + u)) := hs0.add_const _
    rw [zero_add] at this
    exact (hc.tendsto (u : ℝ)).comp this
  have h3 : Tendsto (fun n => ∫ r in (0 : ℝ)..(s n), (inClock γ v univ X r.toNNReal)⁻¹) atTop (𝓝 0) := by
    have := (hc.tendsto 0).comp hs0
    rw [intervalIntegral.integral_same] at this
    exact this
  have h4 := (h1.sub (hX.zero.comp ha)).sub ((h2.sub h3).const_mul (coef γ v d))
  rw [sub_zero, sub_zero] at h4
  exact h4.congr fun n => (e n).symm

end MoT.S04B1
