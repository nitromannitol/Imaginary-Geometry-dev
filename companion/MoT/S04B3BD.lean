import MoT.S04B3BA
import MoT.S04B1L
import MoT.Sk04Def

/-!
# B3b, part D: one excursion in its clock (deterministic)

`f` is continuous on the line, `∫ e^{γf} < ∞`, `e^{γf/2} → 0` at both ends (`Exc`). Then `excClock γ v f` is an excursion with its lifetime (`Good`), and seen from
its first hit of `r = e^{γl/2}` it is the one-sided path `f(T + ·)` in its clock, `T` the first hit of `l` by `f`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MoT.S04B3B

open S04B1

variable {γ v : ℝ} {f : ℝ → ℝ}

structure Exc (γ v : ℝ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  int : Integrable (speed γ v f)
  bot : Tendsto (uu γ f) atBot (𝓝 0)
  top : Tendsto (uu γ f) atTop (𝓝 0)

/-- The total clock. -/
def tot (γ v : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x, speed γ v f x

theorem Exc.add (h : Exc γ v f) (a : ℝ) (y : ℝ≥0) : clock γ v univ f (a + y) = clock γ v univ f a + clk γ v (sh a f) y := by
  have h1 := intervalIntegral.integral_Iic_sub_Iic (a := a) (b := a + y) h.int.integrableOn h.int.integrableOn
  have h2 : clk γ v (sh a f) y = ∫ r in a..(a + y), speed γ v f r := by
    have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := y) (fun r => speed γ v f r) a
    rw [add_zero] at this
    rw [← this, clk]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le y.coe_nonneg] at hr
    simp only [speed, sh, Real.coe_toNNReal r hr.1]
  rw [clock_univ, clock_univ, h2, ← h1]; ring

theorem Exc.strictMono (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) : StrictMono (clock γ v univ f) := by
  intro a b hab
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = b - a := ⟨(b - a).toNNReal, Real.coe_toNNReal _ (sub_nonneg.2 hab.le)⟩
  have h2 := h.add a c
  have h1 := strictMono_clk hγ hv (continuous_sh h.cont a) (show (0 : ℝ≥0) < c from NNReal.coe_pos.1 (by rw [hc]; exact sub_pos.2 hab))
  rw [clk_zero] at h1
  rw [hc, add_sub_cancel] at h2
  linarith

theorem Exc.tendsto_bot (h : Exc γ v f) : Tendsto (clock γ v univ f) atBot (𝓝 0) := by
  have h1 := intervalIntegral_tendsto_integral_Iic (μ := volume) 0 h.int.integrableOn tendsto_id
  have h2 : ∀ x : ℝ, (∫ y in Iic 0, speed γ v f y) - (∫ y in x..0, speed γ v f y) = clock γ v univ f x := fun x => by
    rw [clock_univ, ← intervalIntegral.integral_Iic_sub_Iic h.int.integrableOn h.int.integrableOn]; ring
  have h3 := (tendsto_const_nhds (x := ∫ y in Iic 0, speed γ v f y)).sub h1
  rw [sub_self] at h3
  exact h3.congr h2

theorem Exc.tendsto_top (h : Exc γ v f) : Tendsto (clock γ v univ f) atTop (𝓝 (tot γ v f)) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 h.int.integrableOn tendsto_id
  have h2 : ∀ x : ℝ, (∫ y in Iic 0, speed γ v f y) + (∫ y in (0 : ℝ)..x, speed γ v f y) = clock γ v univ f x := fun x => by
    rw [clock_univ, ← intervalIntegral.integral_Iic_sub_Iic h.int.integrableOn h.int.integrableOn]; ring
  have h3 := (tendsto_const_nhds (x := ∫ y in Iic 0, speed γ v f y)).add h1
  rw [intervalIntegral.integral_Iic_add_Ioi h.int.integrableOn h.int.integrableOn] at h3
  exact h3.congr h2

theorem Exc.pos (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) (x : ℝ) : 0 < clock γ v univ f x :=
  ((h.strictMono hγ hv).monotone.le_of_tendsto h.tendsto_bot (x - 1)).trans_lt (h.strictMono hγ hv (sub_one_lt x))

theorem Exc.lt (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) (x : ℝ) : clock γ v univ f x < tot γ v f :=
  (h.strictMono hγ hv (lt_add_one x)).trans_le ((h.strictMono hγ hv).monotone.ge_of_tendsto h.tendsto_top (x + 1))

theorem Exc.tendsto_clk (h : Exc γ v f) (a : ℝ) : Tendsto (clk γ v (sh a f)) atTop (𝓝 (tot γ v f - clock γ v univ f a)) := by
  have h1 : Tendsto (fun y : ℝ≥0 => clock γ v univ f (a + y)) atTop (𝓝 (tot γ v f)) :=
    h.tendsto_top.comp (tendsto_atTop_add_const_left _ a (NNReal.tendsto_coe_atTop.2 tendsto_id))
  refine (h1.sub_const (clock γ v univ f a)).congr fun y => ?_
  rw [h.add]; ring

theorem Exc.read (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) (x : ℝ) (u : ℝ≥0) (hx : clock γ v univ f x = u) :
    inClock γ v univ f u = uu γ f x := by
  have hex : ∃ x ∈ univ, clock γ v univ f x = u := ⟨x, trivial, hx⟩
  rw [inClock, dite_eq_left hex, (h.strictMono hγ hv).injective (hex.choose_spec.2.trans hx.symm)]; rfl

/-- In the clock after the time `τ(a)`. -/
theorem Exc.shift (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) (a : ℝ) {s : ℝ≥0} (hs : clock γ v univ f a = s) (u : ℝ≥0) :
    inClock γ v univ f (s + u) = inClock γ v (Ici 0) (sh a f) u := by
  by_cases hex : ∃ y, clk γ v (sh a f) y = u
  · obtain ⟨y, hy⟩ := hex
    rw [inClock_clk hγ hv (continuous_sh h.cont a) y u hy, h.read hγ hv (a + y) (s + u) (by rw [h.add, hs, hy]; push_cast; ring)]
    simp [uu, sh]
  · rw [inClock, inClock, dite_eq_right, dite_eq_right]
    · rintro ⟨x, hx, h1⟩
      exact hex ⟨⟨x, hx⟩, (clock_eq_clk (γ := γ) (v := v) (X := sh a f) ⟨x, hx⟩).symm.trans h1⟩
    · rintro ⟨x, -, h1⟩
      have h2 : a ≤ x := (h.strictMono hγ hv).le_iff_le.1 (by rw [h1, hs]; push_cast; linarith [u.coe_nonneg])
      refine hex ⟨⟨x - a, sub_nonneg.2 h2⟩, ?_⟩
      have h3 := h.add a ⟨x - a, sub_nonneg.2 h2⟩
      have h4 : clock γ v univ f (a + (x - a)) = _ := h3
      rw [add_sub_cancel, h1, hs] at h4
      push_cast at h4; linarith

theorem Exc.after (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) {u : ℝ≥0} (hu : tot γ v f ≤ u) : inClock γ v univ f u = 0 :=
  inClock_of_forall_lt fun x _ => (h.lt hγ hv x).trans_le hu

/-- Every time inside the lifetime is a value of the clock. -/
theorem Exc.surj (h : Exc γ v f) {u : ℝ} (h0 : 0 < u) (hu : u < tot γ v f) : ∃ x, clock γ v univ f x = u := by
  obtain ⟨a, ha⟩ := ((tendsto_order.1 h.tendsto_bot).2 _ h0).exists
  obtain ⟨y₁, h₁⟩ := ((tendsto_order.1 (h.tendsto_clk a)).1 (u - clock γ v univ f a) (by linarith)).exists
  obtain ⟨y, -, hy⟩ := surj_clock (u := (u - clock γ v univ f a).toNNReal) (continuous_clk (γ := γ) (v := v) (continuous_sh h.cont a)) clk_zero
    (by rw [Real.coe_toNNReal _ (by linarith)]; exact h₁.le)
  rw [Real.coe_toNNReal _ (by linarith)] at hy
  exact ⟨a + y, by rw [h.add, hy]; ring⟩

theorem Exc.continuous (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) : Continuous (inClock γ v univ f) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : inClock γ v univ f 0 = 0 := by
      rw [inClock, dite_eq_right]
      rintro ⟨x, -, h1⟩
      exact (h.pos hγ hv x).ne' h1
    rw [ContinuousAt, h0]
    refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun u => he.trans_le ?_, fun e he => ?_⟩
    · unfold inClock; split_ifs <;> positivity
    · obtain ⟨x₀, hx₀⟩ := eventually_atBot.1 ((tendsto_order.1 h.bot).2 e he)
      filter_upwards [(NNReal.continuous_coe.tendsto 0).eventually (gt_mem_nhds (show ((0 : ℝ≥0) : ℝ) < clock γ v univ f x₀ from h.pos hγ hv x₀))]
        with u hu
      by_cases hex : ∃ x, clock γ v univ f x = u
      · obtain ⟨x, hx⟩ := hex
        rw [h.read hγ hv x u hx]
        exact hx₀ x ((h.strictMono hγ hv).lt_iff_lt.1 (by rw [hx]; exact hu)).le
      · rw [inClock, dite_eq_right (by simpa using hex)]; exact he
  · obtain ⟨a, ha⟩ := ((tendsto_order.1 h.tendsto_bot).2 _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hu))).exists
    set s : ℝ≥0 := ⟨_, (h.pos hγ hv a).le⟩
    have hs : clock γ v univ f a = s := rfl
    have hsu : s < u := ha
    have hL : Tendsto (fun y : ℝ≥0 => uu γ (sh a f) y) atTop (𝓝 0) := by
      refine (h.top.comp (tendsto_atTop_add_const_left _ a (NNReal.tendsto_coe_atTop.2 tendsto_id))).congr fun y => ?_
      simp [uu, sh]
    have h2 : Continuous (inClock γ v (Ici 0) (sh a f)) := by
      refine continuous_read (k := fun _ => 0) (continuous_clk (continuous_sh h.cont a)) (strictMono_clk hγ hv (continuous_sh h.cont a)) clk_zero
        ((continuous_uu (γ := γ) (continuous_sh h.cont a)).comp NNReal.continuous_coe)
        (fun y u hy => inClock_clk hγ hv (continuous_sh h.cont a) y u hy) (h.tendsto_clk a) hL continuous_const (fun _ _ => rfl) fun u hu => ?_
      rw [← h.shift hγ hv a hs, h.after hγ hv (by push_cast; rw [← hs]; linarith)]; ring
    have h3 : ContinuousAt (fun w : ℝ≥0 => inClock γ v (Ici 0) (sh a f) (w - s)) u := (h2.comp (by fun_prop : Continuous fun w : ℝ≥0 => w - s)).continuousAt
    refine h3.congr ?_
    filter_upwards [lt_mem_nhds hsu] with w hw
    rw [← h.shift hγ hv a hs, add_tsub_cancel_of_le hw.le]

theorem Exc.tot_pos (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) : 0 < tot γ v f := (h.pos hγ hv 0).trans (h.lt hγ hv 0)

theorem Exc.fst_apply (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) (u : ℝ≥0) : (Sk04.excClock γ v f).1 u = inClock γ v univ f u :=
  S04L2.toC_apply (h.continuous hγ hv) u

theorem Exc.snd_coe (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) : ((Sk04.excClock γ v f).2 : ℝ) = tot γ v f :=
  Real.coe_toNNReal _ (h.tot_pos hγ hv).le

theorem Exc.good (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) : Good (Sk04.excClock γ v f).1 (Sk04.excClock γ v f).2 := by
  refine ⟨?_, ?_, fun t h0 ht => ?_, fun t ht => ?_⟩
  · rw [h.fst_apply hγ hv, inClock, dite_eq_right]
    rintro ⟨x, -, h1⟩
    exact (h.pos hγ hv x).ne' h1
  · rw [← NNReal.coe_pos, h.snd_coe hγ hv]; exact h.tot_pos hγ hv
  · rw [← NNReal.coe_lt_coe, h.snd_coe hγ hv] at ht
    obtain ⟨x, hx⟩ := h.surj (NNReal.coe_pos.2 h0) ht
    rw [h.fst_apply hγ hv, h.read hγ hv x t hx]; exact uu_pos _ _ _
  · rw [← NNReal.coe_le_coe, h.snd_coe hγ hv] at ht
    rw [h.fst_apply hγ hv, h.after hγ hv ht]

/-- **The excursion seen from its first hit of `r = e^{γl/2}`.** -/
theorem Exc.sh1_eq (hγ : 0 < γ) (hv : 0 < v) (h : Exc γ v f) {l r T : ℝ} (hr : Real.exp (γ / 2 * l) = r) (hT : IsLeast {x | f x = l} T) :
    (Sk04.excClock γ v f).1 ∈ Hit r ∧ (∀ u, sh1 r (Sk04.excClock γ v f).1 u = inClock γ v (Ici 0) (sh T f) u) ∧
      Continuous (inClock γ v (Ici 0) (sh T f)) := by
  have hG := h.good hγ hv
  set s : ℝ≥0 := ⟨_, (h.pos hγ hv T).le⟩
  have hs : clock γ v univ f T = s := rfl
  have hUs : (Sk04.excClock γ v f).1 s = r := by
    rw [h.fst_apply hγ hv, h.read hγ hv T s hs, uu, show f T = l from hT.1, hr]
  have hH : (Sk04.excClock γ v f).1 ∈ Hit r := ⟨s, hUs⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hsg : sg r (Sk04.excClock γ v f).1 = s := by
    refine sg_eq ⟨hUs, fun t ht => ?_⟩
    have h1 : inClock γ v univ f t = r := by rw [← h.fst_apply hγ hv]; exact ht
    obtain ⟨x, hx⟩ : ∃ x, clock γ v univ f x = t := by
      by_contra hc
      rw [inClock, dite_eq_right (by simpa using hc)] at h1; exact hr0.ne h1
    rw [h.read hγ hv x t hx, uu, ← hr, Real.exp_eq_exp] at h1
    have h2 : f x = l := mul_left_cancel₀ (half_pos hγ).ne' h1
    rw [← NNReal.coe_le_coe, ← hx, ← hs]
    exact (h.strictMono hγ hv).monotone (hT.2 h2)
  have h1 := (hG.sh1_eq hr0 hH).2
  have h2 : sh1 r (Sk04.excClock γ v f).1 = S04L2.fwdT 0 (s, (Sk04.excClock γ v f).1) := by
    have := congrArg Prod.fst h1
    rwa [hsg] at this
  have h3 : ∀ u, sh1 r (Sk04.excClock γ v f).1 u = inClock γ v (Ici 0) (sh T f) u := fun u => by
    rw [h2, fwd_apply, h.fst_apply hγ hv, h.shift hγ hv T hs]
  exact ⟨hH, h3, (sh1 r (Sk04.excClock γ v f).1).continuous.congr h3⟩

end MoT.S04B3B
