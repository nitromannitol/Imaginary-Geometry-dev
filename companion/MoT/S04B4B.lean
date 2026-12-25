import MoT.S04B4A
import MoT.S04B1L

/-!
# B4, part B: reversal of one path

Deterministic. `Y` is a path from `-∞` as in `S04B1L` with last zero `L`, and `z_t = x₀ + Y_{L-t}`. In the clock, `U = u e^{γY/2}`, `u = e^{γx₀/2}`, read
backwards from its last visit to `u` is the path `e^{γz/2}` in its own clock; the total clock of `z` is this last visit. "The clock is the integral of a
function of the value itself, so reversal in one parametrization reverses time in the other."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MoT.S04B4

open S04B1

/-- `z` is `Y` read backwards from `L`, raised by `x₀`. -/
structure Rev (γ v : ℝ) (Y : ℝ → ℝ) (L x₀ : ℝ) (z : HalfPath) : Prop where
  good : TwoGood γ v Y
  zero : Y L = 0
  last : ∀ x, Y x = 0 → x ≤ L
  eq : ∀ t : ℝ≥0, z t = x₀ + Y (L - t)

variable {γ v x₀ L u : ℝ} {k : ℝ≥0} {Y : ℝ → ℝ} {z : HalfPath}

/-- `U = u e^{γY/2}` in its clock: the scaled path. -/
def big (γ v : ℝ) (Y : ℝ → ℝ) (u : ℝ) (k : ℝ≥0) (s : ℝ≥0) : ℝ := u * inClock γ v univ Y (k * s)

theorem clk_rev (h : Rev γ v Y L x₀ z) (hu : Real.exp (γ / 2 * x₀) = u) (y : ℝ≥0) :
    clk γ v (ext z) y = u ^ 2 * (clock γ v univ Y L - clock γ v univ Y (L - y)) := by
  have e : ∀ r ∈ uIcc (0 : ℝ) y, speed γ v (ext z) r = u ^ 2 * speed γ v Y (L - r) := fun r hr => by
    rw [uIcc_of_le y.coe_nonneg] at hr
    rw [speed, ext, h.eq, Real.coe_toNNReal r hr.1, ← hu, ← Real.exp_nat_mul, speed]
    rw [show γ * (x₀ + Y (L - r)) = ((2 : ℕ) : ℝ) * (γ / 2 * x₀) + γ * Y (L - r) by push_cast; ring, Real.exp_add]
    ring
  rw [clk, intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun r => speed γ v Y r), sub_zero, clock_univ, clock_univ,
    intervalIntegral.integral_Iic_sub_Iic (h.good.int _) (h.good.int _)]

theorem tendsto_clk_rev (h : Rev γ v Y L x₀ z) (hu : Real.exp (γ / 2 * x₀) = u) :
    Tendsto (clk γ v (ext z)) atTop (𝓝 (u ^ 2 * clock γ v univ Y L)) := by
  have h1 : Tendsto (fun y : ℝ≥0 => L - (y : ℝ)) atTop atBot :=
    tendsto_atBot_add_const_left _ L (tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  have h2 := ((tendsto_const_nhds (x := clock γ v univ Y L)).sub ((tendsto_clock_atBot h.good).comp h1)).const_mul (u ^ 2)
  rw [sub_zero] at h2
  exact h2.congr fun y => (clk_rev h hu y).symm

theorem total_rev (hγ : 0 < γ) (hv : 0 < v) (h : Rev γ v Y L x₀ z) (hu : Real.exp (γ / 2 * x₀) = u) :
    ∫ y in Ici (0 : ℝ), speed γ v (ext z) y = u ^ 2 * clock γ v univ Y L := by
  have hc := continuous_speed (γ := γ) (v := v) (continuous_ext z)
  have h1 : Tendsto (fun x : ℝ => ∫ r in (0 : ℝ)..x, speed γ v (ext z) r) atTop (𝓝 (u ^ 2 * clock γ v univ Y L)) := by
    refine ((tendsto_clk_rev h hu).comp tendsto_real_toNNReal_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp only [Function.comp, clk, Real.coe_toNNReal x hx]
  have h2 : IntegrableOn (speed γ v (ext z)) (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto _ 0 (fun i => (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self) tendsto_id
      (h1.congr fun x => intervalIntegral.integral_congr fun r _ => (Real.norm_of_nonneg (speed_pos hγ hv r).le).symm)
  rw [integral_Ici_eq_integral_Ioi]
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 h2 tendsto_id) h1

variable {T : ℝ≥0}

/-- Reading backwards from `T`, the total clock of `z`. -/
theorem big_rev (hγ : 0 < γ) (hv : 0 < v) (h : Rev γ v Y L x₀ z) (hu : Real.exp (γ / 2 * x₀) = u) (hk : (k : ℝ) * u ^ 2 = 1)
    (hT : (T : ℝ) = u ^ 2 * clock γ v univ Y L) (t : ℝ≥0) :
    big γ v Y u k (T - t) = inClock γ v (Ici 0) (ext z) t := by
  have hlim := tendsto_clk_rev h hu
  have hmono := strictMono_clk hγ hv (continuous_ext z)
  rcases lt_or_ge t T with ht | ht
  · obtain ⟨y₁, hy₁⟩ := ((tendsto_order.1 hlim).1 (t : ℝ) (by rw [← hT]; exact_mod_cast ht)).exists
    obtain ⟨y, -, hy⟩ := surj_clock (continuous_clk (continuous_ext z)) clk_zero hy₁.le
    have hc : clock γ v univ Y (L - y) = (k * (T - t) : ℝ≥0) := by
      rw [clk_rev h hu] at hy
      rw [NNReal.coe_mul, NNReal.coe_sub ht.le, hT, ← hy]
      linear_combination (-clock γ v univ Y (L - y)) * hk
    rw [big, inClock_univ hγ hv h.good _ _ hc, inClock_clk hγ hv (continuous_ext z) y t hy, ← hu, uu, uu, ← Real.exp_add, ext,
      Real.toNNReal_coe, h.eq]
    ring_nf
  · rw [tsub_eq_zero_of_le ht, big, mul_zero, inClock_univ_zero hγ hv h.good, mul_zero]
    refine (inClock_of_forall_lt fun x hx => ?_).symm
    have h1 := lt_of_tendsto_clock hmono hlim ⟨x, hx⟩
    rw [← hT] at h1
    exact (clock_eq_clk (γ := γ) (v := v) (X := ext z) ⟨x, hx⟩).trans_lt (h1.trans_le (by exact_mod_cast ht))

/-- `T` is the last visit to `u`. -/
theorem isGreatest_big (hγ : 0 < γ) (hv : 0 < v) (h : Rev γ v Y L x₀ z) (hu : Real.exp (γ / 2 * x₀) = u) (hk : (k : ℝ) * u ^ 2 = 1)
    (hT : (T : ℝ) = u ^ 2 * clock γ v univ Y L) : IsGreatest {t | big γ v Y u k t = u} T := by
  have hu0 : 0 < u := hu ▸ Real.exp_pos _
  constructor
  · have hc : clock γ v univ Y L = (k * T : ℝ≥0) := by
      rw [NNReal.coe_mul, hT]; linear_combination (-clock γ v univ Y L) * hk
    show u * _ = u
    rw [inClock_univ hγ hv h.good _ _ hc, uu, h.zero]; simp
  · intro s (hs : u * inClock γ v univ Y (k * s) = u)
    have h1 : inClock γ v univ Y (k * s) = 1 := by
      have := mul_left_cancel₀ hu0.ne' (hs.trans (mul_one u).symm); exact this
    have h0 : 0 < k * s := by
      rw [pos_iff_ne_zero]; intro h0
      rw [h0, inClock_univ_zero hγ hv h.good] at h1; exact zero_ne_one h1
    obtain ⟨a, ha⟩ := exists_clock_lt h.good h0
    obtain ⟨y, hy⟩ := exists_clk_sh h.good a ((k * s : ℝ≥0) - clock γ v univ Y a).toNNReal
    have hx : clock γ v univ Y (a + y) = (k * s : ℝ≥0) := by
      rw [clock_add h.good, hy, Real.coe_toNNReal _ (sub_nonneg.2 ha.le), add_sub_cancel]
    rw [inClock_univ hγ hv h.good _ _ hx, uu, Real.exp_eq_one_iff] at h1
    have h2 : Y (a + y) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (half_pos hγ).ne'
      · exact h
    have h3 := (strictMono_clock hγ hv h.good).monotone (h.last _ h2)
    rw [hx, NNReal.coe_mul] at h3
    rw [← NNReal.coe_le_coe, hT]
    calc (s : ℝ) = u ^ 2 * (k * s) := by linear_combination (-(s : ℝ)) * hk
      _ ≤ _ := by gcongr

/-- **The reversal.** -/
theorem reverse_eq (hγ : 0 < γ) (hv : 0 < v) (h : Rev γ v Y L x₀ z) (hu : Real.exp (γ / 2 * x₀) = u) (hk : (k : ℝ) * u ^ 2 = 1) :
    (Lev.lastVisit (big γ v Y u k) u, fun t => big γ v Y u k (Lev.lastVisit (big γ v Y u k) u - t)) = read γ v z := by
  have hT : ((u ^ 2 * clock γ v univ Y L).toNNReal : ℝ) = u ^ 2 * clock γ v univ Y L :=
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (clock_pos hγ hv h.good L).le)
  have e : Lev.lastVisit (big γ v Y u k) u = (u ^ 2 * clock γ v univ Y L).toNNReal := (isGreatest_big hγ hv h hu hk hT).csSup_eq
  rw [e, read, total_rev hγ hv h hu]
  exact Prod.ext rfl (funext fun t => big_rev hγ hv h hu hk hT t)

theorem continuous_big (hγ : 0 < γ) (hv : 0 < v) (h : TwoGood γ v Y) : Continuous (big γ v Y u k) :=
  continuous_const.mul ((continuous_inClock_univ hγ hv h).comp (continuous_const.mul continuous_id))

end MoT.S04B4
