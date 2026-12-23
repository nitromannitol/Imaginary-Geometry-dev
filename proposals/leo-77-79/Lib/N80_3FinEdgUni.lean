import IGBlueprint.Lib.N80_3FinEdgDer

/-!
# Node 80.3, edge lemma, part 3: the lemma

`Uni m F`: a univalent map of the strip `0 < Re w < m` which commutes with the period, with positive real part which goes to 0 at the left edge.
`edge_lemma`: one constant `L` for all `m ≥ 1` and all such `F`: the height along the edge is bi-Lipschitz, and near the edge
`Re F w ≤ L * Re w`. `Uni.mean_eq`: the mean of `Re F` over a period at `Re w = x` is `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Edg

open N77_4Cht (openStrip Equiv' mean mean_slope mean_le mean_nonneg)

local notation "per" => N77_4Cht.period

structure Uni (m : ℝ) (F : ℂ → ℂ) : Prop where
  dif : DifferentiableOn ℂ F (openStrip m)
  equi : Equiv' F (openStrip m)
  inj : InjOn F (openStrip m)
  pos : ∀ w ∈ openStrip m, 0 < (F w).re
  edge : ∀ y : ℝ, Tendsto (fun w => (F w).re) (𝓝[openStrip m] (y * I)) (𝓝 0)

variable {m : ℝ} {F : ℂ → ℂ}

theorem Uni.pre (h : Uni m F) : Pre m F :=
  ⟨h.dif, fun w hw w' hw' e => ⟨0, by rw [h.inj hw hw' e]; simp⟩, h.pos, h.edge⟩

theorem per_eq : per = ((2 * π : ℝ) : ℂ) * I := by simp [N77_4Cht.period, fullTurn]

theorem strip_add (k : ℤ) {w : ℂ} (hw : w ∈ openStrip m) : w + k * per ∈ openStrip m := by
  have : (w + k * per).re = w.re := by simp [N77_4Cht.period_re, N77_4Cht.period_im]
  rw [mem_strip, this]; exact hw

/-- The boundary height of a map which multiplies the period by `k`. -/
theorem Pre.bdry_add (h : Pre m F) (hm : 1 ≤ m) {k : ℤ} (hk : ∀ w ∈ openStrip m, F (w + per) = F w + k * per) (y : ℝ) :
    bdry m F (y + 2 * π) = bdry m F y + k * (2 * π) := by
  have := near_edge hm y
  have h1 := h.tendsto hm y
  have h2 := h.tendsto hm (y + 2 * π)
  have h3 : Tendsto (fun w : ℂ => w + per) (𝓝[openStrip m] ((y : ℂ) * I)) (𝓝[openStrip m] (((y + 2 * π : ℝ) : ℂ) * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have e : (((y + 2 * π : ℝ) : ℂ) * I) = y * I + per := by rw [per_eq]; push_cast; ring
      rw [e]
      exact ((by fun_prop : Continuous fun w : ℂ => w + per).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using strip_add 1 hw
  have h4 := tendsto_nhds_unique ((h2.comp h3).congr' (by
    filter_upwards [self_mem_nhdsWithin] with w hw using hk w hw)) (h1.add_const (k * per))
  have h5 := congrArg Complex.im h4
  simpa [N77_4Cht.period_im, N77_4Cht.period_re] using h5

theorem Uni.bdry_add (h : Uni m F) (hm : 1 ≤ m) (y : ℝ) : bdry m F (y + 2 * π) = bdry m F y + 2 * π := by
  have := h.pre.bdry_add hm (k := 1) (fun w hw => by rw [h.equi w hw]; simp) y
  simpa using this

theorem chain {D : ℝ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hD : ∀ y y' : ℝ, |y' - y| ≤ 1 / 2 → D y' ≤ q * D y) (n : ℕ) :
    ∀ y y' : ℝ, |y' - y| ≤ (n : ℝ) * (1 / 2) → D y' ≤ q ^ n * D y := by
  induction n with
  | zero =>
    intro y y' h
    have : y' = y := by
      have h1 : |y' - y| ≤ 0 := h.trans (by simp)
      linarith [abs_nonpos_iff.1 h1]
    simp [this]
  | succ n ih =>
    intro y y' h
    set z := y + (y' - y) * (n / (n + 1)) with hz
    have hn : (0 : ℝ) < n + 1 := by positivity
    push_cast at h
    have h1 : |z - y| ≤ n * (1 / 2) := by
      rw [hz, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / (n + 1))]
      calc |y' - y| * (n / (n + 1)) ≤ (n + 1) * (1 / 2) * (n / (n + 1)) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by field_simp
    have h2 : |y' - z| ≤ 1 / 2 := by
      have e : y' - z = (y' - y) * (1 / (n + 1)) := by rw [hz]; field_simp; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n + 1))]
      calc |y' - y| * (1 / (n + 1)) ≤ (n + 1) * (1 / 2) * (1 / (n + 1)) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by field_simp
    calc D y' ≤ q * D z := hD _ _ h2
      _ ≤ q * (q ^ n * D y) := mul_le_mul_of_nonneg_left (ih _ _ h1) hq
      _ = _ := by ring

/-- The constant of the edge lemma. -/
def edgeC : ℝ := ratio ^ 15

theorem one_le_edgeC : 1 ≤ edgeC := one_le_pow₀ one_le_ratio

theorem Uni.deriv_bounds (h : Uni m F) (hm : 1 ≤ m) (y : ℝ) :
    1 ≤ ratio ^ 14 * deriv (bdry m F) y ∧ deriv (bdry m F) y ≤ ratio ^ 14 := by
  have hq := zero_le_one.trans one_le_ratio
  have hD := h.pre.differentiable hm
  have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
  obtain ⟨ξ, hξ, e⟩ := exists_deriv_eq_slope (bdry m F) (show y < y + 2 * π by linarith) hD.continuous.continuousOn
    hD.differentiableOn
  rw [h.bdry_add hm, add_sub_cancel_left, add_sub_cancel_left, div_self h2π.ne'] at e
  have h7 : |ξ - y| ≤ (14 : ℕ) * (1 / 2) := by
    rw [abs_of_pos (by linarith [hξ.1])]; have := Real.pi_lt_d2; push_cast; linarith [hξ.2]
  have hc := chain hq (D := deriv (bdry m F)) (fun y y' hy => h.pre.bdry_ratio hm hy) 14
  constructor
  · rw [← e]; exact hc y ξ h7
  · have := hc ξ y (by rw [abs_sub_comm]; exact h7)
    rwa [e, mul_one] at this

/-- **The edge lemma.** -/
theorem Uni.edge_lemma (h : Uni m F) (hm : 1 ≤ m) :
    (∀ y y' : ℝ, y ≤ y' → (y' - y) / edgeC ≤ bdry m F y' - bdry m F y ∧ bdry m F y' - bdry m F y ≤ edgeC * (y' - y)) ∧
      ∀ w ∈ openStrip m, w.re ≤ 1 / 2 → (F w).re ≤ edgeC * w.re := by
  have hq := one_le_ratio
  have hq0 : 0 < ratio := one_pos.trans_le hq
  have h14 : ratio ^ 14 ≤ edgeC := pow_le_pow_right₀ hq (by norm_num)
  have hE := one_pos.trans_le one_le_edgeC
  have hD := h.pre.differentiable hm
  refine ⟨fun y y' hy => ⟨?_, ?_⟩, fun w hw h2 => ?_⟩
  · have := mul_sub_le_image_sub_of_le_deriv hD (C := edgeC⁻¹) (fun t => by
      have h1 := (h.deriv_bounds hm t).1
      have h2 : 0 < deriv (bdry m F) t := by
        by_contra hc
        nlinarith [pow_pos hq0 14, not_lt.1 hc]
      rw [inv_le_iff_one_le_mul₀ hE]
      nlinarith) hy
    rw [div_eq_inv_mul]; exact this
  · exact image_sub_le_mul_sub_of_deriv_le hD (fun t => ((h.deriv_bounds hm t).2).trans h14) hy
  · refine (h.pre.re_le hm hw h2).trans (mul_le_mul_of_nonneg_right ?_ hw.1.le)
    calc ratio * deriv (bdry m F) w.im ≤ ratio * ratio ^ 14 := mul_le_mul_of_nonneg_left (h.deriv_bounds hm _).2 hq0.le
      _ = edgeC := by rw [edgeC]; ring

theorem strip_line {x : ℝ} (hx : x ∈ Ioo 0 m) : ∀ z : ℂ, z.re = x → z ∈ openStrip m := fun z hz => by
  rw [mem_strip, hz]; exact hx

/-- The mean over a period. -/
theorem Uni.mean_eq (h : Uni m F) (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Ioo 0 m) : mean F x = 2 * π * x := by
  have hE := one_pos.trans_le one_le_edgeC
  have key : ∀ t ∈ Ioo 0 (min x (1 / 2)), |mean F x - 2 * π * x| ≤ 2 * π * (edgeC + 1) * t := by
    intro t ht
    have ht1 : t < x := ht.2.trans_le (min_le_left _ _)
    have ht2 : t < 1 / 2 := ht.2.trans_le (min_le_right _ _)
    have h1 := mean_slope h.dif h.equi ht1.le (fun z hz => ⟨ht.1.trans_le hz.1, hz.2.trans_lt hx.2⟩)
    have hl := strip_line (m := m) (x := t) ⟨ht.1, ht1.trans hx.2⟩
    have h2 : 0 ≤ mean F t := mean_nonneg fun z hz => (h.pos z (hl z hz)).le
    have h3 : mean F t ≤ 2 * π * (edgeC * t) := mean_le h.dif.continuousOn hl fun z hz => by
      have := (h.edge_lemma hm).2 z (hl z hz) (by rw [hz]; exact ht2.le)
      rwa [hz] at this
    have e : mean F x - 2 * π * x = mean F t - 2 * π * t := by linarith
    have hp : 0 < 2 * π * t := mul_pos Real.two_pi_pos ht.1
    have hp' : 0 < 2 * π * (edgeC * t) := by have := ht.1; positivity
    rw [e, abs_le]; constructor <;> nlinarith
  have h0 : |mean F x - 2 * π * x| ≤ 0 := by
    have h1 : Tendsto (fun t : ℝ => 2 * π * (edgeC + 1) * t) (𝓝[>] 0) (𝓝 (2 * π * (edgeC + 1) * 0)) :=
      ((by fun_prop : Continuous fun t : ℝ => 2 * π * (edgeC + 1) * t).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min x (1 / 2) from lt_min hx.1 (by norm_num))] with t ht using key t ht
  linarith [abs_nonpos_iff.1 h0]

end IGBlueprint.Lib.N80_3Fin.Edg
