import IGBlueprint.Lib.LbHitC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Lemma force (IG.tex 8678-8733): a supermartingale bound for the gap with its clock

In the setting `LbHit.LbHyp` (the gap `X = x + e B + ∫ (κ cot(X/2) - m)`), let
`A_t = ∫₀ᵗ du / (2 sin²(X_u/2))` be the clock of the printed proof. For `h ≥ 0` of class `C³`
on `(0, 2π)` with

  `h'(y) (κ cot(y/2) - m) + e²/2 h''(y) - ν h(y) / (2 sin²(y/2)) ≤ C₀`   on `(0, 2π)`,

the observable `e^{-ν A} h(X)` minus `C₀ ∫ e^{-ν u/2} du` is a supermartingale up to the first
collision. Hence (`measure_sup_ge_le`)

  `P(G, ∃ t ≤ T before the first collision, y ≤ e^{-ν A_t} h(X_t)) ≤ (h(x) + C₀ J)/y`

whenever `∫₀ᵀ e^{-ν u/2} du ≤ J`. The proof is Itô (Leo's `Ito.martingale_itoLocalized`) for
`Φ((a, A), b) = e^{-ν A} h(a + e b)`, localized at the exit from a compact set, and Markov's
inequality. -/

namespace IGBlueprint.Lib.N20_2

open InteractingSLE IGBlueprint.Lib.LbHit

/-! ### The observable `e^{-ν A} h(a + e b)` -/

/-- The observable on `((a, A), b)`. -/
def ΦA (ν e : ℝ) (h : ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  Real.exp (-(ν * p.1.2)) * h (p.1.1 + e * p.2)

theorem contDiffOn_ΦA {ν e : ℝ} {h : ℝ → ℝ} {V : Set ℝ} (hC : ContDiffOn ℝ 3 h V) :
    ContDiffOn ℝ 3 (ΦA ν e h) {p | p.1.1 + e * p.2 ∈ V} := by
  have hL : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × ℝ => p.1.1 + e * p.2) := by fun_prop
  have hE : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × ℝ => Real.exp (-(ν * p.1.2))) := by fun_prop
  exact hE.contDiffOn.mul (hC.comp hL.contDiffOn fun p hp => hp)

/-- **The generator of `e^{-ν A} h(a + e b)`.** -/
theorem itoGen_ΦA {ν e : ℝ} {h h1 h2 : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hC : ContDiffOn ℝ 3 h V) (hd1 : ∀ y ∈ V, HasDerivAt h (h1 y) y)
    (hd2 : ∀ y ∈ V, HasDerivAt h1 (h2 y) y) {a A b va vA : ℝ} (hp : a + e * b ∈ V) :
    Ito.itoGen (ΦA ν e h) ((a, A), b) (va, vA) = Real.exp (-(ν * A)) *
      (h1 (a + e * b) * va + e ^ 2 / 2 * h2 (a + e * b) - ν * vA * h (a + e * b)) := by
  have hU : IsOpen {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ V} := hV.preimage (by fun_prop)
  have hΦ3 := contDiffOn_ΦA (ν := ν) (e := e) hC
  have hH2 : ContDiffAt ℝ 2 (ΦA ν e h) ((a, A), b) :=
    ((hΦ3.contDiffAt (hU.mem_nhds hp)).of_le (by norm_num))
  have hfst : Ito.partialFst (ΦA ν e h) ((a, A), b) (va, vA) =
      -(ν * vA) * Real.exp (-(ν * A)) * h (a + e * b) +
        Real.exp (-(ν * A)) * (h1 (a + e * b) * va) := by
    refine Ito.partialFst_eq_of_hasDerivAt (hH2.differentiableAt (by norm_num)) ?_
    have hline : HasDerivAt (fun t : ℝ => a + t * va + e * b) va 0 := by
      have := (((hasDerivAt_id' (0 : ℝ)).mul_const va).const_add a).add_const (e * b)
      simpa using this
    have hc := (hd1 _ hp).comp_of_eq (x := (0 : ℝ)) hline (by simp)
    have hA : HasDerivAt (fun t : ℝ => -(ν * (A + t * vA))) (-(ν * vA)) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).mul_const vA).const_add A).const_mul ν).neg.congr_deriv
        (by ring)
    have hprod := (hA.exp).mul hc
    have e1 : (fun t : ℝ => ΦA ν e h ((((a, A), b) : (ℝ × ℝ) × ℝ).1 + t • (va, vA),
        (((a, A), b) : (ℝ × ℝ) × ℝ).2)) =
        fun t => Real.exp (-(ν * (A + t * vA))) * (h ∘ fun t : ℝ => a + t * va + e * b) t := by
      funext t
      simp only [ΦA, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Function.comp]
    rw [e1]
    refine hprod.congr_deriv ?_
    simp only [zero_mul, add_zero, Function.comp]
    ring
  have hev : ∀ᶠ y in 𝓝 b, a + e * y ∈ V :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.preimage_mem_nhds
      (hV.mem_nhds hp)
  have hsnd : ∀ᶠ y in 𝓝 b, Ito.partialSnd (ΦA ν e h) ((a, A), y) =
      Real.exp (-(ν * A)) * (h1 (a + e * y) * e) := by
    filter_upwards [hev] with y hy
    have hU' : ((a, A), y) ∈ {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ V} := hy
    refine Ito.partialSnd_eq_of_hasDerivAt
      (((hΦ3.contDiffAt (hU.mem_nhds hU')).differentiableAt (by norm_num))) ?_
    have hline : HasDerivAt (fun y' : ℝ => a + e * y') e y := by
      simpa using ((hasDerivAt_id' y).const_mul e).const_add a
    show HasDerivAt (fun y' : ℝ => Real.exp (-(ν * A)) * h (a + e * y')) _ y
    exact ((hd1 _ hy).comp y hline).const_mul _
  have hss : Ito.partialSndSnd (ΦA ν e h) ((a, A), b) =
      Real.exp (-(ν * A)) * (h2 (a + e * b) * e * e) := by
    refine Ito.partialSndSnd_eq_of_hasDerivAt hH2 hsnd ?_
    have hline : HasDerivAt (fun y' : ℝ => a + e * y') e b := by
      simpa using ((hasDerivAt_id' b).const_mul e).const_add a
    exact (((hd2 _ hp).comp b hline).mul_const e).const_mul _
  rw [Ito.itoGen, hfst, hss]
  ring

/-! ### The clock and the localization -/

/-- The clock density, clamped at level `L`. -/
def clk (L y : ℝ) : ℝ := min (1 / (2 * Real.sin (y / 2) ^ 2)) L

theorem measurable_clk (L : ℝ) : Measurable (clk L) := by
  unfold clk
  exact (measurable_const.div (measurable_const.mul
    ((Real.measurable_sin.comp (measurable_id.div_const 2)).pow_const 2))).min measurable_const

theorem clk_nonneg {L : ℝ} (hL : 0 ≤ L) (y : ℝ) : 0 ≤ clk L y :=
  le_min (by positivity) hL

theorem clk_le (L y : ℝ) : clk L y ≤ L := min_le_right _ _

/-- The clamped clock. -/
def Acl {Ω : Type*} (L : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..t, clk L (X u.toNNReal ω)

/-- **The clock** `A_t = ∫₀ᵗ du / (2 sin²(X_u/2))`. -/
def Atr {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..t, 1 / (2 * Real.sin (X u.toNNReal ω / 2) ^ 2)

/-- Clamping into `[ℓ, 2π - ℓ]`. -/
def clampI (ℓ y : ℝ) : ℝ := max ℓ (min y (2 * π - ℓ))

theorem clampI_mem {ℓ : ℝ} (hℓ : ℓ ≤ π) (y : ℝ) : clampI ℓ y ∈ Icc ℓ (2 * π - ℓ) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clampI_of_mem {ℓ y : ℝ} (hy : y ∈ Icc ℓ (2 * π - ℓ)) : clampI ℓ y = y := by
  unfold clampI; rw [min_eq_left hy.2, max_eq_right hy.1]

theorem continuous_clampI (ℓ : ℝ) : Continuous (clampI ℓ) := by unfold clampI; fun_prop

/-- On `[ℓ, 2π - ℓ]` the half-angle sine is at least `sin(ℓ/2)`. -/
theorem sin_half_le {ℓ y : ℝ} (hℓ0 : 0 ≤ ℓ) (hy : y ∈ Icc ℓ (2 * π - ℓ)) :
    Real.sin (ℓ / 2) ≤ Real.sin (y / 2) := by
  have hpi := Real.pi_pos
  rcases le_total (y / 2) (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith [hy.1])
  · rw [← Real.sin_pi_sub (y / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
      (by linarith [hy.2])

theorem sin_half_pos {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) : 0 < Real.sin (y / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])

/-- The clamp level of `ℓ`. -/
def Lv (ℓ : ℝ) : ℝ := 1 / (2 * Real.sin (ℓ / 2) ^ 2)

theorem clk_eq {ℓ y : ℝ} (hℓ : ℓ ∈ Ioc 0 π) (hy : y ∈ Icc ℓ (2 * π - ℓ)) :
    clk (Lv ℓ) y = 1 / (2 * Real.sin (y / 2) ^ 2) := by
  unfold clk Lv
  refine min_eq_left ?_
  have h0 : 0 < Real.sin (ℓ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hℓ.1]) (by linarith [hℓ.2, Real.pi_pos])
  have h1 := sin_half_le hℓ.1.le hy
  have : Real.sin (ℓ / 2) ^ 2 ≤ Real.sin (y / 2) ^ 2 := by gcongr
  gcongr

theorem half_le_clk {ℓ y : ℝ} (hℓ : ℓ ∈ Ioc 0 π) (hy : y ∈ Icc ℓ (2 * π - ℓ)) :
    1 / 2 ≤ clk (Lv ℓ) y := by
  rw [clk_eq hℓ hy]
  have h0 : 0 < Real.sin (y / 2) := by
    have := sin_half_le hℓ.1.le hy
    have h0 : 0 < Real.sin (ℓ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hℓ.1]) (by linarith [hℓ.2, Real.pi_pos])
    linarith
  have h1 : Real.sin (y / 2) ^ 2 ≤ 1 := by
    rw [sq]; nlinarith [Real.sin_le_one (y / 2)]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem Lv_nonneg (ℓ : ℝ) : 0 ≤ Lv ℓ := by unfold Lv; positivity

end IGBlueprint.Lib.N20_2
