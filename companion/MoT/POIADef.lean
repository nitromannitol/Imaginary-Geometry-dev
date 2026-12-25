import MoT.LevBasic

/-!
# Poisson random measures: the function `e^{-x}` on `[0,∞]`

`nexp x = e^{-x}` for `x ∈ [0,∞]`, with `e^{-∞} = 0`, as an element of `[0,∞]`. With it Laplace functionals `E e^{-N(f)}` are
Lebesgue integrals and need no integrability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.POIA

/-- `e^{-x}` for `x ∈ [0,∞]`, with `e^{-∞} = 0`. -/
def nexp (x : ℝ≥0∞) : ℝ≥0∞ := if x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-x.toReal))

@[simp] theorem nexp_top : nexp ⊤ = 0 := by simp [nexp]

@[simp] theorem nexp_zero : nexp 0 = 1 := by simp [nexp]

theorem nexp_of_ne_top {x : ℝ≥0∞} (h : x ≠ ⊤) : nexp x = ENNReal.ofReal (Real.exp (-x.toReal)) := by simp [nexp, h]

/-- `nexp` on real numbers. -/
theorem nexp_ofReal {x : ℝ} (h : 0 ≤ x) : nexp (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [nexp_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h]

theorem nexp_le_one (x : ℝ≥0∞) : nexp x ≤ 1 := by
  by_cases h : x = ⊤
  · simp [h]
  · rw [nexp_of_ne_top h, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    simp

theorem nexp_ne_top (x : ℝ≥0∞) : nexp x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (nexp_le_one x)

/-- `e^{-(x+y)} = e^{-x} e^{-y}`. -/
theorem nexp_add (x y : ℝ≥0∞) : nexp (x + y) = nexp x * nexp y := by
  by_cases hx : x = ⊤
  · simp [hx]
  by_cases hy : y = ⊤
  · simp [hy]
  rw [nexp_of_ne_top hx, nexp_of_ne_top hy, nexp_of_ne_top (by simp [hx, hy]), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ENNReal.toReal_add hx hy, neg_add]

theorem nexp_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) : nexp (∑ i ∈ s, x i) = ∏ i ∈ s, nexp (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, nexp_add, ih]

theorem nexp_nsmul (n : ℕ) (x : ℝ≥0∞) : nexp (n * x) = nexp x ^ n := by
  have := nexp_sum (Finset.range n) fun _ => x
  simpa using this

theorem nexp_eq_zero {x : ℝ≥0∞} : nexp x = 0 ↔ x = ⊤ := by
  by_cases h : x = ⊤
  · simp [h]
  · rw [nexp_of_ne_top h]
    simp [h, Real.exp_pos]

theorem nexp_strictAnti : StrictAnti nexp := by
  intro x y hxy
  have hx : x ≠ ⊤ := hxy.ne_top
  by_cases hy : y = ⊤
  · rw [hy, nexp_top]
    exact pos_iff_ne_zero.2 fun h => hx (nexp_eq_zero.1 h)
  · rw [nexp_of_ne_top hx, nexp_of_ne_top hy, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp, neg_lt_neg_iff]
    exact (ENNReal.toReal_lt_toReal hx hy).2 hxy

theorem nexp_antitone : Antitone nexp := nexp_strictAnti.antitone

theorem nexp_injective : Function.Injective nexp := nexp_strictAnti.injective

@[fun_prop] theorem continuous_nexp : Continuous nexp := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = ⊤
  · subst hx
    rw [ContinuousAt, nexp_top, ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (Real.exp (-r))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero)
    obtain ⟨r, hr, hr0⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 ε hε).and (eventually_ge_atTop 0)).exists
    filter_upwards [lt_mem_nhds (ENNReal.ofReal_lt_top (r := r))] with y hy
    exact (nexp_antitone hy.le).trans (by rwa [nexp_ofReal hr0])
  · have h1 : ContinuousAt (fun y : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-y.toReal))) x :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (Real.continuous_exp.continuousAt.comp (ENNReal.continuousAt_toReal hx).neg)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (nexp_of_ne_top hy).symm

@[fun_prop] theorem measurable_nexp : Measurable nexp := continuous_nexp.measurable

/-- `e^{-x}` as a real number. -/
theorem toReal_nexp {x : ℝ≥0∞} (h : x ≠ ⊤) : (nexp x).toReal = Real.exp (-x.toReal) := by
  rw [nexp_of_ne_top h, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- `1 - e^{-x} ≤ x`. -/
theorem one_sub_nexp_le (x : ℝ≥0∞) : 1 - nexp x ≤ x := by
  by_cases h : x = ⊤
  · simp [h]
  rw [nexp_of_ne_top h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  linarith [Real.add_one_le_exp (-x.toReal)]

theorem one_sub_nexp_le_one (x : ℝ≥0∞) : 1 - nexp x ≤ 1 := tsub_le_self

/-- `-log x` for `x ∈ [0,1]`, the inverse of `nexp`: `nexp (nlog x) = x`. -/
def nlog (x : ℝ≥0∞) : ℝ≥0∞ := if x = 0 then ⊤ else ENNReal.ofReal (-Real.log x.toReal)

theorem nexp_nlog {x : ℝ≥0∞} (h : x ≤ 1) : nexp (nlog x) = x := by
  by_cases hx : x = 0
  · simp [nlog, hx]
  have hx' : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hpos : 0 < x.toReal := ENNReal.toReal_pos hx hx'
  have hle : x.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [nlog, ite_eq_right hx, nexp_ofReal (by simpa using Real.log_nonpos hpos.le hle), neg_neg, Real.exp_log hpos,
    ENNReal.ofReal_toReal hx']

@[fun_prop] theorem measurable_nlog : Measurable nlog :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (Real.measurable_log.comp ENNReal.measurable_toReal).neg.ennreal_ofReal

open Classical in
/-- The law of a Poisson random measure of intensity `M`, a measure on the space of measures (junk: `0` if there is none; for σ-finite `M`
it exists and is the only one, `isPoisson_poissonLaw` and `hasLaw_poissonLaw`). -/
def poissonLaw {S : Type*} [MeasurableSpace S] (M : Measure S) : Measure (Measure S) :=
  if h : ∃ L : Measure (Measure S), Lev.IsPoisson (fun n : Measure S => n) M L then h.choose else 0

end MoT.POIA
