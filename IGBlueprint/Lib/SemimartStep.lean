import IGBlueprint.Lib.SemimartRiemann
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # One step of the multidimensional Itô expansion

* `clm_apply_eq_sum`, `bilin_apply_eq_sum`: coordinates of linear and bilinear maps on `ι → ℝ`;
* `norm_cube_le`: `‖v‖³ ≤ d² ∑ᵢ |vᵢ|³`;
* `integral_mul_cross_increment_sub`: if `Mⁱ, Mʲ` and `MⁱMʲ − A` are martingales (`Mⁱ, Mʲ` bounded),
  then `E[V((ΔMⁱ)(ΔMʲ) − ΔA)] = 0` for bounded `𝓕_a`-measurable `V`;
* `tendsto_sum_integral_abs_cube_density`: for a bounded continuous martingale whose square is
  compensated by `∫₀ᵗ α` with `0 ≤ α ≤ K`, the cubic sums on the uniform grid vanish in `L¹`
  (MathFin's slow-clock statement after rescaling). -/

section Coord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `i`-th unit vector. -/
abbrev e (i : ι) : ι → ℝ := Pi.single i 1

theorem sum_single_smul (v : ι → ℝ) : ∑ i, v i • e i = v := by
  ext j
  simp [e, Pi.single_apply, Finset.sum_apply]

theorem clm_apply_eq_sum (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) : L v = ∑ i, v i * L (e i) := by
  conv_lhs => rw [← sum_single_smul v]
  simp [map_sum, map_smul, smul_eq_mul]

theorem bilin_apply_eq_sum (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (v w : ι → ℝ) :
    B v w = ∑ i, ∑ j, v i * w j * B (e i) (e j) := by
  rw [clm_apply_eq_sum (B v) w]
  rw [show B v = ∑ i, v i • B (e i) by
    conv_lhs => rw [← sum_single_smul v]
    simp [map_sum, map_smul]]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem norm_e_le (i : ι) : ‖e i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = i
  · subst h; simp [e]
  · simp [e, Pi.single_apply, h]

theorem abs_clm_e_le (L : (ι → ℝ) →L[ℝ] ℝ) (i : ι) : |L (e i)| ≤ ‖L‖ := by
  have := L.le_opNorm (e i)
  rw [Real.norm_eq_abs] at this
  exact this.trans (by simpa using mul_le_mul_of_nonneg_left (norm_e_le i) (norm_nonneg L))

theorem abs_bilin_e_le (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (i j : ι) :
    |B (e i) (e j)| ≤ ‖B‖ := by
  have h1 := (B (e i)).le_opNorm (e j)
  have h2 := B.le_opNorm (e i)
  rw [Real.norm_eq_abs] at h1
  have h3 : ‖B (e i)‖ * ‖e j‖ ≤ ‖B (e i)‖ :=
    by simpa using mul_le_mul_of_nonneg_left (norm_e_le j) (norm_nonneg (B (e i)))
  have h4 : ‖B‖ * ‖e i‖ ≤ ‖B‖ :=
    by simpa using mul_le_mul_of_nonneg_left (norm_e_le i) (norm_nonneg B)
  linarith

theorem abs_bilin_le (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (v w : ι → ℝ) :
    |B v w| ≤ ‖B‖ * ‖v‖ * ‖w‖ := by
  have h1 := (B v).le_opNorm w
  have h2 := B.le_opNorm v
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

theorem norm_le_sum_abs (v : ι → ℝ) : ‖v‖ ≤ ∑ i, |v i| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (v i))).2 fun i => by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)

theorem norm_cube_le (v : ι → ℝ) :
    ‖v‖ ^ 3 ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ i, |v i| ^ 3 := by
  have h1 : ‖v‖ ^ 3 ≤ (∑ i, |v i|) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_sum_abs v) 3
  have h2 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i => |v i|)
    (fun i _ => abs_nonneg _) 2
  rw [Finset.card_univ] at h2
  exact h1.trans h2

end Coord

section Mart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- **Cross brackets tested against the bounded past.** -/
theorem integral_mul_cross_increment_sub {Mi Mj A : ℝ≥0 → Ω → ℝ} (hMi : Martingale Mi 𝓕 P)
    (hMj : Martingale Mj 𝓕 P) (hQ : Martingale (fun t ω => Mi t ω * Mj t ω - A t ω) 𝓕 P)
    {K : ℝ} (hKi : ∀ t ω, |Mi t ω| ≤ K) (hKj : ∀ t ω, |Mj t ω| ≤ K)
    {a b : ℝ≥0} (hab : a ≤ b) {V : Ω → ℝ} (hV : StronglyMeasurable[𝓕 a] V) {C : ℝ}
    (hC : ∀ ω, |V ω| ≤ C) :
    ∫ ω, V ω * ((Mi b ω - Mi a ω) * (Mj b ω - Mj a ω) - (A b ω - A a ω)) ∂P = 0 := by
  have hVm := (hV.mono (𝓕.le a)).aestronglyMeasurable (μ := P)
  have hVi : StronglyMeasurable[𝓕 a] (fun ω => V ω * Mi a ω) := hV.mul (hMi.stronglyAdapted a)
  have hVj : StronglyMeasurable[𝓕 a] (fun ω => V ω * Mj a ω) := hV.mul (hMj.stronglyAdapted a)
  have hbi : ∀ ω, |V ω * Mi a ω| ≤ C * K := fun ω => by
    rw [abs_mul]; exact mul_le_mul (hC ω) (hKi a ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
  have hbj : ∀ ω, |V ω * Mj a ω| ≤ C * K := fun ω => by
    rw [abs_mul]; exact mul_le_mul (hC ω) (hKj a ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
  have z1 := MathFin.LevyQuadraticSums.integral_mul_increment_eq_zero hQ hab hV hC
  have z2 := MathFin.LevyQuadraticSums.integral_mul_increment_eq_zero hMj hab hVi hbi
  have z3 := MathFin.LevyQuadraticSums.integral_mul_increment_eq_zero hMi hab hVj hbj
  have i1 : Integrable (fun ω => V ω * ((Mi b ω * Mj b ω - A b ω) -
      (Mi a ω * Mj a ω - A a ω))) P :=
    ((hQ.integrable b).sub (hQ.integrable a)).bdd_mul hVm (.of_forall hC)
  have i2 : Integrable (fun ω => (V ω * Mi a ω) * (Mj b ω - Mj a ω)) P :=
    ((hMj.integrable b).sub (hMj.integrable a)).bdd_mul
      (hVi.mono (𝓕.le a)).aestronglyMeasurable (.of_forall hbi)
  have i3 : Integrable (fun ω => (V ω * Mj a ω) * (Mi b ω - Mi a ω)) P :=
    ((hMi.integrable b).sub (hMi.integrable a)).bdd_mul
      (hVj.mono (𝓕.le a)).aestronglyMeasurable (.of_forall hbj)
  calc ∫ ω, V ω * ((Mi b ω - Mi a ω) * (Mj b ω - Mj a ω) - (A b ω - A a ω)) ∂P
      = ∫ ω, (V ω * ((Mi b ω * Mj b ω - A b ω) - (Mi a ω * Mj a ω - A a ω)) -
          (V ω * Mi a ω) * (Mj b ω - Mj a ω) - (V ω * Mj a ω) * (Mi b ω - Mi a ω)) ∂P :=
        integral_congr_ae (.of_forall fun ω => by ring)
    _ = 0 := by
        have e1 := integral_sub (i1.sub i2) i3
        have e2 := integral_sub i1 i2
        simp only [Pi.sub_apply] at e1 e2
        rw [e1, e2, z1, z2, z3]; ring

/-- **Cubic sums for a bracket with bounded density.** -/
theorem tendsto_sum_integral_abs_cube_density {M : ℝ≥0 → Ω → ℝ} {α : ℝ → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {K : ℝ} (hK : ∀ t ω, |M t ω| ≤ K)
    (hc : ∀ ω, Continuous fun t => M t ω)
    (hQ : Martingale (fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω) 𝓕 P)
    (hα0 : ∀ u ω, 0 ≤ α u ω) (hαK : ∀ u ω, α u ω ≤ K) (hαm : ∀ ω, Measurable fun u => α u ω)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      ∫ ω, |M (grid s t n (k + 1)) ω - M (grid s t n k) ω| ^ 3 ∂P) atTop (𝓝 0) := by
  set L : ℝ := max K 0 + 1 with hL
  have hL0 : 0 < L := by positivity
  have hKL : K ≤ L := by rw [hL]; linarith [le_max_left K 0]
  set c : ℝ := Real.sqrt L with hcdef
  have hc0 : 0 < c := Real.sqrt_pos.2 hL0
  have hcL : c ^ 2 = L := Real.sq_sqrt hL0.le
  have hαi : ∀ ω (p q : ℝ), IntervalIntegrable (fun u => α u ω) volume p q := fun ω p q =>
    (intervalIntegrable_const (c := K)).mono_fun' (hαm ω).aestronglyMeasurable
      (.of_forall fun u => by
        show ‖α u ω‖ ≤ K; rw [Real.norm_eq_abs, abs_of_nonneg (hα0 u ω)]; exact hαK u ω)
  set M' : ℝ≥0 → Ω → ℝ := fun t ω => c⁻¹ * M t ω
  set A' : ℝ≥0 → Ω → ℝ := fun t ω => L⁻¹ * ∫ u in (0 : ℝ)..t, α u ω
  have hA' : MathFin.LevyQuadraticSums.IsSlowClock A' := by
    refine ⟨fun ω => by simp [A'], fun p q hpq ω => ?_, fun p q hpq ω => ?_⟩
    · have hpq' : (p : ℝ) ≤ q := NNReal.coe_le_coe.2 hpq
      have h := intervalIntegral.integral_interval_sub_left (hαi ω 0 q) (hαi ω 0 p)
      have hn : 0 ≤ ∫ u in (p : ℝ)..q, α u ω :=
        intervalIntegral.integral_nonneg hpq' fun u _ => hα0 u ω
      simp only [A', ← mul_sub, h]
      exact mul_nonneg (inv_nonneg.2 hL0.le) hn
    · have hpq' : (p : ℝ) ≤ q := NNReal.coe_le_coe.2 hpq
      have h := intervalIntegral.integral_interval_sub_left (hαi ω 0 q) (hαi ω 0 p)
      have hb : ∫ u in (p : ℝ)..q, α u ω ≤ L * ((q : ℝ) - p) := by
        have := intervalIntegral.integral_mono_on hpq' (hαi ω p q)
          (intervalIntegrable_const (c := L)) fun u _ => (hαK u ω).trans hKL
        simpa [intervalIntegral.integral_const, mul_comm] using this
      simp only [A', ← mul_sub, h]
      rw [inv_mul_le_iff₀ hL0]; exact hb
  have hM' : Martingale M' 𝓕 P := by
    have := hM.smul c⁻¹
    convert this using 1
    funext t ω
    simp [M']
  have hQ' : Martingale (fun t ω => M' t ω ^ 2 - A' t ω) 𝓕 P := by
    have := hQ.smul L⁻¹
    convert this using 1
    funext t ω
    simp only [M', A', Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hcL]
    ring
  have hK' : ∀ t ω, |M' t ω| ≤ c⁻¹ * K := fun t ω => by
    simp only [M', abs_mul, abs_inv, abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_left (hK t ω) (inv_nonneg.2 hc0.le)
  have hc' : ∀ ω, Continuous fun t => M' t ω := fun ω => continuous_const.mul (hc ω)
  have hlim := MathFin.LevyQuadraticSums.tendsto_sum_integral_abs_cube hA' hM' hK' hc' hst hQ'
  have hlim' := hlim.const_mul (c ^ 3)
  rw [mul_zero] at hlim'
  refine hlim'.congr fun n => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [M']
  rw [← mul_sub, abs_mul, mul_pow, abs_inv, abs_of_pos hc0, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 3 hc0.ne'), one_mul]

end Mart

end IGBlueprint.Lib.Semimart
