import IGBlueprint.Lib.SemimartTaylor

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Multidimensional Itô formula in martingale-problem form, in an arbitrary filtration

`ItoData P 𝓕 X M b a K`: on a filtered probability space,
* `Mⁱ` (`i ∈ ι`, finite) are martingales with continuous paths, bounded by `K`;
* the brackets are absolutely continuous: `MⁱMʲ − ∫₀ᵗ aⁱʲ` are martingales, with `|aⁱʲ| ≤ K`,
  `aⁱⁱ ≥ 0`, and `aⁱʲ(·, ω)` measurable;
* `X = M + ∫₀ᵗ b` with `|bⁱ| ≤ K`, `bⁱ(·, ω)` measurable, and `X` adapted.

**`ItoData.integral_mul_sub_eq_zero`**: for `F ∈ C³` with `|F|, ‖DF‖, ‖D²F‖ ≤ C` and `D²F`
`C`-Lipschitz, and every bounded `𝓕_s`-measurable `ξ`,
`E[ξ (F(X_t) − F(X_s) − ∫ₛᵗ (DF(X) b + ½ ∑ aⁱʲ ∂ᵢ∂ⱼF(X)) du)] = 0`.

No stochastic integral is used: this is Revuz–Yor IV.3.3 in martingale-problem form, by the
Taylor expansion along uniform partitions (as in Leo's scalar `Spec/Ito/GenTaylor`), with the
martingale terms vanishing against the past, the bracket and drift sums converging pathwise
(`tendsto_riemann_density`) and the cubic sums vanishing in `L¹`
(`tendsto_sum_integral_abs_cube_density`). -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vector of martingales. -/
def Mv (M : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ι → ℝ := fun i => M i t ω

/-- The drift part. -/
def Dv (b : ι → ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ι → ℝ := fun i => ∫ u in (0 : ℝ)..t, b i u ω

/-- The brackets. -/
def Ab (a : ι → ι → ℝ → Ω → ℝ) (i j : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..t, a i j u ω

/-- **The data of the multidimensional Itô formula.** -/
structure ItoData (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ι → ℝ)
    (M : ι → ℝ≥0 → Ω → ℝ) (b : ι → ℝ → Ω → ℝ) (a : ι → ι → ℝ → Ω → ℝ) (K : ℝ) : Prop where
  K_nonneg : 0 ≤ K
  mart : ∀ i, Martingale (M i) 𝓕 P
  bdd : ∀ i t ω, |M i t ω| ≤ K
  cont : ∀ i ω, Continuous fun t => M i t ω
  bracket : ∀ i j, Martingale (fun t ω => M i t ω * M j t ω - Ab a i j t ω) 𝓕 P
  a_bdd : ∀ i j u ω, |a i j u ω| ≤ K
  a_nonneg : ∀ i u ω, 0 ≤ a i i u ω
  a_meas : ∀ i j ω, Measurable fun u => a i j u ω
  b_bdd : ∀ i u ω, |b i u ω| ≤ K
  b_meas : ∀ i ω, Measurable fun u => b i u ω
  eq : ∀ t ω, X t ω = Mv M t ω + Dv b t ω
  adapted : StronglyAdapted 𝓕 X

/-- A bounded measurable density is interval integrable. -/
theorem intervalIntegrable_of_bdd {β : ℝ → ℝ} (hβ : Measurable β) {K : ℝ} (hK : ∀ u, |β u| ≤ K)
    (p q : ℝ) : IntervalIntegrable β volume p q :=
  (intervalIntegrable_const (c := K)).mono_fun' hβ.aestronglyMeasurable
    (.of_forall fun u => by show ‖β u‖ ≤ K; rw [Real.norm_eq_abs]; exact hK u)

/-- The integral of a bounded density over `[p, q]` is at most `K (q - p)`. -/
theorem abs_integral_le_of_bdd {β : ℝ → ℝ} {K : ℝ} (hK : ∀ u, |β u| ≤ K) {p q : ℝ}
    (hpq : p ≤ q) : |∫ u in p..q, β u| ≤ K * (q - p) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := K)
    (f := β) (fun u _ => by rw [Real.norm_eq_abs]; exact hK u)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hpq)] at this

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

/-! ### Increments -/

theorem Dv_sub (i : ι) (p q : ℝ≥0) (ω : Ω) :
    Dv b q ω i - Dv b p ω i = ∫ u in (p : ℝ)..q, b i u ω :=
  intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_bdd (h.b_meas i ω) (fun u => h.b_bdd i u ω) _ _)
    (intervalIntegrable_of_bdd (h.b_meas i ω) (fun u => h.b_bdd i u ω) _ _)

theorem Ab_sub (i j : ι) (p q : ℝ≥0) (ω : Ω) :
    Ab a i j q ω - Ab a i j p ω = ∫ u in (p : ℝ)..q, a i j u ω :=
  intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_bdd (h.a_meas i j ω) (fun u => h.a_bdd i j u ω) _ _)
    (intervalIntegrable_of_bdd (h.a_meas i j ω) (fun u => h.a_bdd i j u ω) _ _)

theorem abs_Dv_sub_le (i : ι) {p q : ℝ≥0} (hpq : p ≤ q) (ω : Ω) :
    |Dv b q ω i - Dv b p ω i| ≤ K * ((q : ℝ) - p) := by
  rw [h.Dv_sub]
  exact abs_integral_le_of_bdd (fun u => h.b_bdd i u ω) (NNReal.coe_le_coe.2 hpq)

theorem norm_Dv_sub_le {p q : ℝ≥0} (hpq : p ≤ q) (ω : Ω) :
    ‖Dv b q ω - Dv b p ω‖ ≤ K * ((q : ℝ) - p) :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg h.K_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hpq)))).2
    fun i => by rw [Real.norm_eq_abs]; exact h.abs_Dv_sub_le i hpq ω

theorem abs_Ab_sub_le (i j : ι) {p q : ℝ≥0} (hpq : p ≤ q) (ω : Ω) :
    |Ab a i j q ω - Ab a i j p ω| ≤ K * ((q : ℝ) - p) := by
  rw [h.Ab_sub]
  exact abs_integral_le_of_bdd (fun u => h.a_bdd i j u ω) (NNReal.coe_le_coe.2 hpq)

theorem abs_M_sub_le (i : ι) (p q : ℝ≥0) (ω : Ω) : |M i q ω - M i p ω| ≤ 2 * K :=
  MathFin.LevyQuadraticSums.abs_sub_le_two_mul (h.bdd i) p q ω

theorem norm_Mv_sub_le (p q : ℝ≥0) (ω : Ω) : ‖Mv M q ω - Mv M p ω‖ ≤ 2 * K :=
  (pi_norm_le_iff_of_nonneg (by linarith [h.K_nonneg])).2 fun i => by
    rw [Real.norm_eq_abs]; exact h.abs_M_sub_le i p q ω

theorem X_succ (p q : ℝ≥0) (ω : Ω) :
    X q ω = X p ω + ((Mv M q ω - Mv M p ω) + (Dv b q ω - Dv b p ω)) := by
  rw [h.eq q ω, h.eq p ω]; abel

/-! ### Continuity and measurability -/

theorem continuous_Dv (ω : Ω) : Continuous fun t : ℝ≥0 => Dv b t ω := by
  refine continuous_pi fun i => ?_
  have hc : Continuous fun r : ℝ => ∫ u in (0 : ℝ)..r, b i u ω :=
    intervalIntegral.continuous_primitive
      (fun p q => intervalIntegrable_of_bdd (h.b_meas i ω) (fun u => h.b_bdd i u ω) p q) 0
  exact hc.comp NNReal.continuous_coe

theorem continuous_X (ω : Ω) : Continuous fun t => X t ω := by
  have : (fun t => X t ω) = fun t => Mv M t ω + Dv b t ω := funext fun t => h.eq t ω
  rw [this]
  exact (continuous_pi fun i => h.cont i ω).add (h.continuous_Dv ω)

theorem continuous_X_real (ω : Ω) : Continuous fun u : ℝ => X u.toNNReal ω :=
  (h.continuous_X ω).comp continuous_real_toNNReal

theorem measurable_X (t : ℝ≥0) : Measurable (X t) :=
  ((h.adapted t).mono (𝓕.le t)).measurable

theorem measurable_M (i : ι) (t : ℝ≥0) : Measurable (M i t) :=
  (((h.mart i).stronglyAdapted t).mono (𝓕.le t)).measurable

theorem measurable_Mv (t : ℝ≥0) : Measurable (Mv M t) :=
  measurable_pi_iff.2 fun i => h.measurable_M i t

theorem measurable_Dv (t : ℝ≥0) : Measurable (Dv b t) := by
  have : Dv b t = fun ω => X t ω - Mv M t ω := funext fun ω => by rw [h.eq t ω]; abel
  rw [this]; exact (h.measurable_X t).sub (h.measurable_Mv t)

theorem measurable_Ab (i j : ι) (t : ℝ≥0) : Measurable (Ab a i j t) := by
  have hQ := (((h.bracket i j).stronglyAdapted t).mono (𝓕.le t)).measurable
  have : Ab a i j t = fun ω => M i t ω * M j t ω - (M i t ω * M j t ω - Ab a i j t ω) :=
    funext fun ω => by ring
  rw [this]
  exact ((h.measurable_M i t).mul (h.measurable_M j t)).sub hQ

/-! ### The martingale terms vanish against the past -/

theorem integral_mul_martTerm_eq_zero {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ}
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    {p q : ℝ≥0} (hpq : p ≤ q) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 p] ξ)
    (hξb : ∀ ω, |ξ ω| ≤ 1) :
    ∫ ω, ξ ω * martTerm F (X p ω) (Mv M q ω - Mv M p ω)
      (fun i j => Ab a i j q ω - Ab a i j p ω) ∂P = 0 := by
  have hXp : StronglyMeasurable[𝓕 p] (X p) := h.adapted p
  have hV1 (i : ι) : StronglyMeasurable[𝓕 p] (fun ω => ξ ω * D1 F (X p ω) i) :=
    hξ.mul ((continuous_D1 hF i).comp_stronglyMeasurable hXp)
  have hV2 (i j : ι) : StronglyMeasurable[𝓕 p] (fun ω => ξ ω * D2 F (X p ω) i j) :=
    hξ.mul ((continuous_D2 hF i j).comp_stronglyMeasurable hXp)
  have hb1 (i : ι) (ω : Ω) : |ξ ω * D1 F (X p ω) i| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hξb ω) (abs_nonneg _)).trans
      (by simpa using abs_D1_le hD1 (X p ω) i)
  have hb2 (i j : ι) (ω : Ω) : |ξ ω * D2 F (X p ω) i j| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hξb ω) (abs_nonneg _)).trans
      (by simpa using abs_D2_le hD2 (X p ω) i j)
  have z1 (i : ι) := MathFin.LevyQuadraticSums.integral_mul_increment_eq_zero (h.mart i) hpq
    (hV1 i) (hb1 i)
  have z2 (i j : ι) := integral_mul_cross_increment_sub (P := P) (h.mart i) (h.mart j)
    (h.bracket i j) (h.bdd i) (h.bdd j) hpq (hV2 i j) (hb2 i j)
  have i1 (i : ι) : Integrable (fun ω => (ξ ω * D1 F (X p ω) i) * (M i q ω - M i p ω)) P :=
    (((h.mart i).integrable q).sub ((h.mart i).integrable p)).bdd_mul
      ((hV1 i).mono (𝓕.le p)).aestronglyMeasurable (.of_forall (hb1 i))
  have i2 (i j : ι) : Integrable (fun ω => (ξ ω * D2 F (X p ω) i j) *
      ((M i q ω - M i p ω) * (M j q ω - M j p ω) - (Ab a i j q ω - Ab a i j p ω))) P := by
    have hm : Measurable fun ω => (M i q ω - M i p ω) * (M j q ω - M j p ω) -
        (Ab a i j q ω - Ab a i j p ω) :=
      (((h.measurable_M i q).sub (h.measurable_M i p)).mul
        ((h.measurable_M j q).sub (h.measurable_M j p))).sub
        ((h.measurable_Ab i j q).sub (h.measurable_Ab i j p))
    have hint : Integrable (fun ω => (M i q ω - M i p ω) * (M j q ω - M j p ω) -
        (Ab a i j q ω - Ab a i j p ω)) P := by
      refine (integrable_const ((2 * K) * (2 * K) + K * ((q : ℝ) - p))).mono'
        hm.aestronglyMeasurable (.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ (h.abs_Ab_sub_le i j hpq ω))
      rw [abs_mul]
      exact mul_le_mul (h.abs_M_sub_le i p q ω) (h.abs_M_sub_le j p q ω) (abs_nonneg _)
        (by linarith [h.K_nonneg])
    exact hint.bdd_mul ((hV2 i j).mono (𝓕.le p)).aestronglyMeasurable (.of_forall (hb2 i j))
  have heq : (fun ω => ξ ω * martTerm F (X p ω) (Mv M q ω - Mv M p ω)
      (fun i j => Ab a i j q ω - Ab a i j p ω)) = fun ω =>
      ∑ i, (ξ ω * D1 F (X p ω) i) * (M i q ω - M i p ω) + (1 / 2) * ∑ i, ∑ j,
        (ξ ω * D2 F (X p ω) i j) * ((M i q ω - M i p ω) * (M j q ω - M j p ω) -
          (Ab a i j q ω - Ab a i j p ω)) := by
    funext ω
    simp only [martTerm, Mv, Pi.sub_apply]
    rw [mul_add, Finset.mul_sum, mul_left_comm, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [heq, integral_add (integrable_finset_sum _ fun i _ => i1 i)
    ((integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => i2 i j).const_mul _),
    integral_finset_sum _ fun i _ => i1 i, integral_const_mul,
    integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => i2 i j]
  simp only [z1, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
  rw [integral_finset_sum _ fun j _ => i2 i j]
  exact Finset.sum_eq_zero fun j _ => z2 i j

end ItoData

end IGBlueprint.Lib.Semimart
