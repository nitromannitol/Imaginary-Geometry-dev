import IGBlueprint.Lib.N29_4FinPart

/-!
# Node 29.4: a bracket identifies a drift

Abstract form of "comparing its bracket with `-2cA`" (IG.tex 12362-12380). `A` and `N` are bounded
continuous martingales, `c² A² - κ` and `c A N - J` are martingales, `κ` and `J` have bounded
variation, and pathwise `ΔN = α ΔA + O(ΔA² + Δν)` with `ν` monotone. Then `dJ = c⁻¹ α dκ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4Fin

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A uniform bound of the second moments lets small events be ignored. -/
theorem tendsto_zero_of_good [IsProbabilityMeasure P] {X S : ℕ → Ω → ℝ} {C D : ℝ}
    (hXm : ∀ n, Measurable (X n)) (hSm : ∀ n, Measurable (S n))
    (hX0 : ∀ n ω, 0 ≤ X n ω) (hS0 : ∀ n ω, 0 ≤ S n ω)
    (hXS : ∀ n ω, X n ω ≤ C * (S n ω + 1))
    (hSi : ∀ n, Integrable (fun ω => S n ω ^ 2) P) (hS : ∀ n, ∫ ω, S n ω ^ 2 ∂P ≤ D)
    (hgood : ∀ ω, ∀ ε > 0, ∀ᶠ n in atTop, X n ω ≤ ε * (S n ω + 1)) :
    Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 0) := by
  have hD : 0 ≤ D := (integral_nonneg fun ω => sq_nonneg _).trans (hS 0)
  -- the truncated ratio
  set Y : ℕ → Ω → ℝ := fun n ω => X n ω / (S n ω + 1) with hY
  have hp : ∀ n ω, 0 < S n ω + 1 := fun n ω => by linarith [hS0 n ω]
  have hYm : ∀ n, Measurable (Y n) := fun n => (hXm n).div ((hSm n).add_const 1)
  have hY0 : ∀ n ω, 0 ≤ Y n ω := fun n ω => div_nonneg (hX0 n ω) (hp n ω).le
  have hYC : ∀ n ω, Y n ω ≤ C := fun n ω => (div_le_iff₀ (hp n ω)).2 (hXS n ω)
  have hYt : ∀ ω, Tendsto (fun n => Y n ω) atTop (𝓝 0) := fun ω => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hgood ω (ε / 2) (by linarith)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hY0 n ω)]
    have : Y n ω ≤ ε / 2 := (div_le_iff₀ (hp n ω)).2 hn
    linarith
  have hY2 : Tendsto (fun n => ∫ ω, Y n ω ^ 2 ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n ω => Y n ω ^ 2)
      (f := fun _ => 0) (fun _ => C ^ 2) (fun n => ((hYm n).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hY0 n ω) (hYC n ω) 2)
      (ae_of_all _ fun ω => by simpa using (hYt ω).pow 2)
    simpa using this
  have hYi : ∀ n, Integrable (fun ω => Y n ω ^ 2) P := fun n =>
    Integrable.of_bound ((hYm n).pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hY0 n ω) (hYC n ω) 2)
  -- Young's inequality
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (4 * D + 5) with hδ
  have hδ0 : 0 < δ := by positivity
  have hev := hY2.eventually (gt_mem_nhds (show (0 : ℝ) < ε * δ / 2 by positivity))
  filter_upwards [hev] with n hn
  have hle : ∀ ω, X n ω ≤ δ * (S n ω ^ 2 + 1) + δ⁻¹ * Y n ω ^ 2 / 2 := fun ω => by
    have h1 : X n ω = Y n ω * (S n ω + 1) := by
      simp only [hY]; field_simp [(hp n ω).ne']
    have h2 : Y n ω * (S n ω + 1) ≤ δ * (S n ω + 1) ^ 2 / 2 + δ⁻¹ * Y n ω ^ 2 / 2 := by
      have h3 := sq_nonneg (δ * (S n ω + 1) - Y n ω)
      have h4 : δ * (S n ω + 1) ^ 2 / 2 + δ⁻¹ * Y n ω ^ 2 / 2 - Y n ω * (S n ω + 1) =
          δ⁻¹ * (δ * (S n ω + 1) - Y n ω) ^ 2 / 2 := by field_simp; ring
      have h5 : 0 ≤ δ⁻¹ * (δ * (S n ω + 1) - Y n ω) ^ 2 / 2 := by positivity
      linarith
    rw [h1]
    nlinarith [sq_nonneg (S n ω - 1)]
  have hi1 : Integrable (fun ω => δ * (S n ω ^ 2 + 1)) P :=
    ((hSi n).add (integrable_const 1)).const_mul δ
  have hi2 : Integrable (fun ω => δ⁻¹ * Y n ω ^ 2 / 2) P := ((hYi n).const_mul _).div_const _
  have hXi : Integrable (X n) P := by
    refine (hi1.add hi2).mono' (hXm n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hX0 n ω)]
    exact hle ω
  have hint : ∫ ω, X n ω ∂P ≤ δ * (D + 1) + δ⁻¹ * (∫ ω, Y n ω ^ 2 ∂P) / 2 := by
    refine (integral_mono hXi (hi1.add hi2) hle).trans ?_
    have e := integral_add hi1 hi2
    simp only [Pi.add_apply]
    rw [e, integral_const_mul, integral_div, integral_const_mul,
      integral_add (hSi n) (integrable_const 1)]
    have : ∫ _ω, (1 : ℝ) ∂P = 1 := by simp
    rw [this]
    gcongr
    exact hS n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hX0 n))]
  have h6 : δ⁻¹ * (∫ ω, Y n ω ^ 2 ∂P) / 2 < ε / 4 := by
    calc δ⁻¹ * (∫ ω, Y n ω ^ 2 ∂P) / 2 < δ⁻¹ * (ε * δ / 2) / 2 := by gcongr
      _ = ε / 4 := by field_simp; ring
  have h7 : δ * (D + 1) ≤ ε / 4 := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

variable [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 mΩ} {A N J I κ α ν : ℝ≥0 → Ω → ℝ} {c K : ℝ}

/-- The martingale part of one increment of `J - I`. -/
def xi (A N J κ α : ℝ≥0 → Ω → ℝ) (c : ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  (c * ((A t ω - A s ω) * (N t ω - N s ω)) - (J t ω - J s ω)) -
    c⁻¹ * (α s ω * (c ^ 2 * (A t ω - A s ω) ^ 2 - (κ t ω - κ s ω)))

/-- The remainder. -/
def rem (A N _J I κ α : ℝ≥0 → Ω → ℝ) (c : ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  c * ((A t ω - A s ω) * ((N t ω - N s ω) - α s ω * (A t ω - A s ω))) -
    ((I t ω - I s ω) - c⁻¹ * (α s ω * (κ t ω - κ s ω)))

theorem split_incr (hc : c ≠ 0) (s t : ℝ≥0) (ω : Ω) :
    (J t ω - I t ω) - (J s ω - I s ω) = rem A N J I κ α c s t ω - xi A N J κ α c s t ω := by
  unfold rem xi; field_simp; ring

section

variable (hA : Martingale A 𝓖 P) (hN : Martingale N 𝓖 P)
  (hAA : Martingale (fun t ω => c ^ 2 * A t ω ^ 2 - κ t ω) 𝓖 P)
  (hAN : Martingale (fun t ω => c * (A t ω * N t ω) - J t ω) 𝓖 P)
  (hAm : ∀ t, Measurable[𝓖 t] (A t)) (hNm : ∀ t, Measurable[𝓖 t] (N t))
  (hJm : ∀ t, Measurable[𝓖 t] (J t)) (hIm : ∀ t, Measurable[𝓖 t] (I t))
  (hκm : ∀ t, Measurable[𝓖 t] (κ t)) (hαm : ∀ t, Measurable[𝓖 t] (α t))
  (hAb : ∀ t ω, |A t ω| ≤ K) (hNb : ∀ t ω, |N t ω| ≤ K) (hJb : ∀ t ω, |J t ω| ≤ K)
  (hIb : ∀ t ω, |I t ω| ≤ K) (hκb : ∀ t ω, |κ t ω| ≤ K) (hαb : ∀ t ω, |α t ω| ≤ K)
  (hνb : ∀ t ω, |ν t ω| ≤ K)

include hA hN hAA hAN hAm hNm hJm hκm hαm hAb hNb hαb in
theorem integral_mul_xi (hc : 0 < c) {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ}
    (hY : Measurable[𝓖 s] Y) {C : ℝ} (hb : ∀ ω, |Y ω| ≤ C) :
    Integrable (fun ω => Y ω * xi A N J κ α c s t ω) P ∧
      ∫ ω, Y ω * xi A N J κ α c s t ω ∂P = 0 := by
  have ω₀ : Ω := Classical.choice P.nonempty_of_neZero
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb ω₀)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hAb 0 ω₀)
  have m1 := integral_mul_incr hAN hst hY hb
  have m2 := integral_mul_incr hN hst (Y := fun ω => Y ω * A s ω) (hY.mul (hAm s))
    (C := C * K) (fun ω => by rw [abs_mul]; exact mul_le_mul (hb ω) (hAb s ω) (abs_nonneg _) hC)
  have m3 := integral_mul_incr hA hst (Y := fun ω => Y ω * N s ω) (hY.mul (hNm s))
    (C := C * K) (fun ω => by rw [abs_mul]; exact mul_le_mul (hb ω) (hNb s ω) (abs_nonneg _) hC)
  have m4 := integral_mul_incr hAA hst (Y := fun ω => Y ω * α s ω) (hY.mul (hαm s))
    (C := C * K) (fun ω => by rw [abs_mul]; exact mul_le_mul (hb ω) (hαb s ω) (abs_nonneg _) hC)
  have m5 := integral_mul_incr hA hst (Y := fun ω => Y ω * α s ω * A s ω)
    ((hY.mul (hαm s)).mul (hAm s)) (C := C * K * K) (fun ω => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hb ω) (hαb s ω) (abs_nonneg _) hC) (hAb s ω) (abs_nonneg _)
        (by positivity))
  have hYm : Measurable Y := hY.mono (𝓖.le s) le_rfl
  have L : ∀ {X : ℝ≥0 → Ω → ℝ}, (∀ t, Measurable[𝓖 t] (X t)) → ∀ u, Measurable (X u) :=
    fun h u => (h u).mono (𝓖.le u) le_rfl
  have hAM := L hAm; have hNM := L hNm; have hJM := L hJm; have hκM := L hκm; have hαM := L hαm
  have iA : Integrable (fun ω => A t ω - A s ω) P := (hA.integrable t).sub (hA.integrable s)
  have iN : Integrable (fun ω => N t ω - N s ω) P := (hN.integrable t).sub (hN.integrable s)
  have iAA := (hAA.integrable t).sub (hAA.integrable s)
  have iAN := (hAN.integrable t).sub (hAN.integrable s)
  have bd : ∀ {f g : Ω → ℝ} {D : ℝ}, Integrable f P → Measurable g → (∀ ω, |g ω| ≤ D) →
      Integrable (fun ω => g ω * f ω) P := fun hf hg hD =>
    hf.bdd_mul hg.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hD ω)
  have i1 := bd iAN hYm hb
  have i2 := bd iN (hYm.mul (hAM s)) (D := C * K) (fun ω => by
    rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hb ω) (hAb s ω) (abs_nonneg _) hC)
  have i3 := bd iA (hYm.mul (hNM s)) (D := C * K) (fun ω => by
    rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hb ω) (hNb s ω) (abs_nonneg _) hC)
  have i4 := bd iAA (hYm.mul (hαM s)) (D := C * K) (fun ω => by
    rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hb ω) (hαb s ω) (abs_nonneg _) hC)
  have i5 := bd iA ((hYm.mul (hαM s)).mul (hAM s)) (D := C * K * K) (fun ω => by
    rw [Pi.mul_apply, Pi.mul_apply, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hb ω) (hαb s ω) (abs_nonneg _) hC) (hAb s ω) (abs_nonneg _)
      (by positivity))
  simp only [Pi.mul_apply, Pi.sub_apply] at i1 i2 i3 i4 i5
  have hsplit : (fun ω => Y ω * xi A N J κ α c s t ω) = fun ω =>
      (Y ω * ((c * (A t ω * N t ω) - J t ω) - (c * (A s ω * N s ω) - J s ω)) -
        c * (Y ω * A s ω * (N t ω - N s ω)) - c * (Y ω * N s ω * (A t ω - A s ω))) -
      (c⁻¹ * (Y ω * α s ω * ((c ^ 2 * A t ω ^ 2 - κ t ω) - (c ^ 2 * A s ω ^ 2 - κ s ω))) -
        2 * c * (Y ω * α s ω * A s ω * (A t ω - A s ω))) := by
    funext ω; unfold xi; field_simp; ring
  rw [hsplit]
  have j1 : Integrable (fun ω => Y ω * ((c * (A t ω * N t ω) - J t ω) - (c * (A s ω * N s ω) -
      J s ω)) - c * (Y ω * A s ω * (N t ω - N s ω))) P := i1.sub (i2.const_mul c)
  have j2 : Integrable (fun ω => Y ω * ((c * (A t ω * N t ω) - J t ω) - (c * (A s ω * N s ω) -
      J s ω)) - c * (Y ω * A s ω * (N t ω - N s ω)) - c * (Y ω * N s ω * (A t ω - A s ω))) P :=
    j1.sub (i3.const_mul c)
  have j3 : Integrable (fun ω => c⁻¹ * (Y ω * α s ω * ((c ^ 2 * A t ω ^ 2 - κ t ω) -
      (c ^ 2 * A s ω ^ 2 - κ s ω))) - 2 * c * (Y ω * α s ω * A s ω * (A t ω - A s ω))) P :=
    (i4.const_mul _).sub (i5.const_mul _)
  refine ⟨j2.sub j3, ?_⟩
  rw [integral_sub j2 j3, integral_sub j1 (i3.const_mul c), integral_sub i1 (i2.const_mul c),
    integral_sub (i4.const_mul _) (i5.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, m1, m2, m3, m4, m5]
  simp

include hA hN hAA hAN hAm hNm hJm hIm hκm hαm hAb hNb hJb hIb hκb hαb hνb in
/-- **The bracket identifies the drift.** -/
theorem ident (hc : 0 < c) (hAc : ∀ ω, Continuous (A · ω)) (hJc : ∀ ω, Continuous (J · ω))
    (hIc : ∀ ω, Continuous (I · ω)) (hαc : ∀ ω, Continuous (α · ω)) (hκ : ∀ ω, Monotone (κ · ω))
    (hν : ∀ ω, Monotone (ν · ω))
    (hJν : ∀ ω s t, s ≤ t → |J t ω - J s ω| ≤ K * (ν t ω - ν s ω))
    (hI : ∀ ω s t, s ≤ t → ∃ r ∈ Icc s t, I t ω - I s ω = c⁻¹ * (α r ω * (κ t ω - κ s ω)))
    (hinc : ∀ ω s t, s ≤ t → |(N t ω - N s ω) - α s ω * (A t ω - A s ω)| ≤
      K * ((A t ω - A s ω) ^ 2 + (ν t ω - ν s ω))) :
    ∀ᵐ ω ∂P, ∀ t, J t ω - J 0 ω = I t ω - I 0 ω := by
  have ω₀ : Ω := Classical.choice P.nonempty_of_neZero
  have hK : 0 ≤ K := (abs_nonneg _).trans (hAb 0 ω₀)
  have L : ∀ {X : ℝ≥0 → Ω → ℝ}, (∀ t, Measurable[𝓖 t] (X t)) → ∀ u, Measurable (X u) :=
    fun h u => (h u).mono (𝓖.le u) le_rfl
  have hAM := L hAm; have hNM := L hNm; have hJM := L hJm; have hκM := L hκm; have hαM := L hαm
  have hIM := L hIm
  set Z : ℝ≥0 → Ω → ℝ := fun t ω => J t ω - I t ω with hZ
  have hZm : ∀ t, Measurable[𝓖 t] (Z t) := fun t => (hJm t).sub (hIm t)
  have hZM : ∀ t, Measurable (Z t) := fun t => (hJM t).sub (hIM t)
  have hZb : ∀ t ω, |Z t ω| ≤ 2 * K := fun t ω =>
    (abs_sub _ _).trans (by linarith [hJb t ω, hIb t ω])
  have hZc : ∀ ω, Continuous (Z · ω) := fun ω => (hJc ω).sub (hIc ω)
  have hZs : ∀ s t ω, |Z t ω - Z s ω| ≤ 4 * K := fun s t ω =>
    (abs_sub _ _).trans (by linarith [hZb t ω, hZb s ω])
  have key : ∀ T : ℝ≥0, ∫ ω, (Z T ω - Z 0 ω) ^ 2 ∂P = 0 := by
    intro T
    -- the error along the `n`-th partition
    set X : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (2 ^ n),
      (8 * K * |rem A N J I κ α c (pt 0 T n i) (pt 0 T n (i + 1)) ω| +
        (Z (pt 0 T n (i + 1)) ω - Z (pt 0 T n i) ω) ^ 2) with hX
    have hrm : ∀ s t, Measurable (rem A N J I κ α c s t) := fun s t => by
      unfold rem
      exact ((((hAM t).sub (hAM s)).mul (((hNM t).sub (hNM s)).sub ((hαM s).mul
        ((hAM t).sub (hAM s))))).const_mul c).sub (((hIM t).sub (hIM s)).sub
        (((hαM s).mul ((hκM t).sub (hκM s))).const_mul _))
    have hXm : ∀ n, Measurable (X n) := fun n =>
      Finset.measurable_sum _ fun i _ => ((continuous_abs.measurable.comp (hrm _ _)).const_mul _).add
        (((hZM _).sub (hZM _)).pow_const 2)
    have hX0 : ∀ n ω, 0 ≤ X n ω := fun n ω => Finset.sum_nonneg fun i _ => by positivity
    have hle : ∀ n, ∫ ω, (Z T ω - Z 0 ω) ^ 2 ∂P ≤ ∫ ω, X n ω ∂P := by
      intro n
      set p := pt 0 T n
      have hp : Monotone p := pt_mono 0 T n
      have htel : ∀ ω, (Z T ω - Z 0 ω) ^ 2 = ∑ i ∈ Finset.range (2 ^ n),
          ((2 * ((Z (p i) ω - Z 0 ω) * rem A N J I κ α c (p i) (p (i + 1)) ω) +
            (Z (p (i + 1)) ω - Z (p i) ω) ^ 2) -
            2 * ((Z (p i) ω - Z 0 ω) * xi A N J κ α c (p i) (p (i + 1)) ω)) := fun ω => by
        have h := Finset.sum_range_sub (fun i => (Z (p i) ω - Z 0 ω) ^ 2) (2 ^ n)
        simp only [p, pt_top (zero_le (a := T)), pt_zero, sub_self] at h
        rw [show (Z T ω - Z 0 ω) ^ 2 = (Z T ω - Z 0 ω) ^ 2 - 0 ^ 2 by ring, ← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : Z (p (i + 1)) ω - Z (p i) ω = _ := split_incr (A := A) (N := N) (κ := κ) (α := α)
          hc.ne' (p i) (p (i + 1)) ω
        have e' : Z (p (i + 1)) ω - Z 0 ω = (Z (p i) ω - Z 0 ω) + (Z (p (i + 1)) ω - Z (p i) ω) := by
          ring
        show (Z (p (i + 1)) ω - Z 0 ω) ^ 2 - (Z (p i) ω - Z 0 ω) ^ 2 = _
        rw [e']
        linear_combination (2 * (Z (p i) ω - Z 0 ω)) * e
      have hYm : ∀ i, Measurable[𝓖 (p i)] fun ω => Z (p i) ω - Z 0 ω := fun i =>
        (hZm _).sub ((hZm 0).mono (𝓖.mono zero_le) le_rfl)
      have hYb : ∀ i ω, |Z (p i) ω - Z 0 ω| ≤ 4 * K := fun i ω => hZs _ _ ω
      have hxi := fun i => integral_mul_xi hA hN hAA hAN hAm hNm hJm hκm hαm hAb hNb hαb hc
        (hp (Nat.le_succ i)) (hYm i) (hYb i)
      have hrb : ∀ s t ω, |rem A N J I κ α c s t ω| ≤
          c * (2 * K * (2 * K + K * (2 * K))) + (2 * K + c⁻¹ * (K * (2 * K))) := fun s t ω => by
        have two : ∀ {F : ℝ≥0 → Ω → ℝ}, (∀ t ω, |F t ω| ≤ K) → |F t ω - F s ω| ≤ 2 * K :=
          fun hF => (abs_sub _ _).trans (by linarith [hF t ω, hF s ω])
        unfold rem
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hc, abs_mul]
          refine mul_le_mul_of_nonneg_left (mul_le_mul (two hAb) ((abs_sub _ _).trans
            (add_le_add (two hNb) ?_)) (abs_nonneg _) (by positivity)) hc.le
          rw [abs_mul]
          exact mul_le_mul (hαb s ω) (two hAb) (abs_nonneg _) hK
        · refine (abs_sub _ _).trans (add_le_add (two hIb) ?_)
          rw [abs_mul, abs_of_pos (inv_pos.2 hc), abs_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hαb s ω) (two hκb) (abs_nonneg _) hK)
            (inv_pos.2 hc).le
      have hir : ∀ i, Integrable (rem A N J I κ α c (p i) (p (i + 1))) P := fun i =>
        bint (hrm _ _) (hrb _ _)
      have hiz : ∀ i, Integrable (fun ω => (Z (p (i + 1)) ω - Z (p i) ω) ^ 2) P := fun i =>
        bint (((hZM _).sub (hZM _)).pow_const 2) (C := (4 * K) ^ 2) fun ω => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hZs _ _ ω) 2
      have hiyr : ∀ i, Integrable (fun ω => (Z (p i) ω - Z 0 ω) *
          rem A N J I κ α c (p i) (p (i + 1)) ω) P := fun i =>
        (hir i).bdd_mul ((hZM _).sub (hZM _)).aestronglyMeasurable (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]; exact hYb i ω)
      have hi1 : ∀ i, Integrable (fun ω => 2 * ((Z (p i) ω - Z 0 ω) *
          rem A N J I κ α c (p i) (p (i + 1)) ω) + (Z (p (i + 1)) ω - Z (p i) ω) ^ 2) P := fun i =>
        ((hiyr i).const_mul 2).add (hiz i)
      have hi2 : ∀ i, Integrable (fun ω => 8 * K * |rem A N J I κ α c (p i) (p (i + 1)) ω| +
          (Z (p (i + 1)) ω - Z (p i) ω) ^ 2) P := fun i =>
        ((hir i).abs.const_mul _).add (hiz i)
      simp only [htel]
      have hi3 : ∀ i, Integrable (fun ω => 2 * ((Z (p i) ω - Z 0 ω) *
          rem A N J I κ α c (p i) (p (i + 1)) ω) + (Z (p (i + 1)) ω - Z (p i) ω) ^ 2 -
          2 * ((Z (p i) ω - Z 0 ω) * xi A N J κ α c (p i) (p (i + 1)) ω)) P := fun i =>
        (hi1 i).sub ((hxi i).1.const_mul 2)
      rw [integral_finsetSum _ fun i _ => hi3 i,
        integral_finsetSum _ fun i _ => hi2 i]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_sub (hi1 i) ((hxi i).1.const_mul 2), integral_const_mul, (hxi i).2, mul_zero,
        sub_zero]
      refine integral_mono (hi1 i) (hi2 i) fun ω => ?_
      have h1 : (Z (p i) ω - Z 0 ω) * rem A N J I κ α c (p i) (p (i + 1)) ω ≤
          4 * K * |rem A N J I κ α c (p i) (p (i + 1)) ω| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hYb i ω) (abs_nonneg _)
      show 2 * _ + _ ≤ 8 * K * _ + _
      linarith
    -- pathwise control
    have hrem : ∀ (ω : Ω) (s t : ℝ≥0) (ε : ℝ), s ≤ t → 0 ≤ ε → |A t ω - A s ω| ≤ ε →
        (∀ r ∈ Icc s t, |α r ω - α s ω| ≤ ε) → |Z t ω - Z s ω| ≤ ε →
        8 * K * |rem A N J I κ α c s t ω| + (Z t ω - Z s ω) ^ 2 ≤
          ε * ((8 * K * (c * K)) * ((A t ω - A s ω) ^ 2 + (ν t ω - ν s ω)) +
            (8 * K * c⁻¹ + c⁻¹ * K) * (κ t ω - κ s ω) + K * (ν t ω - ν s ω)) := by
      intro ω s t ε hst hε h1 h2 h3
      have hκ' : 0 ≤ κ t ω - κ s ω := sub_nonneg.2 (hκ ω hst)
      have hν' : 0 ≤ ν t ω - ν s ω := sub_nonneg.2 (hν ω hst)
      obtain ⟨r, hr, hIr⟩ := hI ω s t hst
      have hr1 : |rem A N J I κ α c s t ω| ≤
          ε * (c * K * ((A t ω - A s ω) ^ 2 + (ν t ω - ν s ω)) + c⁻¹ * (κ t ω - κ s ω)) := by
        unfold rem
        refine (abs_sub _ _).trans ?_
        rw [mul_add]
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_pos hc, abs_mul]
          calc c * (|A t ω - A s ω| * |N t ω - N s ω - α s ω * (A t ω - A s ω)|)
              ≤ c * (ε * (K * ((A t ω - A s ω) ^ 2 + (ν t ω - ν s ω)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul h1 (hinc ω s t hst) (abs_nonneg _) hε) hc.le
            _ = _ := by ring
        · rw [hIr, show c⁻¹ * (α r ω * (κ t ω - κ s ω)) - c⁻¹ * (α s ω * (κ t ω - κ s ω)) =
            c⁻¹ * ((α r ω - α s ω) * (κ t ω - κ s ω)) by ring, abs_mul,
            abs_of_pos (inv_pos.2 hc), abs_mul, abs_of_nonneg hκ']
          calc c⁻¹ * (|α r ω - α s ω| * (κ t ω - κ s ω)) ≤ c⁻¹ * (ε * (κ t ω - κ s ω)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h2 r hr) hκ')
                  (inv_pos.2 hc).le
            _ = _ := by ring
      have hz1 : |Z t ω - Z s ω| ≤ K * (ν t ω - ν s ω) + c⁻¹ * K * (κ t ω - κ s ω) := by
        have : Z t ω - Z s ω = (J t ω - J s ω) - (I t ω - I s ω) := by simp only [hZ]; ring
        rw [this]
        refine (abs_sub _ _).trans (add_le_add (hJν ω s t hst) ?_)
        rw [hIr, abs_mul, abs_of_pos (inv_pos.2 hc), abs_mul, abs_of_nonneg hκ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hαb r ω) hκ') (inv_pos.2 hc).le
      have hz2 : (Z t ω - Z s ω) ^ 2 ≤ ε * (K * (ν t ω - ν s ω) + c⁻¹ * K * (κ t ω - κ s ω)) := by
        rw [← sq_abs, sq]
        exact mul_le_mul h3 hz1 (abs_nonneg _) hε
      have h8 := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 8 * K by positivity)
      calc _ ≤ _ := add_le_add h8 hz2
        _ = _ := by ring
    set C₁ : ℝ := (8 * K * (c * K)) * (1 + 2 * K) + (8 * K * c⁻¹ + c⁻¹ * K) * (2 * K) +
      K * (2 * K) with hC₁
    have hC₁0 : 0 ≤ C₁ := by positivity
    have hsum : ∀ (ω : Ω) (n : ℕ) (ε : ℝ), 0 ≤ ε →
        (∀ i < 2 ^ n, |A (pt 0 T n (i + 1)) ω - A (pt 0 T n i) ω| ≤ ε) →
        (∀ i < 2 ^ n, ∀ r ∈ Icc (pt 0 T n i) (pt 0 T n (i + 1)),
          |α r ω - α (pt 0 T n i) ω| ≤ ε) →
        (∀ i < 2 ^ n, |Z (pt 0 T n (i + 1)) ω - Z (pt 0 T n i) ω| ≤ ε) →
        X n ω ≤ ε * C₁ * (sqs A (pt 0 T n) (2 ^ n) ω + 1) := by
      intro ω n ε hε h1 h2 h3
      have hmono : ∀ i, pt 0 T n i ≤ pt 0 T n (i + 1) := fun i => pt_mono 0 T n (Nat.le_succ i)
      refine (Finset.sum_le_sum fun i hi => hrem ω _ _ ε (hmono i) hε
        (h1 i (Finset.mem_range.1 hi)) (h2 i (Finset.mem_range.1 hi))
        (h3 i (Finset.mem_range.1 hi))).trans ?_
      rw [← Finset.mul_sum, mul_assoc ε]
      refine mul_le_mul_of_nonneg_left ?_ hε
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      have tν : ∑ i ∈ Finset.range (2 ^ n), (ν (pt 0 T n (i + 1)) ω - ν (pt 0 T n i) ω) ≤ 2 * K := by
        rw [Finset.sum_range_sub (fun i => ν (pt 0 T n i) ω)]
        linarith [(abs_le.1 (hνb (pt 0 T n (2 ^ n)) ω)).2, (abs_le.1 (hνb (pt 0 T n 0) ω)).1]
      have tκ : ∑ i ∈ Finset.range (2 ^ n), (κ (pt 0 T n (i + 1)) ω - κ (pt 0 T n i) ω) ≤ 2 * K := by
        rw [Finset.sum_range_sub (fun i => κ (pt 0 T n i) ω)]
        linarith [(abs_le.1 (hκb (pt 0 T n (2 ^ n)) ω)).2, (abs_le.1 (hκb (pt 0 T n 0) ω)).1]
      have hS0 := sq_nonneg' A (pt 0 T n) (2 ^ n) ω
      have hSe : ∑ i ∈ Finset.range (2 ^ n), (A (pt 0 T n (i + 1)) ω - A (pt 0 T n i) ω) ^ 2 =
        sqs A (pt 0 T n) (2 ^ n) ω := rfl
      rw [hSe]
      set S := sqs A (pt 0 T n) (2 ^ n) ω
      calc _ ≤ (8 * K * (c * K)) * (S + 2 * K) + (8 * K * c⁻¹ + c⁻¹ * K) * (2 * K) +
            K * (2 * K) := by gcongr
        _ ≤ C₁ * (S + 1) := by
          have e : C₁ * (S + 1) - ((8 * K * (c * K)) * (S + 2 * K) +
              (8 * K * c⁻¹ + c⁻¹ * K) * (2 * K) + K * (2 * K)) =
              (8 * K * (c * K)) * (1 + 2 * K * S) + ((8 * K * c⁻¹ + c⁻¹ * K) * (2 * K) +
                K * (2 * K)) * S := by rw [hC₁]; ring
          have : 0 ≤ (8 * K * (c * K)) * (1 + 2 * K * S) + ((8 * K * c⁻¹ + c⁻¹ * K) * (2 * K) +
                K * (2 * K)) * S := by positivity
          linarith
    have hlim : Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 0) := by
      refine tendsto_zero_of_good (S := fun n => sqs A (pt 0 T n) (2 ^ n)) (C := 4 * K * C₁)
        (D := (c ^ 2)⁻¹ * (4 * K) * ((c ^ 2)⁻¹ * (2 * K)) + 4 * K ^ 2 * ((c ^ 2)⁻¹ * (2 * K)))
        hXm (fun n => (measurable_sq hAm (pt_mono 0 T n) _).mono (𝓖.le _) le_rfl) hX0
        (fun n ω => sq_nonneg' _ _ _ _) (fun n ω => ?_) (fun n => ?_)
        (fun n => integral_sq_sq_le hA hAA hAm hκm hAb hκb hκ (pt_mono 0 T n) hc _)
        (fun ω ε hε => ?_)
      · refine hsum ω n (4 * K) (by positivity) (fun i _ => ?_) (fun i _ r _ => ?_)
          (fun i _ => hZs _ _ ω)
        · exact (abs_sub _ _).trans (by linarith [hAb (pt 0 T n (i + 1)) ω, hAb (pt 0 T n i) ω])
        · exact (abs_sub _ _).trans (by linarith [hαb r ω, hαb (pt 0 T n i) ω])
      · have hm := (measurable_sq hAm (pt_mono 0 T n) (2 ^ n)).mono (𝓖.le _) le_rfl
        refine bint (hm.pow_const 2) (C := ((2 ^ n : ℕ) * (4 * K ^ 2)) ^ 2) fun ω => ?_
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (sq_nonneg' _ _ _ _) (sq_le hAb _ _) 2
      · set δ := ε / (C₁ + 1) with hδ
        have hδ0 : 0 < δ := by positivity
        filter_upwards [osc_step (hAc ω) 0 T zero_le hδ0, osc_small (hαc ω) 0 T zero_le hδ0,
          osc_step (hZc ω) 0 T zero_le hδ0] with n a1 a2 a3
        refine (hsum ω n δ hδ0.le a1 (fun i hi r hr => a2 i hi _
          (left_mem_Icc.2 (pt_mono 0 T n (Nat.le_succ i))) r hr) a3).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by linarith [sq_nonneg' A (pt 0 T n) (2 ^ n) ω])
        rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
    refine le_antisymm (ge_of_tendsto' hlim hle) (integral_nonneg fun ω => sq_nonneg _)
  have hq : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, Z T ω = Z 0 ω := fun T => by
    have h := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Z T ω - Z 0 ω))
      (bint (((hZM T).sub (hZM 0)).pow_const 2) (C := (4 * K) ^ 2) fun ω => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZs _ _ ω) 2)).1 (key T)
    filter_upwards [h] with ω hω
    have : (Z T ω - Z 0 ω) ^ 2 = 0 := hω
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hall : ∀ᵐ ω ∂P, ∀ T ∈ D, Z T ω = Z 0 ω := (ae_ball_iff hDc).2 fun T _ => hq T
  filter_upwards [hall] with ω hω t
  have h1 : EqOn (Z · ω) (fun _ => Z 0 ω) D := fun T hT => hω T hT
  have h2 := h1.closure (hZc ω) continuous_const
  have h3 : Z t ω = Z 0 ω := h2 (hDd t)
  simp only [hZ] at h3
  linarith

end

end IGBlueprint.Lib.N29_4Fin
