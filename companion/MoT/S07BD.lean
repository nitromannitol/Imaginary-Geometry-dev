import MoT.S07BC
import MoT.S07BB

/-!
# The criterion for a bounded martingale with a Lipschitz bracket: the limit
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open MathFin MathFin.LevyQuadraticSums
open scoped NNReal ENNReal

namespace MoT.S07B

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}

/-- A bounded adapted complex process whose integrals over the events of `𝓕_s` do not depend on the time `t ≥ s` is a martingale. -/
theorem martingale_of_setIntegral {g : ℝ≥0 → Ω → ℂ} (hg : ∀ t, StronglyMeasurable[𝓕 t] (g t)) (hint : ∀ t, Integrable (g t) P)
    (h : ∀ s t, s ≤ t → ∀ A, MeasurableSet[𝓕 s] A → ∫ ω in A, g t ω ∂P = ∫ ω in A, g s ω ∂P) : Martingale g 𝓕 P :=
  ⟨hg, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) (fun A hA _ => (h s t hst A hA).symm) (hg s).aestronglyMeasurable).symm⟩

theorem expProc_step (m c : ℝ≥0 → Ω → ℝ) (p q : ℝ≥0) (ω : Ω) :
    expProc m c q ω = expProc m c p ω * Complex.exp (Complex.I * ((m q ω - m p ω : ℝ) : ℂ) - ((c q ω - c p ω : ℝ) : ℂ) / 2) := by
  unfold expProc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

section Core

variable {m c : ℝ≥0 → Ω → ℝ} {K L : ℝ} (hM : Martingale m 𝓕 P) (hM2 : Martingale (fun t ω => m t ω ^ 2 + c t ω) 𝓕 P)
  (hc0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ c t ω)
  (hK : ∀ᵐ ω ∂P, ∀ t, |m t ω| ≤ K) (hL : ∀ᵐ ω ∂P, ∀ p q : ℝ≥0, p ≤ q → |c q ω - c p ω| ≤ L * ((q : ℝ) - p))

include hM hM2 in
omit [IsProbabilityMeasure P] in
theorem measurable_expProc (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (expProc m c t) := by
  have h1 := (hM.stronglyAdapted t).measurable
  have h2 := (measurable_c hM hM2 t).measurable
  refine Measurable.stronglyMeasurable ?_
  exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp h1).const_mul _).sub ((Complex.measurable_ofReal.comp h2).div_const _))

include hc0 in
omit [IsProbabilityMeasure P] in
theorem norm_expProc_le : ∀ᵐ ω ∂P, ∀ t, ‖expProc m c t ω‖ ≤ 1 :=
  hc0.mono fun _ h t => norm_cexp_mean_var_le _ (h t)

include hM hM2 hc0 in
theorem integrable_expProc (t : ℝ≥0) : Integrable (expProc m c t) P :=
  Integrable.of_bound ((measurable_expProc hM hM2 t).mono (𝓕.le t)).aestronglyMeasurable 1 ((norm_expProc_le hc0).mono fun _ h => h t)

omit [IsProbabilityMeasure P] in
theorem maxIncr_facts (hK : ∀ᵐ ω ∂P, ∀ t, |m t ω| ≤ K) (s t : ℝ≥0) : ∀ᵐ ω ∂P, ∀ n, maxIncr m s t n ω ≤ 2 * K :=
  hK.mono fun ω h n => maxIncr_le (M := fun r (_ : Unit) => m r ω) (fun r _ => h r) s t n ()

include hM hK in
theorem tendsto_maxIncr_sq (hmc : ∀ᵐ ω ∂P, Continuous fun t => m t ω) (s t : ℝ≥0) (a : ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, (maxIncr m s t n ω + a / n) ^ 2 ∂P) atTop (𝓝 0) := by
  have hmeas : ∀ n, Measurable (maxIncr m s t n) := measurable_maxIncr (fun t => ((hM.stronglyAdapted t).mono (𝓕.le t)).measurable) s t
  have h := tendsto_integral_of_dominated_convergence (μ := P) (F := fun (n : ℕ) ω => (maxIncr m s t n ω + a / n) ^ 2) (f := fun _ => 0)
    (fun _ => (2 * |K| + |a|) ^ 2) (fun n => (((hmeas n).add_const _).pow_const 2).aestronglyMeasurable) (integrable_const _)
    (fun n => ?_) ?_
  · simpa using h
  · filter_upwards [maxIncr_facts hK s t] with ω h1
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add ?_ ?_)) 2
    · rw [abs_of_nonneg (maxIncr_nonneg s t n ω)]
      exact (h1 n).trans (by linarith [le_abs_self K])
    · rw [abs_div, Nat.abs_cast]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact div_le_self (abs_nonneg _) (by exact_mod_cast hn)
  · filter_upwards [hmc] with ω h1
    have h2 : Tendsto (fun n => maxIncr m s t n ω) atTop (𝓝 0) :=
      tendsto_maxIncr (M := fun r (_ : Unit) => m r ω) (fun _ => h1) s t ()
    simpa using (h2.add (tendsto_const_div_atTop_nhds_zero_nat a)).pow 2

include hM hM2 hc0 hK hL in
/-- The estimate along the uniform partition into `n` cells. -/
theorem partition_bound (hL0 : 0 ≤ L) {s t : ℝ≥0} (hst : s ≤ t) {S : Set Ω} (hS : MeasurableSet[𝓕 s] S)
    {n : ℕ} (hn : n ≠ 0) {B : ℝ} (hB1 : 2 * K ≤ B) (hB2 : L * ((t : ℝ) - s) ≤ B) {η : ℝ} (hη : 0 < η) :
    ‖∫ ω in S, expProc m c t ω ∂P - ∫ ω in S, expProc m c s ω ∂P‖ ≤
      (Real.exp (2 * B) * (2 + 2 * B) + 1) * ((2 * η)⁻¹ * ∫ ω, (maxIncr m s t n ω + (L * ((t : ℝ) - s)) / n) ^ 2 ∂P +
        η * (2 * (4 * K ^ 2 + L * ((t : ℝ) - s)) * (L * ((t : ℝ) - s)) + 4 * (L * ((t : ℝ) - s)) ^ 2)) := by
  set Λ : ℝ := L * ((t : ℝ) - s) with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg hL0 (sub_nonneg.2 (by exact_mod_cast hst))
  have hB0 : 0 ≤ B := hΛ0.trans hB2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set g : ℝ := Λ / n with hg
  have hg0 : 0 ≤ g := by positivity
  have hng : n * g = Λ := by rw [hg]; field_simp
  have hgΛ : g ≤ Λ := div_le_self hΛ0 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
  set κ : ℝ := Real.exp (2 * B) * (2 + 2 * B) + 1 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set π : ℕ → ℝ≥0 := unifPartIcc s t n with hπ
  have hπm : Monotone π := unifPartIcc_mono s t n
  have hπ0 : π 0 = s := unifPartIcc_zero s t n
  have hπn : π n = t := unifPartIcc_self hst hn
  have hcell : ∀ k, L * ((π (k + 1) : ℝ) - π k) ≤ g := fun k => by
    have : (π (k + 1) : ℝ) - π k = ((t : ℝ) - s) / n := by
      simp only [hπ, unifPartIcc, unifPart, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sub hst]
      push_cast
      ring
    rw [this, hg, hΛ, mul_div_assoc]
  have hSm : MeasurableSet S := 𝓕.le s _ hS
  let V : ℕ → Ω → ℂ := fun k => S.indicator (expProc m c (π k))
  have hVm : ∀ k, StronglyMeasurable[𝓕 (π k)] (V k) := fun k =>
    (measurable_expProc hM hM2 (π k)).indicator (𝓕.mono (hπ0 ▸ hπm (Nat.zero_le k)) _ hS)
  have hV1 : ∀ᵐ ω ∂P, ∀ k, ‖V k ω‖ ≤ 1 := (norm_expProc_le hc0).mono fun ω h k => (norm_indicator_le_norm_self _ _).trans (h _)
  let F : ℕ → Ω → ℂ := fun k ω => V k ω * (Complex.I * ((m (π (k + 1)) ω - m (π k) ω : ℝ) : ℂ) - ((xi m c (π k) (π (k + 1)) ω : ℝ) : ℂ) / 2)
  have hF : ∀ k, Integrable (F k) P ∧ ∫ ω, F k ω ∂P = 0 := fun k => by
    have hs := hπm (Nat.le_succ k)
    have hVk := ((hVm k).mono (𝓕.le _)).aestronglyMeasurable (μ := P)
    have hVb : ∀ᵐ ω ∂P, ‖V k ω‖ ≤ 1 := hV1.mono fun _ h => h k
    have hre : StronglyMeasurable[𝓕 (π k)] fun ω => (V k ω).re := Complex.continuous_re.comp_stronglyMeasurable (hVm k)
    have him : StronglyMeasurable[𝓕 (π k)] fun ω => (V k ω).im := Complex.continuous_im.comp_stronglyMeasurable (hVm k)
    have hreb : ∀ᵐ ω ∂P, |(V k ω).re| ≤ 1 := hVb.mono fun _ h => (Complex.abs_re_le_norm _).trans h
    have himb : ∀ᵐ ω ∂P, |(V k ω).im| ≤ 1 := hVb.mono fun _ h => (Complex.abs_im_le_norm _).trans h
    have hD : Integrable (fun ω => m (π (k + 1)) ω - m (π k) ω) P := (hM.integrable _).sub (hM.integrable _)
    have hX := integrable_xi hM hM2 hK hL hs
    have j1 : Integrable (fun ω => V k ω * ((m (π (k + 1)) ω - m (π k) ω : ℝ) : ℂ)) P := hD.ofReal.bdd_mul hVk hVb
    have j2 : Integrable (fun ω => V k ω * ((xi m c (π k) (π (k + 1)) ω : ℝ) : ℂ)) P := hX.ofReal.bdd_mul hVk hVb
    have e : F k = fun ω => Complex.I * (V k ω * ((m (π (k + 1)) ω - m (π k) ω : ℝ) : ℂ)) -
        (1 / 2) * (V k ω * ((xi m c (π k) (π (k + 1)) ω : ℝ) : ℂ)) := by
      funext ω; simp only [F]; ring
    rw [e]
    refine ⟨(j1.const_mul _).sub (j2.const_mul _), ?_⟩
    rw [integral_sub (j1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul,
      orth_complex hD hVk hVb (orth_real hM hs hre hreb) (orth_real hM hs him himb),
      orth_complex hX hVk hVb (orth_xi hM hM2 hK hs hre hreb) (orth_xi hM hM2 hK hs him himb)]
    simp
  let Z : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n, xi m c (π k) (π (k + 1)) ω
  obtain ⟨hZm, hZb, hZ2⟩ := integral_sum_xi_sq hM hM2 hK hL hπm hcell n
  have hZ2i : Integrable (fun ω => Z ω ^ 2) P := (MemLp.of_bound (p := 2) (hZm.mono (𝓕.le _)).aestronglyMeasurable _ hZb).integrable_sq
  have hδm : Measurable (maxIncr m s t n) := measurable_maxIncr (fun t => ((hM.stronglyAdapted t).mono (𝓕.le t)).measurable) s t n
  have hδi : Integrable (fun ω => (maxIncr m s t n ω + g) ^ 2) P := by
    refine (MemLp.of_bound (p := 2) (hδm.add_const g).aestronglyMeasurable (2 * K + g) ?_).integrable_sq
    filter_upwards [maxIncr_facts hK s t] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (maxIncr_nonneg s t n ω) hg0)]
    linarith [h n]
  have hYt := integrable_expProc hM hM2 hc0
  have hrep : ∫ ω in S, expProc m c t ω ∂P - ∫ ω in S, expProc m c s ω ∂P =
      ∫ ω, (S.indicator (fun ω => expProc m c t ω - expProc m c s ω) ω - ∑ k ∈ Finset.range n, F k ω) ∂P := by
    have i0 : Integrable (S.indicator fun ω => expProc m c t ω - expProc m c s ω) P := ((hYt t).sub (hYt s)).indicator hSm
    rw [integral_sub i0 (integrable_finsetSum _ fun k _ => (hF k).1),
      integral_finsetSum _ (fun k _ => (hF k).1), Finset.sum_eq_zero (fun k _ => (hF k).2), sub_zero, integral_indicator hSm,
      integral_sub (hYt t).integrableOn (hYt s).integrableOn]
  rw [hrep]
  have hdom : ∀ᵐ ω ∂P, ‖S.indicator (fun ω => expProc m c t ω - expProc m c s ω) ω - ∑ k ∈ Finset.range n, F k ω‖ ≤
      κ * ((2 * η)⁻¹ * (maxIncr m s t n ω + g) ^ 2 + η * (Z ω ^ 2 + 4 * Λ ^ 2)) := by
    filter_upwards [hV1, hL, maxIncr_facts hK s t] with ω h1 h2 h3
    set δ := maxIncr m s t n ω with hδ
    have hδ0 : 0 ≤ δ := maxIncr_nonneg s t n ω
    have hG : ∀ k, |c (π (k + 1)) ω - c (π k) ω| ≤ g := fun k => (h2 _ _ (hπm (Nat.le_succ k))).trans (hcell k)
    have htel : S.indicator (fun ω => expProc m c t ω - expProc m c s ω) ω = ∑ k ∈ Finset.range n, (V (k + 1) ω - V k ω) := by
      rw [Finset.sum_range_sub (fun k => V k ω)]
      simp only [V, hπ0, hπn]
      by_cases h : ω ∈ S <;> simp [h]
    have hterm : ∀ k ∈ Finset.range n, ‖V (k + 1) ω - V k ω - F k ω‖ ≤ κ * ((δ + g) * ((m (π (k + 1)) ω - m (π k) ω) ^ 2 + g)) := by
      intro k hk
      have e : V (k + 1) ω - V k ω - F k ω = V k ω *
          (Complex.exp (Complex.I * ((m (π (k + 1)) ω - m (π k) ω : ℝ) : ℂ) - ((c (π (k + 1)) ω - c (π k) ω : ℝ) : ℂ) / 2) - 1 -
            (Complex.I * ((m (π (k + 1)) ω - m (π k) ω : ℝ) : ℂ) -
              (((m (π (k + 1)) ω - m (π k) ω) ^ 2 + (c (π (k + 1)) ω - c (π k) ω) : ℝ) : ℂ) / 2)) := by
        have : V (k + 1) ω = V k ω *
            Complex.exp (Complex.I * ((m (π (k + 1)) ω - m (π k) ω : ℝ) : ℂ) - ((c (π (k + 1)) ω - c (π k) ω : ℝ) : ℂ) / 2) := by
          simp only [V]
          by_cases h : ω ∈ S
          · rw [indicator_of_mem h, indicator_of_mem h]; exact expProc_step m c _ _ ω
          · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
        rw [this]
        simp only [F, xi]
        ring
      rw [e, norm_mul]
      have hc := cell_bound (abs_le_maxIncr (M := m) s t hk ω) (hG k) ((h3 n).trans hB1) (hgΛ.trans hB2)
      calc _ ≤ 1 * _ := mul_le_mul (h1 k) hc (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hQ : ∑ k ∈ Finset.range n, ((m (π (k + 1)) ω - m (π k) ω) ^ 2 + g) ≤ |Z ω| + 2 * Λ := by
      have : ∑ k ∈ Finset.range n, ((m (π (k + 1)) ω - m (π k) ω) ^ 2 + g) ≤
          ∑ k ∈ Finset.range n, (xi m c (π k) (π (k + 1)) ω + 2 * g) :=
        Finset.sum_le_sum fun k _ => by simp only [xi]; linarith [(abs_le.1 (hG k)).1]
      refine this.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have := le_abs_self (Z ω)
      simp only [Z] at this ⊢
      nlinarith
    rw [htel, ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.range n, (V (k + 1) ω - V k ω - F k ω)‖
        ≤ ∑ k ∈ Finset.range n, κ * ((δ + g) * ((m (π (k + 1)) ω - m (π k) ω) ^ 2 + g)) := norm_sum_le_of_le _ hterm
      _ = κ * ((δ + g) * ∑ k ∈ Finset.range n, ((m (π (k + 1)) ω - m (π k) ω) ^ 2 + g)) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ κ * ((δ + g) * (|Z ω| + 2 * Λ)) := by gcongr
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hκ0
        have h4 : (δ + g) * (|Z ω| + 2 * Λ) ≤ (2 * η)⁻¹ * (δ + g) ^ 2 + η / 2 * (|Z ω| + 2 * Λ) ^ 2 := by
          have h5 : (2 * η)⁻¹ * (δ + g) ^ 2 + η / 2 * (|Z ω| + 2 * Λ) ^ 2 - (δ + g) * (|Z ω| + 2 * Λ) =
              (2 * η)⁻¹ * ((δ + g) - η * (|Z ω| + 2 * Λ)) ^ 2 := by field_simp; ring
          have h6 : 0 ≤ (2 * η)⁻¹ * ((δ + g) - η * (|Z ω| + 2 * Λ)) ^ 2 := by positivity
          linarith
        have h7 : (|Z ω| + 2 * Λ) ^ 2 ≤ 2 * (Z ω ^ 2 + 4 * Λ ^ 2) := by
          rw [← sq_abs (Z ω)]; nlinarith [sq_nonneg (|Z ω| - 2 * Λ)]
        have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ η / 2)
        linarith
  have i1 : Integrable (fun ω => η * (Z ω ^ 2 + 4 * Λ ^ 2)) P := (hZ2i.add (integrable_const _)).const_mul _
  have i2 : Integrable (fun ω => (2 * η)⁻¹ * (maxIncr m s t n ω + g) ^ 2) P := hδi.const_mul _
  refine (norm_integral_le_of_norm_le ((i2.add i1).const_mul κ) hdom).trans ?_
  have hZ3 : ∫ ω, Z ω ^ 2 ∂P ≤ 2 * (4 * K ^ 2 + Λ) * Λ := by
    refine hZ2.trans ?_
    calc (n : ℝ) * (2 * (4 * K ^ 2 + g) * g) = 2 * (4 * K ^ 2 + g) * (n * g) := by ring
      _ ≤ _ := by rw [hng]; gcongr
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i2 i1, integral_const_mul, integral_const_mul, integral_add hZ2i (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr

include hM hM2 hc0 hK hL in
/-- **The characteristic martingale of a bounded martingale with a Lipschitz bracket**, everything almost surely; `c` need not be monotone. -/
theorem martingale_expProc_bounded (hmc : ∀ᵐ ω ∂P, Continuous fun t => m t ω) : Martingale (expProc m c) 𝓕 P := by
  have hL' : ∀ᵐ ω ∂P, ∀ p q : ℝ≥0, p ≤ q → |c q ω - c p ω| ≤ |L| * ((q : ℝ) - p) := hL.mono fun ω h p q hpq =>
    (h p q hpq).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (sub_nonneg.2 (by exact_mod_cast hpq)))
  refine martingale_of_setIntegral (measurable_expProc hM hM2) (integrable_expProc hM hM2 hc0) fun s t hst S hS => ?_
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  set Λ : ℝ := |L| * ((t : ℝ) - s) with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg (abs_nonneg L) (sub_nonneg.2 (by exact_mod_cast hst))
  set B := max (2 * K) Λ
  set κ : ℝ := Real.exp (2 * B) * (2 + 2 * B) + 1
  set b : ℝ := 2 * (4 * K ^ 2 + Λ) * Λ + 4 * Λ ^ 2
  have h1 : ∀ η : ℝ, 0 < η → ‖∫ ω in S, expProc m c t ω ∂P - ∫ ω in S, expProc m c s ω ∂P‖ ≤ κ * (η * b) := by
    intro η hη
    have h2 : Tendsto (fun n : ℕ => κ * ((2 * η)⁻¹ * ∫ ω, (maxIncr m s t n ω + Λ / n) ^ 2 ∂P + η * b)) atTop
        (𝓝 (κ * ((2 * η)⁻¹ * 0 + η * b))) :=
      (((tendsto_maxIncr_sq hM hK hmc s t Λ).const_mul _).add_const _).const_mul _
    rw [mul_zero, zero_add] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact partition_bound hM hM2 hc0 hK hL' (abs_nonneg L) hst hS hn (le_max_left _ _) (le_max_right _ _) hη
  have h3 : Tendsto (fun η : ℝ => κ * (η * b)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => κ * (η * b)) (𝓝 0) (𝓝 (κ * (0 * b))) := (Continuous.tendsto (by fun_prop) 0)
    rw [zero_mul, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h3 (by filter_upwards [self_mem_nhdsWithin] with η hη using h1 η hη)

end Core

end MoT.S07B
