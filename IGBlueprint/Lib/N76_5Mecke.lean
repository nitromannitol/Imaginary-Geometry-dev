import Mathlib

/-! The one-set Mecke identity for a Poisson count, the first step towards the Mecke formula of the
bead process used in steps (5) and (6) of Lemma 76.5. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Nat

namespace IGBlueprint.N765

/-- `E[N g(N)] = r E[g(N+1)]` for a Poisson variable `N` of parameter `r`. -/
theorem poisson_stein (r : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    ∫⁻ n, n * g n ∂poissonMeasure r = r * ∫⁻ n, g (n+1) ∂poissonMeasure r := by
  rw [lintegral_countable', lintegral_countable', ← ENNReal.tsum_mul_left,
    tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  refine tsum_congr fun n => ?_
  have key : ((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure r {n+1} = r * poissonMeasure r {n} := by
    rw [poissonMeasure_singleton, poissonMeasure_singleton,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul r.coe_nonneg]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have h2 : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring
  rw [mul_right_comm, key, mul_assoc, mul_comm (poissonMeasure r {n})]

/-- The same beside an independent variable `y`. -/
theorem poisson_stein_prod {Y : Type*} [MeasurableSpace Y] (r : ℝ≥0) (ν : Measure Y) [SFinite ν]
    {g : ℕ × Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, p.1 * g p ∂(poissonMeasure r).prod ν =
      r * ∫⁻ p, g (p.1+1, p.2) ∂(poissonMeasure r).prod ν := by
  have h1 : Measurable fun p : ℕ × Y => (p.1 : ℝ≥0∞) * g p :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp measurable_fst).mul hg
  have h2 : Measurable fun p : ℕ × Y => g (p.1+1, p.2) :=
    hg.comp (((measurable_of_countable (fun n : ℕ => n+1)).comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_prod_symm _ h1.aemeasurable, lintegral_prod_symm _ h2.aemeasurable,
    ← lintegral_const_mul r h2.lintegral_prod_left']
  exact lintegral_congr fun y => poisson_stein r fun n => g (n, y)

/-- `E[N g(N,Y)] = r E[g(N+1,Y)]` for a Poisson `N` independent of `Y`. -/
theorem poisson_stein_indep {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ} {Z : Ω → Y} {r : ℝ≥0}
    (hN : AEMeasurable N P) (hZ : AEMeasurable Z P) (hlaw : P.map N = poissonMeasure r)
    (h : IndepFun N Z P) {g : ℕ × Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, N ω * g (N ω, Z ω) ∂P = r * ∫⁻ ω, g (N ω + 1, Z ω) ∂P := by
  have hm : P.map (fun ω => (N ω, Z ω)) = (poissonMeasure r).prod (P.map Z) := by
    rw [← hlaw]; exact (indepFun_iff_map_prod_eq_prod_map_map hN hZ).1 h
  have h1 : Measurable fun p : ℕ × Y => (p.1 : ℝ≥0∞) * g p :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp measurable_fst).mul hg
  have h2 : Measurable fun p : ℕ × Y => g (p.1+1, p.2) :=
    hg.comp (((measurable_of_countable (fun n : ℕ => n+1)).comp measurable_fst).prodMk measurable_snd)
  have key := poisson_stein_prod r (P.map Z) hg
  rw [← hm, lintegral_map' h1.aemeasurable (hN.prodMk hZ),
    lintegral_map' h2.aemeasurable (hN.prodMk hZ)] at key
  exact key

/-- The identity for one of finitely many independent Poisson counts. -/
theorem poisson_stein_family {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {C : ι → Ω → ℕ} {r : ι → ℝ≥0}
    (hC : ∀ i, AEMeasurable (C i) P) (hind : iIndepFun C P)
    (hlaw : ∀ i, P.map (C i) = poissonMeasure (r i)) (k : ι) (g : (ι → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, C k ω * g (fun i => C i ω) ∂P =
      r k * ∫⁻ ω, g (Function.update (fun i => C i ω) k (C k ω + 1)) ∂P := by
  let J : Finset ι := Finset.univ.erase k
  have h0 := hind.indepFun_finset₀ {k} J (by simp [J]) hC
  have hφ : Measurable fun v : ({k} : Finset ι) → ℕ => v ⟨k, Finset.mem_singleton_self k⟩ :=
    measurable_pi_apply _
  have h : IndepFun (C k) (fun ω (i : J) => C i ω) P := h0.comp hφ measurable_id
  have hZ : AEMeasurable (fun ω (i : J) => C i ω) P := aemeasurable_pi_lambda fun i : J => hC i
  let back : ℕ × (J → ℕ) → ι → ℕ := fun p i =>
    if hi : i = k then p.1 else p.2 ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩⟩
  have hback : ∀ ω, back (C k ω, fun i : J => C i ω) = fun i => C i ω := fun ω => by
    funext i
    by_cases hi : i = k
    · subst hi; simp [back]
    · simp [back, hi]
  have hup : ∀ ω, back (C k ω + 1, fun i : J => C i ω) =
      Function.update (fun i => C i ω) k (C k ω + 1) := fun ω => by
    funext i
    by_cases hi : i = k
    · subst hi; simp [back]
    · simp [back, hi]
  have key := poisson_stein_indep (P := P) (hC k) hZ (hlaw k) h
    (g := fun p => g (back p)) (measurable_of_countable _)
  simpa only [hback, hup] using key

end IGBlueprint.N765
