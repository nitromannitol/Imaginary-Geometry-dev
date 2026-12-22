import IGBlueprint.Lib.N8_2TV

/-!
# 8.2: finite iteration of total-variation step bounds (row 12, the generic part)

IG 8.2 compares the changed and the original upward passes step by step: "bounded Girsanov as in
shiftmarks, exhaustion and finite iteration". `tvLe_chain` is that finite iteration for the step
laws of two chains on a common state space. Its cost is the initial bound plus the sum of the
expected step costs along the compared chain. `tvLe_chain_bounded` bounds step costs supported on not-yet-stopped sets. Both are
purely measure-theoretic.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N8_2Iter
open IGBlueprint IGBlueprint.Lib N8_2TV

variable {S : Type} [MeasurableSpace S]

/-- The law after `n` steps with step kernels `κ 0, κ 1, …`. -/
def chainLaw (μ : Measure S) (κ : ℕ → S → Measure S) : ℕ → Measure S
  | 0 => μ
  | n + 1 => (chainLaw μ κ n).bind (κ n)

@[simp] theorem chainLaw_zero (μ : Measure S) (κ : ℕ → S → Measure S) : chainLaw μ κ 0 = μ := rfl

theorem chainLaw_succ (μ : Measure S) (κ : ℕ → S → Measure S) (n : ℕ) :
    chainLaw μ κ (n + 1) = (chainLaw μ κ n).bind (κ n) := rfl

/-- **Finite iteration.** -/
theorem tvLe_chain {μ' μ : Measure S} {δ : ℝ≥0∞} (hμ : TVLe μ' μ δ)
    {κ' κ : ℕ → S → Measure S} (hκ' : ∀ n, Measurable (κ' n)) (hκ : ∀ n, Measurable (κ n))
    (hκ1 : ∀ n s, κ n s univ ≤ 1) {τ : ℕ → S → ℝ≥0∞}
    (hκκ : ∀ n, ∀ᵐ s ∂chainLaw μ' κ' n, TVLe (κ' n s) (κ n s) (τ n s)) (N : ℕ) :
    TVLe (chainLaw μ' κ' N) (chainLaw μ κ N)
      (δ + ∑ n ∈ Finset.range N, ∫⁻ s, τ n s ∂chainLaw μ' κ' n) := by
  induction N with
  | zero =>
    simp only [chainLaw_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    exact hμ
  | succ N ih =>
    rw [chainLaw_succ, chainLaw_succ]
    refine tvLe_mono (le_of_eq ?_)
      (tvLe_bind ih (hκ' N).aemeasurable (hκ N) (hκ1 N) (hκκ N))
    rw [Finset.sum_range_succ]
    ring

/-- **Bounded stopped iteration.** If the step bound is only known before a stopping condition, and the
compared kernels are the identity after it, a cost on the stopped region is not needed: take
`τ n s = 0` there. This is the specialization of `tvLe_chain` to step costs supported on a set
`D n` (not yet stopped) and bounded by `b n` there. -/
theorem tvLe_chain_bounded {μ' μ : Measure S} {δ : ℝ≥0∞} (hμ : TVLe μ' μ δ)
    {κ' κ : ℕ → S → Measure S} (hκ' : ∀ n, Measurable (κ' n)) (hκ : ∀ n, Measurable (κ n))
    (hκ1 : ∀ n s, κ n s univ ≤ 1) {D : ℕ → Set S} (hD : ∀ n, MeasurableSet (D n))
    {b : ℕ → ℝ≥0∞}
    (hκκ : ∀ n, ∀ᵐ s ∂chainLaw μ' κ' n,
      TVLe (κ' n s) (κ n s) ((D n).indicator (fun _ => b n) s)) (N : ℕ) :
    TVLe (chainLaw μ' κ' N) (chainLaw μ κ N)
      (δ + ∑ n ∈ Finset.range N, b n * chainLaw μ' κ' n (D n)) := by
  have h := tvLe_chain hμ hκ' hκ hκ1 hκκ N
  refine tvLe_mono (le_of_eq ?_) h
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [lintegral_indicator (hD n), setLIntegral_const]

end IGBlueprint.Lib.N8_2Iter
