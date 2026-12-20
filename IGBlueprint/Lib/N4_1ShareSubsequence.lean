import IGBlueprint.Lib.N21_1PairCauchy
import Mathlib.Analysis.SpecificLimits.Normed

/-! Choose a common version for countably many readings from separate
mean Cauchy estimates. No joint choice over observed paths is needed. -/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Finset
namespace IGBlueprint.Lib.N4_1

theorem diagonal_bounds {J : Type} [Countable J] [Nonempty J] (N : J → ℕ → ℕ) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ j, ∀ᶠ n in atTop, N j n ≤ m n ∧ N j n ≤ m (n+1) := by
  obtain ⟨e,he⟩ := exists_surjective_nat J
  let B (p : ℕ × ℕ) := N (e p.1) p.2
  let m (n : ℕ) := max n (((range (n+1)) ×ˢ (range (n+1))).sup B)
  have hm (k n r : ℕ) (hk : k ≤ r) (hn : n ≤ r) : N (e k) n ≤ m r :=
    le_trans (le_sup (f := B) (b := (k,n))
      (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),mem_range.mpr (Nat.lt_succ_of_le hn)⟩))
      (le_max_right _ _)
  refine ⟨m,tendsto_atTop_mono (fun n => le_max_left n _) tendsto_id,?_⟩
  intro j
  obtain ⟨k,rfl⟩ := he j
  filter_upwards [eventually_ge_atTop k] with n hn
  exact ⟨hm k n n hn le_rfl,hm k n (n+1) (hn.trans (Nat.le_succ _)) (Nat.le_succ _)⟩

theorem common_reading_subsequence {J X : Type} [Countable J] [Nonempty J]
    [MeasurableSpace X] {P : Measure X} {f : ℕ → X → J → ℝ}
    (hi : ∀ n j, Integrable (fun x => f n x j) P)
    (hc : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ x, ‖f n x j - f k x j‖ ∂P) ≤ ε) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᵐ x ∂P, ∀ j, ∃ r : ℝ, Tendsto (fun n => f (m n) x j) atTop (𝓝 r) := by
  choose N hN using fun j (n : ℕ) => hc j ((1/2 : ℝ)^n) (by positivity)
  obtain ⟨m,hm,hb⟩ := diagonal_bounds N
  refine ⟨m,hm,ae_all_iff.mpr fun j => ?_⟩
  have hs : Summable (fun n => ∫ x, ‖f (m n) x j - f (m (n+1)) x j‖ ∂P) := by
    refine summable_geometric_two.of_norm_bounded_eventually_nat ?_
    filter_upwards [hb j] with n hn
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hN j n _ hn.1 _ hn.2
  have ha := N21_1Pair.ae_cauchy_of_summable_integral_dist
    (U := fun n x => f (m n) x j) (fun n => (hi _ _).sub (hi _ _)) hs
  filter_upwards [ha] with x hx
  exact cauchySeq_tendsto_of_complete hx

end IGBlueprint.Lib.N4_1
