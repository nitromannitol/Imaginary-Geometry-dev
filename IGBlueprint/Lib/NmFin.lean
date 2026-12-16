import IGBlueprint.Lib.NmPath
import InteractingSLE.Spec.Sec2.OneForceLaw
import QuantumZipper.Proofs.RS.TransienceCanon

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Nonmerger

For `q = 2`, `ρ = 0`, almost surely every solution of the gap equation started inside `(0, 2π)`
stays inside (`ae_interior`): if it left `(0, 2π)` before `N`, then for every level
`ε_j = 2 e^{-(j + k₀)}` the regularized gap would leave `(ε_j, 2π - ε_j)` before `N`
(`NmPath.exit_of_hit`), an event of probability at most `C / j` (`NmHit.measure_exit_le`).
Two interior solutions driven by the same Brownian path never meet (`NmPath.ne_of_interior`),
which gives `Nonmerger μ` (`nonmerger`). -/

namespace IGBlueprint.Lib.NmFin

open IGBlueprint.Lib.NmHit IGBlueprint.Lib.NmPath InteractingSLE

/-- A set of measure at most `C / k` for all `k ≥ 1` is null. -/
theorem null_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s : Set Ω} (C : ℝ) (h : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * P.real s ≤ C) : P s = 0 := by
  have hs0 : P.real s ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (C / P.real s))
    have hk1 : 1 ≤ k := by exact_mod_cast ((le_max_left _ _).trans_lt hk).le
    have h1 := h k hk1
    have h2 : C / P.real s < k := (le_max_right 1 (C / P.real s)).trans_lt hk
    rw [div_lt_iff₀ hpos] at h2
    linarith
  have : P.real s = 0 := le_antisymm hs0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top P s)).1 this

theorem le_neg_log_sin {k : ℝ} (hk : 0 ≤ k) :
    k ≤ -Real.log (Real.sin (2 * Real.exp (-k) / 2)) := by
  have e : 2 * Real.exp (-k) / 2 = Real.exp (-k) := by ring
  rw [e]
  have h1 : Real.exp (-k) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hp : 0 < Real.sin (Real.exp (-k)) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.exp_pos _) (by linarith [Real.pi_gt_three])
  have hs := Real.sin_le (Real.exp_pos (-k)).le
  have := Real.log_le_log hp hs
  rw [Real.log_exp] at this
  linarith

theorem eps_lt {m : ℝ} (hm : 0 < m) : ∃ k0 : ℕ, ∀ a : ℝ, (k0 : ℝ) ≤ a → 2 * Real.exp (-a) < m := by
  obtain ⟨k0, hk0⟩ := exists_nat_gt (2 / m)
  refine ⟨k0, fun a ha => ?_⟩
  have hexp := Real.add_one_le_exp a
  have hea := Real.exp_pos a
  have h2 : 2 < a * m := (div_lt_iff₀ hm).1 (lt_of_lt_of_le hk0 ha)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hea]
  nlinarith [mul_le_mul_of_nonneg_left hexp hm.le]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Almost surely, solutions started inside `(0, 2π)` stay inside.** -/
theorem ae_interior [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (μ : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 (2 * π)) :
    ∀ᵐ ω ∂P, ∀ X : Angle, GapEq 2 0 μ (fun t => B t ω) X → X 0 = z →
      ∀ t, X t ∈ Ioo 0 (2 * π) := by
  have hF := OneForce.isFilteredBrownianReal_natFilt hB hBm
  have hN : ∀ N : ℕ, ∀ᵐ ω ∂P, ∀ X : Angle, GapEq 2 0 μ (fun t => B t ω) X → X 0 = z →
      ∀ t ≤ (N : ℝ≥0), X t ∈ Ioo 0 (2 * π) := by
    intro N
    set m := min z (2 * π - z) with hmdef
    have hm : 0 < m := lt_min hz.1 (by linarith [hz.2])
    have hmπ : m ≤ π := by
      rcases le_total z π with hzπ | hzπ
      · exact (min_le_left _ _).trans hzπ
      · exact (min_le_right _ _).trans (by linarith)
    obtain ⟨k0, hk0⟩ := eps_lt hm
    set ε : ℕ → ℝ := fun j => 2 * Real.exp (-((j : ℝ) + k0)) with hεdef
    have hεm : ∀ j, ε j < m := fun j =>
      hk0 _ (by have := j.cast_nonneg (α := ℝ); linarith)
    have hε0 : ∀ j, 0 < ε j := fun j => by positivity
    have hεπ : ∀ j, ε j < π := fun j => lt_of_lt_of_le (hεm j) hmπ
    have hzε : ∀ j, z ∈ Ioo (ε j) (2 * π - ε j) := fun j => by
      have h1 := hεm j
      have h2 := min_le_left z (2 * π - z)
      have h3 := min_le_right z (2 * π - z)
      exact ⟨by linarith, by linarith⟩
    set C : ℝ := -Real.log (Real.sin (z / 2)) + (μ ^ 2 + 1 / 4) * ((N : ℝ≥0) : ℝ) with hC
    set E : ℕ → ℕ → Set Ω := fun n j => {ω | (∃ t ≤ (N : ℝ≥0),
      Xr μ (ε j) z B t ω ∉ Ioo (ε j) (2 * π - ε j)) ∧ ∀ t ≤ (N : ℝ≥0), |B t ω| < n} with hE
    have hEb : ∀ n j, -Real.log (Real.sin (ε j / 2)) * P.real (E n j) ≤ C := fun n j =>
      measure_exit_le hF hBc hB0 (hε0 j) (hεπ j) (Ioo_subset_Icc_self (hzε j))
        (Nat.cast_nonneg n) (N : ℝ≥0)
    have hnull : ∀ n, P (⋂ j, E n j) = 0 := fun n => null_of_bound C fun k _ => by
      have h1 : (k : ℝ) ≤ -Real.log (Real.sin (ε k / 2)) := by
        have hk := le_neg_log_sin (k := (k : ℝ) + k0) (by positivity)
        have : (k : ℝ) ≤ (k : ℝ) + k0 := by have := k0.cast_nonneg (α := ℝ); linarith
        exact this.trans hk
      have h2 : P.real (⋂ j, E n j) ≤ P.real (E n k) :=
        measureReal_mono (iInter_subset _ k) (measure_ne_top _ _)
      calc (k : ℝ) * P.real (⋂ j, E n j)
          ≤ -Real.log (Real.sin (ε k / 2)) * P.real (E n k) :=
            mul_le_mul h1 h2 measureReal_nonneg ((Nat.cast_nonneg k).trans h1)
        _ ≤ C := hEb n k
    rw [ae_iff]
    refine measure_mono_null ?_ (measure_iUnion_null hnull)
    intro ω hω
    simp only [mem_setOf_eq, not_forall] at hω
    obtain ⟨X, hX, hX0, t, htN, hout⟩ := hω
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (N : ℝ≥0))).exists_bound_of_continuousOn
      (hBc ω).continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt R
    simp only [mem_iUnion, mem_iInter]
    refine ⟨n, fun j => ⟨exit_of_hit hBc (hε0 j) (hεπ j) hX hX0 (hzε j)
      ⟨t, htN, fun h => hout (Ioo_subset_Ioo (hε0 j).le (by linarith [hε0 j]) h)⟩,
      fun s hs => ?_⟩⟩
    have := hR s ⟨zero_le, hs⟩
    rw [Real.norm_eq_abs] at this
    linarith
  filter_upwards [ae_all_iff.2 hN] with ω h X hX hX0 t
  obtain ⟨N, hNt⟩ := exists_nat_ge t
  exact h N X hX hX0 t hNt

/-- **Nonmerger.** -/
theorem nonmerger (μ : ℝ) : Nonmerger μ := by
  intro x hx y hy hxy e B hP hB
  have := hP
  obtain ⟨B', hm, hc, h0, hB', hae⟩ := QuantumZipper.RS.exists_good_version0 hB
  filter_upwards [hae, ae_interior hB' hm hc h0 μ hx, ae_interior hB' hm hc h0 μ hy]
    with ω hBeq hX' hY'
  intro X Y hX hY hX0 hY0 t
  have hb : (fun t => B t ω) = fun t => B' t ω := funext fun t => (hBeq t).symm
  rw [hb] at hX hY
  exact ne_of_interior hX hY (hX' X hX hX0) (hY' Y hY hY0) (by rw [hX0, hY0]; exact hxy) t

end IGBlueprint.Lib.NmFin
