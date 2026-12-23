import IGBlueprint.Lib.N39_3FinOp

/-!
# Node 39.3: the tests near the obstacle, and their limits

`sel`: tests near `E` whose vectors tend to an orthonormal family with a rate, with a Gram matrix between `7/8` and `1`.
`exists_X`: the limits of the pairings with these tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {D U : Window} {m : ℕ}

theorem orth_norm {e : Fin m → EH D} (he : Orthonormal ℝ e) (u : Fin m → ℝ) : ‖∑ i, u i • e i‖ ^ 2 = ∑ i, u i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, he.inner_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [sq]

theorem sel (hD : Bornology.IsBounded (points D)) (hnD : (points D).Nonempty) (hU : U ≤ D) {E N : Set ℂ} (hE : IsCompact E)
    (hN : IsOpen N) (hEN : E ⊆ N) (hUE : points U = points D \ E) {e : Fin m → EH D} (he : Orthonormal ℝ e)
    (heM : ∀ i, e i ∈ (sub hU)ᗮ) : ∃ ψ : ℕ → Fin m → Test D, (∀ j i, tsupport (ψ j i) ⊆ N) ∧
      (∀ j u, greenCov (points D) (cmb (ψ j) u) (cmb (ψ j) u) ≤ ∑ i, u i ^ 2) ∧
      (∀ j u, 7 / 8 * ∑ i, u i ^ 2 ≤ greenCov (points D) (cmb (ψ j) u) (cmb (ψ j) u)) ∧
      ∀ j i, ‖rz (ψ j i) - e i‖ ≤ (1 / 2 : ℝ) ^ j := by
  have hA := adm_bdd hD
  let δ : ℕ → ℝ := fun j => (64 * (m + 1 : ℝ))⁻¹ * (1 / 2) ^ j
  have hδ : ∀ j, 0 < δ j := fun j => by positivity
  choose ψ₀ h1 h2 using fun (j : ℕ) (i : Fin m) => near hD hnD hU hE hN hEN hUE (heM i) (hδ j)
  let s : ℕ → ℝ := fun j => m * δ j
  have hs0 : ∀ j, 0 ≤ s j := fun j => mul_nonneg (Nat.cast_nonneg _) (hδ j).le
  have hmδ : ∀ j, (m + 1) * δ j = (1 / 64) * (1 / 2) ^ j := fun j => by
    change (m + 1 : ℝ) * ((64 * (m + 1 : ℝ))⁻¹ * (1 / 2) ^ j) = _
    have : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hs1 : ∀ j, s j ≤ 1 / 64 := fun j => by
    have h3 : s j ≤ (m + 1) * δ j := by change (m : ℝ) * δ j ≤ _; nlinarith [hδ j]
    rw [hmδ] at h3
    have h4 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  let a : ℕ → ℝ := fun j => (1 + s j)⁻¹
  have ha0 : ∀ j, 0 < a j := fun j => inv_pos.2 (by linarith [hs0 j])
  have ha : ∀ j, a j * (1 + s j) = 1 := fun j => inv_mul_cancel₀ (by linarith [hs0 j])
  have hrz : ∀ j i, rz (a j • ψ₀ j i) = a j • rz (ψ₀ j i) := fun j i => (rzL hA hnD).map_smul _ _
  -- the norm of a combination
  have key : ∀ (j : ℕ) (u : Fin m → ℝ), greenCov (points D) (cmb (fun i => a j • ψ₀ j i) u) (cmb (fun i => a j • ψ₀ j i) u) =
      (a j * ‖∑ i, u i • rz (ψ₀ j i)‖) ^ 2 := fun j u => by
    rw [cov_eq hA, real_inner_self_eq_norm_sq, rz_cmb hA hnD]
    congr 1
    have h3 : ∑ i, u i • rz (a j • ψ₀ j i) = a j • ∑ i, u i • rz (ψ₀ j i) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hrz, smul_comm]
    rw [h3, norm_smul, Real.norm_of_nonneg (ha0 j).le]
  have hR : ∀ u : Fin m → ℝ, ‖∑ i, u i • e i‖ = √(∑ i, u i ^ 2) := fun u => by
    rw [← orth_norm he, Real.sqrt_sq (norm_nonneg _)]
  have hdiff : ∀ (j : ℕ) (u : Fin m → ℝ), ‖∑ i, u i • rz (ψ₀ j i) - ∑ i, u i • e i‖ ≤ s j * √(∑ i, u i ^ 2) := fun j u => by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ i ∈ Finset.univ, ‖u i • rz (ψ₀ j i) - u i • e i‖ ≤ √(∑ i, u i ^ 2) * δ j := fun i _ => by
      have h4 : u i • rz (ψ₀ j i) - u i • e i = u i • (rz (ψ₀ j i) - e i) := (smul_sub _ _ _).symm
      rw [h4, norm_smul]
      refine mul_le_mul ?_ (h2 j i).le (norm_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (m : ℝ) * (_ * δ j) = m * δ j * _
    ring
  refine ⟨fun j i => a j • ψ₀ j i, fun j i => (tsupport_smul_subset_right (fun _ => a j) (ψ₀ j i)).trans (h1 j i), fun j u => ?_,
    fun j u => ?_, fun j i => ?_⟩
  · rw [key]
    set R := √(∑ i, u i ^ 2) with hRd
    have hR2 : R ^ 2 = ∑ i, u i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : ‖∑ i, u i • rz (ψ₀ j i)‖ ≤ (1 + s j) * R := by
      have h4 := norm_le_norm_add_norm_sub' (∑ i, u i • rz (ψ₀ j i)) (∑ i, u i • e i)
      rw [hR] at h4
      linarith [hdiff j u]
    rw [← hR2]
    refine pow_le_pow_left₀ (mul_nonneg (ha0 j).le (norm_nonneg _)) ?_ 2
    calc _ ≤ a j * ((1 + s j) * R) := mul_le_mul_of_nonneg_left h3 (ha0 j).le
      _ = R := by rw [← mul_assoc, ha, one_mul]
  · rw [key]
    set R := √(∑ i, u i ^ 2) with hRd
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = ∑ i, u i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : (1 - s j) * R ≤ ‖∑ i, u i • rz (ψ₀ j i)‖ := by
      have h4 := norm_le_norm_add_norm_sub (∑ i, u i • rz (ψ₀ j i)) (∑ i, u i • e i)
      rw [hR] at h4
      linarith [hdiff j u]
    have h5 : 15 / 16 ≤ a j * (1 - s j) := by
      have h6 := ha j
      have h7 := hs1 j
      have h8 := hs0 j
      have h9 : a j ≤ 1 := by nlinarith [ha0 j]
      nlinarith [ha0 j]
    have h6 : 15 / 16 * R ≤ a j * ‖∑ i, u i • rz (ψ₀ j i)‖ :=
      calc 15 / 16 * R ≤ a j * (1 - s j) * R := mul_le_mul_of_nonneg_right h5 hR0
        _ = a j * ((1 - s j) * R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (ha0 j).le
    rw [← hR2]
    calc 7 / 8 * R ^ 2 ≤ (15 / 16 * R) ^ 2 := by nlinarith [sq_nonneg R]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h6 2
  · have h3 : rz (a j • ψ₀ j i) - e i = a j • (rz (ψ₀ j i) - e i) - (a j * s j) • e i := by
      rw [hrz, smul_sub, sub_sub, ← add_smul, show a j + a j * s j = 1 by linarith [ha j], one_smul]
    have h9 : a j ≤ 1 := by nlinarith [ha0 j, ha j, hs0 j]
    have h4 : ‖rz (a j • ψ₀ j i) - e i‖ ≤ δ j + s j := by
      rw [h3]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (ha0 j).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) h9).trans (h2 j i).le
      · rw [norm_smul, he.1 i, mul_one, Real.norm_of_nonneg (mul_nonneg (ha0 j).le (hs0 j))]
        exact mul_le_of_le_one_left (hs0 j) h9
    refine h4.trans ?_
    have h5 : δ j + s j = (m + 1) * δ j := by change δ j + m * δ j = _; ring
    rw [h5, hmδ]
    have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    linarith

end IGBlueprint.Lib.N39_3Fin
