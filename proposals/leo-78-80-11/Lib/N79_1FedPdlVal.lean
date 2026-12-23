import IGBlueprint.Lib.N79_1FedPtdStp
import IGBlueprint.Lib.N29_1HarmonicBank

/-!
# `DoorLaw` of node 79.1: the mean of the disk field on the edge

In the coordinate `x` of the cover the mean of the disk field of a reciprocal word, with the turning of the exponential, is on each arc between
two marks one of the constants `Vals` (`edge_val`). A continuous function with values in a countable set is constant on an interval (`const_of_countable`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPdl

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.Lib.N79_1Fed.Taf (vals)

/-- The mean at the point `x` of the edge, read by the exponential. -/
def edgeV (a : CircleWord) (q C x : ℝ) : ℝ := a.harmonic q C (cis x) + (a.strength q * x - chi q * (x + π / 2))

theorem edge_val {q ρ w v x : ℝ} (hq : 0 < q) (hg : v + 2 * π - w ∈ Icc 0 (2 * π)) (hw : ∀ j : ℤ, x ≠ w + j * (2 * π)) (hv : ∀ j : ℤ, x ≠ v + j * (2 * π)) :
    edgeV (CircleWord.reciprocal w v ρ) q (π * chi q / 2 - ρ * lam q / 2) x ∈ Vals q ρ := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hT := Real.two_pi_pos
  set n : ℤ := ⌊(x - w) / (2 * π)⌋ with hn
  have h1 := Int.floor_le ((x - w) / (2 * π))
  have h2 := Int.lt_floor_add_one ((x - w) / (2 * π))
  rw [← hn, le_div_iff₀ hT] at h1
  rw [← hn, div_lt_iff₀ hT] at h2
  have h3 : w + n * (2 * π) < x := lt_of_le_of_ne (by linarith) (Ne.symm (hw n))
  have hA := N21_1.A_eq_of (θ := x - w) (k := n) ⟨by linarith, by linarith⟩
  have hh : (CircleWord.reciprocal w v ρ).harmonic q (π * chi q / 2 - ρ * lam q / 2) (cis x) =
      (π * chi q / 2 - ρ * lam q / 2) - (w + ρ * v / 2) / Real.sqrt q - 2 / Real.sqrt q * N21_1.A (x - w) - ρ / Real.sqrt q * N21_1.A (x - v) := by
    refine (congrFun (N21_1.harmonic_cis (CircleWord.reciprocal w v ρ) q (π * chi q / 2 - ρ * lam q / 2)) x).trans ?_
    have e1 : (∑ i, (CircleWord.reciprocal w v ρ).ρ i * (CircleWord.reciprocal w v ρ).v i) = ρ * v := by
      change (∑ i : Fin 1, ρ * v) = _; simp
    have e2 : (∑ i, (CircleWord.reciprocal w v ρ).ρ i / Real.sqrt q * N21_1.A (x - (CircleWord.reciprocal w v ρ).v i)) = ρ / Real.sqrt q * N21_1.A (x - v) := by
      change (∑ i : Fin 1, ρ / Real.sqrt q * N21_1.A (x - v)) = _; simp
    rw [e1, e2]; rfl
  have hst : (CircleWord.reciprocal w v ρ).strength q = chi q + (2 + ρ) / (2 * Real.sqrt q) := by
    have : (CircleWord.reciprocal w v ρ).total = ρ := by change (∑ i : Fin 1, ρ) = _; simp
    unfold CircleWord.strength; rw [this]
  have hlam : lam q = π / Real.sqrt q := rfl
  unfold edgeV
  rcases lt_or_gt_of_ne (hv (n + 1)) with h4 | h4
  · push_cast at h4
    have hB := N21_1.A_eq_of (θ := x - v) (k := n) ⟨by linarith [hg.2], by linarith⟩
    refine ⟨2, n, ?_⟩
    rw [hh, hst, hA, hB, hlam]
    simp only [vals, Matrix.cons_val]
    rw [hlam]; field_simp; ring
  · push_cast at h4
    have hB := N21_1.A_eq_of (θ := x - v) (k := n + 1) (by push_cast; constructor <;> linarith [hg.1])
    refine ⟨3, n, ?_⟩
    push_cast at hB
    rw [hh, hst, hA, hB, hlam]
    simp only [vals, Matrix.cons_val]
    rw [hlam]; field_simp; ring

theorem vals_countable (q ρ : ℝ) : (Vals q ρ).Countable := by
  refine (countable_range fun k : Fin 4 × ℤ => vals q ρ k.1 + k.2 * (lam q * (2 + ρ))).mono ?_
  rintro _ ⟨i, j, rfl⟩; exact ⟨(i, j), rfl⟩

theorem const_of_countable {S : Set ℝ} (hS : IsPreconnected S) {V : Set ℝ} (hV : V.Countable) {F : ℝ → ℝ} (hF : ContinuousOn F S) (hm : ∀ t ∈ S, F t ∈ V)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : F s = F t := by
  have key : ∀ s ∈ S, ∀ t ∈ S, ¬ F s < F t := fun s hs t ht h => by
    obtain ⟨y, hy, hyV⟩ := (hV.dense_compl ℝ).exists_between h
    obtain ⟨u, hu, e⟩ := (hS.image F hF).ordConnected.out (mem_image_of_mem F hs) (mem_image_of_mem F ht) ⟨hyV.1.le, hyV.2.le⟩
    exact hy (e ▸ hm u hu)
  exact le_antisymm (not_lt.1 (key t ht s hs)) (not_lt.1 (key s hs t ht))

/-- The mean is continuous at a point of the circle which is no mark. -/
theorem mean_cont {q ρ w v x C : ℝ} (hw : ∀ j : ℤ, x ≠ w + j * (2 * π)) (hv : ∀ j : ℤ, x ≠ v + j * (2 * π)) :
    ContinuousAt ((CircleWord.reciprocal w v ρ).harmonic q C) (cis x) := by
  refine N29_1.harmonic_continuousAt_cis _ q C x (fun h => ?_) fun i h => ?_
  · obtain ⟨k, hk⟩ := N79_2.cis_eq_cis h
    exact hw k hk
  · have hi : (CircleWord.reciprocal w v ρ).v i = v := by
      have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
      subst i; rfl
    rw [hi] at h
    obtain ⟨k, hk⟩ := N79_2.cis_eq_cis h
    exact hv k hk

/-- The mean is bounded. -/
theorem mean_bound (a : CircleWord) (q C : ℝ) : ∃ B, ∀ z, |a.harmonic q C z| ≤ B := by
  refine ⟨|C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q| + |2 / Real.sqrt q| * π + ∑ i, |a.ρ i / Real.sqrt q| * π, fun z => ?_⟩
  unfold CircleWord.harmonic
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  all_goals rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)

end IGBlueprint.Lib.N79_1FedPdl
