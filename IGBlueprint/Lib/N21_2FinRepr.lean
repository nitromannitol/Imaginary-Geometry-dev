import IGBlueprint.Lib.N21_2FinWindow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Node 21.2: the conditional mean on the plane is the bank mean up to one integer -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric ProbabilityTheory
open scoped NNReal ENNReal Real Classical Manifold ContDiff

namespace IGBlueprint.Lib.N21_2Fin

open N21_3 N20_0

/-- **A local representation is a representation.** -/
theorem rep_of_local {V : Window} (F : Fld V) {U : Set ℂ} {g : ℂ → ℝ} (hg : ContinuousOn g U) {c : ℝ}
    (h : ∀ z ∈ U, ∃ δ > 0, ball z δ ⊆ U ∧ ∀ ψ : Test V, tsupport (ψ : ℂ → ℝ) ⊆ ball z δ →
      F ψ = (∫ z, g z * ψ z) + c * mass ψ) (ψ : Test V) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ U) :
    F ψ = (∫ z, g z * ψ z) + c * mass ψ := by
  choose! δ hδ hB hF using h
  have hK : IsCompact (tsupport ψ) := ψ.hasCompactSupport
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun z => ball z (δ z)) fun z hz => ball_mem_nhds z (hδ z (hψ hz))
  obtain ⟨q, hq⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_tsupport ψ)
    (fun z : {z // z ∈ t} => ball (z : ℂ) (δ z)) (fun _ => isOpen_ball) (by
      intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hzy⟩)
  have hsm : ∀ z, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (q z : ℂ → ℝ) := fun z =>
    contMDiff_iff_contDiff.1 (q z).contMDiff
  have hsub : ∀ z, tsupport (fun w => q z w * ψ w) ⊆ tsupport ψ := fun z =>
    tsupport_mul_subset_right (f := fun w => q z w) (g := ψ)
  let ψ' : {z // z ∈ t} → Test V := fun z => ⟨fun w => q z w * ψ w, (hsm z).mul ψ.contDiff,
    ψ.hasCompactSupport.mul_left, (hsub z).trans ψ.tsupport_subset⟩
  have hsum : ∑ z, ψ' z = ψ := by
    refine TestFunction.ext fun w => ?_
    rw [sum_test_apply]
    show ∑ z, q z w * ψ w = ψ w
    rw [← Finset.sum_mul]
    by_cases hw : w ∈ tsupport ψ
    · rw [← finsum_eq_sum_of_fintype, q.sum_eq_one hw, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
  have hF' : ∀ z, F (ψ' z) = (∫ w, g w * ψ' z w) + c * mass (ψ' z) := fun z =>
    hF z (hψ (htK z z.2)) (ψ' z) ((tsupport_mul_subset_left (f := fun w => q z w) (g := ψ)).trans (hq z))
  have hi : ∀ z, Integrable fun w => g w * ψ' z w := fun z => by
    let W : Window := ⟨ball (z : ℂ) (δ z), isOpen_ball⟩
    obtain ⟨χ, hχ⟩ := exists_test_window (W := W) (ψ' z)
      ((tsupport_mul_subset_left (f := fun w => q z w) (g := ψ)).trans (hq z))
    have := integrable_window χ (g := g) (hg.mono (hB z (hψ (htK z z.2))))
    rwa [hχ] at this
  have hm : ∀ z, Integrable fun w => ψ' z w := fun z =>
    (ψ' z).continuous.integrable_of_hasCompactSupport (ψ' z).hasCompactSupport
  have hψw : ∀ w, ψ w = ∑ z, ψ' z w := fun w => by rw [← sum_test_apply, hsum]
  have h1 : ∫ w, g w * ψ w = ∑ z, ∫ w, g w * ψ' z w := by
    rw [← integral_finsetSum _ fun z _ => hi z]
    refine integral_congr_ae (.of_forall fun w => ?_)
    show g w * ψ w = ∑ z, g w * ψ' z w
    rw [hψw w, Finset.mul_sum]
  have h2 : mass ψ = ∑ z, mass (ψ' z) := by
    show ∫ w, ψ w = ∑ z, ∫ w, ψ' z w
    rw [← integral_finsetSum _ fun z _ => hm z]
    exact integral_congr_ae (.of_forall hψw)
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  conv_lhs => rw [← hsum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun z _ => hF' z

variable {p : Seed} [hg : Fact p.good]

theorem zero_notMem_farWin (n : ℕ) : (0 : ℂ) ∉ points (farWin n) := fun h => by
  rw [mem_farWin, norm_zero] at h
  exact absurd h (not_lt.2 (by positivity))

/-- **One ray.** -/
theorem ray_mean {e : PlaneRay} (he : e.generated) (hX : Continuous e.X) {n₀ : ℕ} {t : ℝ} (ht : -(n₀ : ℝ) ≤ t)
    {μ : ∀ n : ℕ, Fld (farWin (n₀ + n))} (M : PlaneField)
    (hM : ∀ n : ℕ, ∃ k : ℤ, ∀ (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points (farWin (n₀ + n))),
      M ψ = μ n (toWin ψ h) + k * p.r * mass ψ)
    (H : ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, ∀ i j : ℕ, closedBall (ctr i) (rad j) ⊆ points (farWin (n₀ + n)) →
      Disjoint (closedBall (ctr i) (rad j)) (e.trace t) →
      ∀ k (hk : tsupport (tests k : ℂ → ℝ) ⊆ points (farWin (n₀ + n))),
        tsupport (tests k : ℂ → ℝ) ⊆ closedBall (ctr i) (rad j) →
        Near p e t m (closedBall (ctr i) (rad j)) (tests k) (μ n (toWin (tests k) hk))) :
    e.hasBanks p t ∧ ∃ n : ℤ, Represents M (e.outside t) fun z => e.mean p t z + n * p.r := by
  have hr : p.r ≠ 0 := (r_pos (p := p)).ne'
  have hst : ∀ n : ℕ, 1 ≤ n → -((n₀ + n : ℕ) : ℝ) < t := fun n hn => by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  choose! m hm using H
  choose k hk using hM
  have hw := fun (n : ℕ) (hn : 1 ≤ n) => window_mean he hX (hst n hn) (farWin_subset (n₀ + n) e he) (μ n) (hm n hn)
  have hwin : ∀ z ∈ e.outside t, ∃ n : ℕ, 1 ≤ n ∧ z ∈ e.outside t ∩ points (farWin (n₀ + n)) := fun z hz => by
    have hz0 : z ≠ 0 := fun h => hz (h ▸ mem_insert _ _)
    obtain ⟨N, hN⟩ := iUnion_farWin hz0
    exact ⟨N + 1, by omega, hz, farWin_mono (show N ≤ n₀ + (N + 1) by omega) hN⟩
  have hharm : Harmonic (e.outside t) (e.mean p t) := fun z hz => by
    obtain ⟨n, hn, h⟩ := hwin z hz
    exact (hw n hn).2.1 z h
  refine ⟨⟨hharm, fun z hz => ?_⟩, k 1 - m 1, ?_⟩
  · obtain ⟨n, hn, h⟩ := hwin z hz.1
    exact (hw n hn).1 z h hz.2
  -- the local formula with the integer of the window
  have hloc : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ e.outside t ∩ points (farWin (n₀ + n)), ∃ δ > 0,
      ball z δ ⊆ e.outside t ∩ points (farWin (n₀ + n)) ∧ ∀ ψ : PlaneTest, tsupport (ψ : ℂ → ℝ) ⊆ ball z δ →
        M ψ = (∫ z, e.mean p t z * ψ z) + ((k n - m n : ℤ) : ℝ) * p.r * mass ψ := fun n hn z hz => by
    obtain ⟨δ, hδ, hB, h1⟩ := (hw n hn).2.2 z hz
    refine ⟨δ, hδ, hB, fun ψ hψ => ?_⟩
    rw [hk n ψ (hψ.trans (hB.trans inter_subset_right)), h1 _ hψ, mass_toWin]
    push_cast
    show (∫ z, e.mean p t z * ψ z) - _ + _ = _
    ring
  -- the integer does not depend on the window
  have hconst : ∀ n : ℕ, 1 ≤ n → k n - m n = k 1 - m 1 := fun n hn => by
    obtain ⟨z, hz⟩ : ∃ z : ℂ, 4 * Real.exp (|t| + 1) < ‖z‖ := ⟨((4 * Real.exp (|t| + 1) + 1 : ℝ) : ℂ), by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith⟩
    have h1 : z ∈ e.outside t := by
      have h2 := norm_exterior he (s := t) ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [le_abs_self t]))
        (by norm_num)).trans_lt hz)
      exact fun h => connectedComponentIn_subset _ _ h2 (mem_image_of_mem pt h)
    have h2 : ∀ n : ℕ, z ∈ points (farWin n) := fun n => mem_farWin.2
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by have := abs_nonneg t; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith))
        (by norm_num)).trans_lt hz)
    obtain ⟨δ, hδ, hB, h3⟩ := hloc n hn z ⟨h1, h2 _⟩
    obtain ⟨δ', hδ', hB', h4⟩ := hloc 1 le_rfl z ⟨h1, h2 _⟩
    obtain ⟨i, j, -, -, h5⟩ := exists_ball_idx isOpen_ball (mem_ball_self (x := z) (lt_min hδ hδ')) one_pos
    have h6 := h3 (bumpT i j) (by rw [tsupport_bumpT]; exact h5.trans (ball_subset_ball (min_le_left _ _)))
    have h7 := h4 (bumpT i j) (by rw [tsupport_bumpT]; exact h5.trans (ball_subset_ball (min_le_right _ _)))
    have h8 : mass (bumpT i j) = 1 := (bumpF i j).integral_normed
    rw [h6, h8, mul_one, mul_one] at h7
    exact_mod_cast mul_right_cancel₀ hr (add_left_cancel h7)
  intro φ hφ
  have hcont : ContinuousOn (e.mean p t) (e.outside t) := fun z hz => (hharm z hz).1.continuousAt.continuousWithinAt
  have h1 := rep_of_local M hcont (c := ((k 1 - m 1 : ℤ) : ℝ) * p.r) (fun z hz => by
    obtain ⟨n, hn, h⟩ := hwin z hz
    obtain ⟨δ, hδ, hB, h2⟩ := hloc n hn z h
    exact ⟨δ, hδ, hB.trans inter_subset_left, by rw [← hconst n hn]; exact h2⟩) φ hφ
  obtain ⟨χ, hχ⟩ := exists_test_window (W := ⟨e.outside t, (trace_closed he t).isOpen_compl⟩) φ hφ
  have h2 := integrable_window χ (g := e.mean p t) hcont
  rw [hχ] at h2
  have h3 : Integrable fun z => φ z := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  rw [h1]
  simp_rw [add_mul]
  rw [integral_add h2 (h3.const_mul _), integral_const_mul]
  rfl

end IGBlueprint.Lib.N21_2Fin
