import IGBlueprint.Lib.ExtMillerWuGrid
import IGBlueprint.Lib.ExtBeffaraMass

/-!
# Miller–Wu, boundary dimension: many hits with bounded energy force dimension
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- **Hits of a compact set on finer and finer grids.** -/
theorem dimH_ge_of_grid {K : Set ℝ} (hK : IsCompact K) {R γ c L : ℝ} (hR : 0 < R) (hγ : 0 < γ)
    (hc : 0 < c) (hL : 0 < L)
    (h : ∀ N₀ : ℕ, ∃ N, N₀ ≤ N ∧ 1 ≤ N ∧ ∃ (X : ℝ) (S : Finset ℕ), 0 < X ∧ S ⊆ Finset.Icc 1 N ∧
      (∀ i ∈ S, (K ∩ Icc (R + ((i : ℝ) - 1) * (R / (8 * N))) (R + i * (R / (8 * N)))).Nonempty) ∧
      c * X ≤ S.card ∧
      ∑ i ∈ S, ∑ k ∈ Finset.range (N + 1), (if i + k ∈ S then wt γ N k else 0) ≤ L * X ^ 2) :
    ENNReal.ofReal γ ≤ dimH K := by
  classical
  by_contra hlt
  push Not at hlt
  set K' : Set ℂ := (fun x : ℝ => (x : ℂ)) '' K with hK'
  have hK'c : IsCompact K' := hK.image Complex.continuous_ofReal
  have hdim : dimH K' = dimH K := Complex.isometry_ofReal.dimH_image K
  have h0 : μH[γ] K' = 0 := by
    have h := hausdorffMeasure_of_dimH_lt (s := K') (d := γ.toNNReal) (by rw [hdim]; exact hlt)
    rwa [Real.coe_toNNReal _ hγ.le] at h
  set ε := c ^ 2 / (4 * (8 / R) ^ γ * L) with hε
  have h8 : 0 < (8 / R) ^ γ := by positivity
  have hε0 : 0 < ε := by positivity
  obtain ⟨F, U, d, hUo, hd0, hUd, hcov, hsum⟩ := ExtBeffara.exists_open_cover hK'c hγ h0 hε0
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun i : {i // i ∈ F} => U i) hK'c
    (fun i => hUo i) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (R / (8 * η))
  obtain ⟨N, hNN, hN1, X, S, hX, hSN, hhit, hcard, hen⟩ := h N₀
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  set s := R / (8 * N) with hs
  have hs0 : 0 < s := by positivity
  have hsη : s < η := by
    have h1 : R / (8 * η) < N := hN₀.trans_le (by exact_mod_cast hNN)
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [hs, div_lt_iff₀ (by positivity)]; linarith
  -- choose a set of the cover for each hit
  have hcl : ∀ i : ℕ, ∃ k : ℕ, i ∈ S → k ∈ F ∧ ((R + ((i : ℝ) - 1) * s : ℝ) : ℂ) ∈ U k ∧
      ((R + i * s : ℝ) : ℂ) ∈ U k := fun i => by
    by_cases hi : i ∈ S
    · obtain ⟨a, haK, ha⟩ := hhit i hi
      obtain ⟨k, hk⟩ := hleb (a : ℂ) ⟨a, haK, rfl⟩
      have e1 : R + i * s = R + ((i : ℝ) - 1) * s + s := by ring
      refine ⟨k.1, fun _ => ⟨k.2, hk ?_, hk ?_⟩⟩
      · rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith [ha.1, ha.2]
      · rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith [ha.1, ha.2]
    · exact ⟨0, fun h => absurd h hi⟩
  choose cl hcl using hcl
  set Sk : ℕ → Finset ℕ := fun k => S.filter fun i => cl i = k with hSk
  have hSkS : ∀ k, Sk k ⊆ S := fun k => Finset.filter_subset _ _
  have hcardS : (S.card : ℝ) = ∑ k ∈ F, ((Sk k).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cl) (t := F) fun i hi => (hcl i hi).1]
    push_cast; rfl
  have hwt0 : ∀ k, 0 ≤ wt γ N k := fun k => Real.rpow_nonneg (by positivity) _
  set En : ℕ → ℝ := fun k => ∑ i ∈ Sk k, ∑ l ∈ Finset.range (N + 1),
    (if i + l ∈ Sk k then wt γ N l else 0) with hEn
  have hEn0 : ∀ k ∈ F, 0 ≤ En k := fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg
    fun l _ => by split_ifs; exacts [hwt0 l, le_rfl]
  have hEsum : ∑ k ∈ F, En k ≤ L * X ^ 2 := by
    refine le_trans ?_ hen
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := F) (g := cl) fun i hi => (hcl i hi).1]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
    by_cases h1 : i + l ∈ Sk k
    · rw [ite_eq_left h1, ite_eq_left (hSkS k h1)]
    · rw [ite_eq_right h1]; split_ifs; exacts [hwt0 l, le_rfl]
  have hpair : ∀ k ∈ F, ((Sk k).card : ℝ) ^ 2 ≤ (2 * (8 / R) ^ γ * d k ^ γ) * En k := fun k hk => by
    have h1 := sq_card_le (Sk k) ((hSkS k).trans hSN)
    have h2 : ((Sk k).card : ℝ) ^ 2 ≤ 2 * ∑ i ∈ Sk k, ∑ l ∈ Finset.range (N + 1),
        (if i + l ∈ Sk k then (1 : ℝ) else 0) := by
      have h3 := ENNReal.toReal_mono (by
        refine ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.sum_lt_top.2 fun i _ =>
          ENNReal.sum_lt_top.2 fun l _ => by split_ifs <;> simp).ne) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ => (ENNReal.sum_lt_top.2 fun l _ => by
        split_ifs <;> simp).ne] at h3
      simp only [ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h3
      refine h3.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.toReal_sum fun l _ => by split_ifs <;> simp]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp
    refine h2.trans ?_
    have h4 : ∑ i ∈ Sk k, ∑ l ∈ Finset.range (N + 1), (if i + l ∈ Sk k then (1 : ℝ) else 0) ≤
        (8 / R) ^ γ * d k ^ γ * En k := by
      rw [hEn]
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l _ => ?_
      split_ifs with h5
      · have hi' := Finset.mem_filter.1 hi
        have hl' := Finset.mem_filter.1 h5
        have g1 := (hcl i hi'.1).2
        have g2 := (hcl _ hl'.1).2
        rw [hi'.2] at g1
        rw [hl'.2] at g2
        have t1 := hUd k _ g1.1 _ g1.2
        have t2 := hUd k _ g1.2 _ g2.2
        rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_sub_comm] at t1 t2
        have e1 : R + (i : ℝ) * s - (R + ((i : ℝ) - 1) * s) = s := by ring
        have e2 : R + ((i + l : ℕ) : ℝ) * s - (R + (i : ℝ) * s) = l * s := by push_cast; ring
        rw [e1, abs_of_pos hs0] at t1
        rw [e2, abs_of_nonneg (by positivity)] at t2
        have t3 : ((max 1 l : ℕ) : ℝ) * s ≤ d k := by
          rcases max_choice 1 l with h6 | h6 <;> rw [h6]
          · simpa using t1
          · exact t2
        have hm0 : (0 : ℝ) < (max 1 l : ℕ) := by exact_mod_cast (le_max_left 1 l)
        rw [wt, ← Real.mul_rpow (by positivity) (hd0 k).le,
          ← Real.mul_rpow (mul_nonneg (by positivity) (hd0 k).le) (by positivity)]
        refine Real.one_le_rpow ?_ hγ.le
        rw [div_mul_eq_mul_div, div_mul_div_comm, one_le_div (by positivity)]
        have e3 : R = 8 * N * s := by rw [hs]; field_simp
        nlinarith [mul_le_mul_of_nonneg_left t3 (show 0 ≤ 8 * (N : ℝ) by positivity)]
      · simp
    linarith
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (r := fun k => ((Sk k).card : ℝ))
    (f := fun k => 2 * (8 / R) ^ γ * d k ^ γ) (g := En)
    (fun k _ => by have := hd0 k; positivity) hEn0 hpair
  rw [← hcardS, ← Finset.mul_sum] at hCS
  have h5 : (c * X) ^ 2 ≤ 2 * (8 / R) ^ γ * ε * (L * X ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) hcard 2).trans (hCS.trans ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hEsum
      (Finset.sum_nonneg hEn0) (by positivity)
  have h6 : 2 * (8 / R) ^ γ * ε * (L * X ^ 2) = c ^ 2 * X ^ 2 / 2 := by
    rw [hε]; field_simp; ring
  rw [h6] at h5
  have : 0 < c ^ 2 * X ^ 2 := by positivity
  nlinarith

end IGBlueprint.Lib.ExtMillerWu
