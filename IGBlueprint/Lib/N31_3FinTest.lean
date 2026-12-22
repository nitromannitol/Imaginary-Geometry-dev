import IGBlueprint.Lib.N31_3FinDisc

/-!
# Node 31.3: the difference of two fields on one test

`disc_test`: a test in a window is a combination of translates of one annulus test about seeds in this window, up to a small rest.
When the integers of these seeds all differ by `c`, the difference of the fields is `period k * c` on the test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open InteractingSLE.GFF (testIncl coe_testIncl)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U D : Window} {m : ℂ → ℝ} {k θ : ℝ}
  {w : ℕ → ℂ} {h₁ h₂ : Ω → Fld U} {γ₁ γ₂ : Ω → ℕ → Ray}

/-- Pairings with small tests are small. -/
theorem small_bd {h : Ω → Fld U} (hm : properMean U m) (hh : HasLawOn P h (gffLaw U m)) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ points U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Test U, tsupport (g : ℂ → ℝ) ⊆ K → ∀ s : ℝ, 0 ≤ s →
      (∀ v, |g v| ≤ s) → Bd P (fun x => h x g) (C * s) := by
  obtain ⟨C, hC, h1⟩ := N26_3Fin.gff_small hm.1 hm.2.2.2 hh hK hKU
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun g hg s hs hgs => ⟨N26_3Fin.apply_aemeasurable hh.1 g, ?_⟩⟩
  refine N26_3Fin.eLp_le_of_sq (by positivity) (le_of_eq ?_) (h1 g hg s hs hgs)
  rw [mul_pow, Real.sq_sqrt hC]

/-- The bound on one test, for each precision. -/
theorem test_bound (hO : OneSeed) (hS : SameIndex) (hDU : D ≤ U)
    (hh₁ : HasLawOn P h₁ (gffLaw U m)) (hh₂ : HasLawOn P h₂ (gffLaw U m))
    (H : ∀ j, SeedPair P U m k θ (w j) h₁ h₂ (fun x => γ₁ x j) fun x => γ₂ x j)
    (hd : points D ⊆ closure (range w)) (c : ℤ) (f : Test D) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : Ω → ℝ, Bd P Z ε ∧ ∀ᵐ x ∂P, (∀ j, w j ∈ points D → jump U w (γ₁ x) (γ₂ x) j = c) →
      |(h₁ x - h₂ x) (testIncl D U f) - period k * c * ∫ v, f v| ≤ Z x := by
  classical
  have := (H 0).prob
  have hm := (H 0).mean
  obtain ⟨K, hK, hKD, hnet⟩ := N26_3Fin.exists_net hd f
  have hKU : K ⊆ points U := hKD.trans hDU
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  obtain ⟨G, hG⟩ := N26_1Fin.exists_plateau hK.cthickening hδU
  obtain ⟨C₁, hC₁, hb₁⟩ := small_bd hm hh₁ hK hKU
  obtain ⟨C₂, hC₂, hb₂⟩ := small_bd hm hh₂ hK hKU
  set I := ∫ v, |f v| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  set E := Real.sqrt (energy univ G) with hE
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  set M := |period k * c| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  -- the sizes
  set s := ε / (2 * (C₁ + C₂ + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : C₁ * s + C₂ * s ≤ ε / 2 := by
    have : s * (2 * (C₁ + C₂ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  set η := ε / (2 * (I * M * E + 2 * I + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : I * M * E * η + 2 * I * η ≤ ε / 2 := by
    have : η * (2 * (I * M * E + 2 * I + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨r, hr, hnet⟩ := hnet s hs0
  set b := min r (δ / 3) with hb
  have hb0 : 0 < b := lt_min hr (by positivity)
  have hbδ : 3 * b ≤ δ := by linarith [min_le_right r (δ / 3)]
  obtain ⟨a, ha, q, hq, hq0, hq1, hqe⟩ := exists_profile_err hη0 hb0
  obtain ⟨J, d, φ, n1, n2, n3, n4, n5⟩ := hnet q hq0 hq1 fun v hv =>
    (profile_norm_le hq v hv).trans (min_le_left _ _)
  have hone : ∀ j, ∃ R : Ω → ℝ, j ∈ J → Bd P R (2 * err q) ∧ ∀ᵐ x ∂P, jump U w (γ₁ x) (γ₂ x) j = c →
      |(h₁ x - h₂ x) (testIncl D U (φ j)) - period k * c| ≤ M * (err q * E) + |R x| := fun j => by
    by_cases hj : j ∈ J
    · have hz : w j ∈ K := (n3 j hj).1 (mem_closedBall_self hr.le)
      obtain ⟨R, h1, h2⟩ := seed_test hO hS (H j) hG hδU hb0
        ((closedBall_subset_closedBall hbδ).trans (closedBall_subset_cthickening hz δ)) ha hq hq1
        (testIncl D U (φ j)) (fun v => by rw [coe_testIncl hDU, (n3 j hj).2]) c
      exact ⟨R, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose R hR using hone
  set ρ : Test D := f - ∑ j ∈ J, d j • φ j with hρ
  set g := testIncl D U ρ with hg
  have hge : ∀ v, g v = ρ v := fun v => congrFun (coe_testIncl hDU ρ) v
  have hgK : tsupport (g : ℂ → ℝ) ⊆ K := by rw [hg, coe_testIncl hDU]; exact n4
  have hgs : ∀ v, |g v| ≤ s := fun v => by rw [hge]; exact n5 v
  have hfg : testIncl D U f = g + ∑ j ∈ J, d j • testIncl D U (φ j) := by
    have : f = ρ + ∑ j ∈ J, d j • φ j := (sub_add_cancel _ _).symm
    conv_lhs => rw [this]
    rw [map_add, map_sum, hg]
    simp only [map_smul]
  refine ⟨fun x => (I * (M * (err q * E)) + ∑ j ∈ J, |d j| * |R j x|) + (|h₁ x g| + |h₂ x g|), ?_, ?_⟩
  · have b1 := Bd.const (P := P) (I * (M * (err q * E)))
      (mul_nonneg hI0 (mul_nonneg hM0 (mul_nonneg (err_nonneg q) hE0)))
    have b2 := Bd.sum (P := P) J (fun j => |d j|) (Y := fun j x => |R j x|) (ε := 2 * err q)
      (by linarith [err_nonneg q]) fun j hj => ((hR j) hj).1.abs
    have b3 := (hb₁ g hgK s hs0.le hgs).abs
    have b4 := (hb₂ g hgK s hs0.le hgs).abs
    have e1 : ∑ j ∈ J, |(|d j|)| * (2 * err q) ≤ I * (2 * err q) := by
      rw [← Finset.sum_mul]
      simp only [abs_abs]
      exact mul_le_mul_of_nonneg_right n1 (by linarith [err_nonneg q])
    refine ((b1.add (b2.mono e1) ?_ ?_).add (b3.add b4 (by positivity) (by positivity)) ?_ (by positivity)).mono ?_
    · exact mul_nonneg hI0 (mul_nonneg hM0 (mul_nonneg (err_nonneg q) hE0))
    · exact mul_nonneg hI0 (by linarith [err_nonneg q])
    · exact add_nonneg (mul_nonneg hI0 (mul_nonneg hM0 (mul_nonneg (err_nonneg q) hE0)))
        (mul_nonneg hI0 (by linarith [err_nonneg q]))
    · have e2 : I * (M * (err q * E)) ≤ I * M * E * η := by
        have : I * M * E * err q ≤ I * M * E * η := mul_le_mul_of_nonneg_left hqe (by positivity)
        linarith
      have e3 : I * (2 * err q) ≤ 2 * I * η := by
        have : 2 * I * err q ≤ 2 * I * η := mul_le_mul_of_nonneg_left hqe (by positivity)
        linarith
      linarith
  · have hall : ∀ᵐ x ∂P, ∀ j ∈ J, jump U w (γ₁ x) (γ₂ x) j = c →
        |(h₁ x - h₂ x) (testIncl D U (φ j)) - period k * c| ≤ M * (err q * E) + |R j x| :=
      (Finset.eventually_all J).2 fun j hj => ((hR j) hj).2
    filter_upwards [hall] with x hx hc
    set T := h₁ x - h₂ x with hT
    have hx' : ∀ j ∈ J, |T (testIncl D U (φ j)) - period k * c| ≤ M * (err q * E) + |R j x| := fun j hj =>
      hx j hj (hc j (hKD ((n3 j hj).1 (mem_closedBall_self hr.le))))
    have e1 : T (testIncl D U f) - period k * c * ∫ v, f v =
        T g + ∑ j ∈ J, d j * (T (testIncl D U (φ j)) - period k * c) := by
      rw [hfg, map_add, map_sum, ← n2]
      simp only [map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have e2 : |T g| ≤ |h₁ x g| + |h₂ x g| := abs_sub (h₁ x g) (h₂ x g)
    have e3 : |∑ j ∈ J, d j * (T (testIncl D U (φ j)) - period k * c)| ≤
        I * (M * (err q * E)) + ∑ j ∈ J, |d j| * |R j x| := by
      calc _ ≤ ∑ j ∈ J, |d j| * (M * (err q * E) + |R j x|) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx' j hj) (abs_nonneg _))
        _ = (∑ j ∈ J, |d j|) * (M * (err q * E)) + ∑ j ∈ J, |d j| * |R j x| := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right n1 (mul_nonneg hM0 (mul_nonneg (err_nonneg q) hE0))
            linarith
    rw [e1]
    have := abs_add_le (T g) (∑ j ∈ J, d j * (T (testIncl D U (φ j)) - period k * c))
    linarith

/-- **The difference of the fields on one test.** -/
theorem disc_test (hO : OneSeed) (hS : SameIndex) (hDU : D ≤ U)
    (hh₁ : HasLawOn P h₁ (gffLaw U m)) (hh₂ : HasLawOn P h₂ (gffLaw U m))
    (H : ∀ j, SeedPair P U m k θ (w j) h₁ h₂ (fun x => γ₁ x j) fun x => γ₂ x j)
    (hd : points D ⊆ closure (range w)) (c : ℤ) (f : Test D) :
    ∀ᵐ x ∂P, (∀ j, w j ∈ points D → jump U w (γ₁ x) (γ₂ x) j = c) →
      (h₁ x - h₂ x) (testIncl D U f) = period k * c * ∫ v, f v := by
  choose Z hZ hx using fun n : ℕ => test_bound hO hS hDU hh₁ hh₂ H hd c f (ε := (1/2) ^ n) (by positivity)
  filter_upwards [ae_all_iff.2 hx, ae_tendsto_zero (fun n => (hZ n).1) fun n => (hZ n).2] with x x1 x2 x3
  have h := ge_of_tendsto' x2 fun n => x1 n x3
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))

end IGBlueprint.Lib.N31_3Fin
