import IGBlueprint.Lib.N62_1FinRdg
import IGBlueprint.Lib.N28_3BoundaryCutoffs

/-!
# A field with small variance near the boundary vanishes there

The variance of a test of height at most `e` and size at most `T` is at most a constant times `T² e³`. This is what the
zero boundary field has, and it is all that the boundary decay needs.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Distributions Classical ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_3 LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Near the boundary the second moments are at most a constant times `T² e³`, for tests of height at most `e` and
size at most `T`. -/
def CubeDecay (P : Measure Ω) (Y : Ω → HField) : Prop :=
  ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ ∀ (φ : HTest) (T e : ℝ), 0 ≤ T → 0 < e → e ≤ e₀ →
    (∀ z, φ z ≠ 0 → z.im ≤ e) → (∀ z, |φ z| ≤ T) →
    (∫⁻ ω, ENNReal.ofReal (Y ω φ ^ 2) ∂P) ≤ ENNReal.ofReal (C * T ^ 2 * e ^ 3)

private theorem ae_vertical {Y : Ω → HField} (hm : Measurable Y) (hY : CubeDecay P Y) (ζ : HTest) {M L : ℝ}
    (hM : ∀ z, |ζ z| ≤ M) (hL : 0 < L) (hheight : ∀ z, ζ z ≠ 0 → z.im ≤ L) :
    ∀ᵐ ω ∂P, Tendsto (fun n => negSobolevSq 2
      (transverseRescale ((2 : ℝ) ^ n) (by positivity) (Y ω)) ζ) atTop (𝓝 0) := by
  obtain ⟨C, e₀, hC, he₀, hdec⟩ := hY
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (L / e₀) (one_lt_two : (1 : ℝ) < 2)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let d := fun n : ℕ => (2 : ℝ) ^ (n + n0)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  let T := fun n ω => transverseRescale (d n) (hd n) (Y ω)
  have hT (n : ℕ) : Measurable (T n) := (measurable_transverseRescale _ _).comp hm
  let K := 2 * (C * M ^ 2 * L ^ 3)
  have hK : 0 ≤ K := by positivity
  let a := fun n : ℕ => ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ n))
  have ha : (∑' n, a n) ≠ ⊤ := by
    have hs : Summable (fun n : ℕ => K * ((1 / 2 : ℝ) ^ n)) :=
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have key : ∀ᵐ ω ∂P, Tendsto (fun n => negSobolevSq 2 (T n ω) ζ) atTop (𝓝 0) := by
    refine ae_negSobolev_zero_of_summable_fourier T hT ζ a ha ?_
    intro n ξ
    let A := verticalScale (d n) (hd n).ne'
    let hA : ∀ z, A z ∈ points hWin ↔ z ∈ points hWin := fun z => by
      change 0 < (verticalScale (d n) (hd n).ne' z).im ↔ 0 < z.im
      rw [verticalScale_im]
      exact mul_pos_iff_of_pos_left (hd n)
    let Cm := halfPlaneComp A hA
    let φc := d n • Cm (cosTest ζ ξ)
    let φs := d n • Cm (sinTest ζ ξ)
    have hTc (ω : Ω) : T n ω (cosTest ζ ξ) = Y ω φc := by
      change (d n) * Y ω (Cm (cosTest ζ ξ)) = Y ω (d n • Cm (cosTest ζ ξ))
      rw [map_smul, smul_eq_mul]
    have hTs (ω : Ω) : T n ω (sinTest ζ ξ) = Y ω φs := by
      change (d n) * Y ω (Cm (sinTest ζ ξ)) = Y ω (d n • Cm (sinTest ζ ξ))
      rw [map_smul, smul_eq_mul]
    have hdn : L / d n ≤ e₀ := by
      rw [div_le_iff₀ (hd n)]
      have h1 : (2 : ℝ) ^ n0 ≤ d n := pow_le_pow_right₀ one_le_two (Nat.le_add_left _ _)
      rw [div_lt_iff₀ he₀] at hn0
      exact hn0.le.trans ((mul_le_mul_of_nonneg_right h1 he₀.le).trans_eq (mul_comm _ _))
    have hvar (φ : HTest) (t : ℂ → ℝ) (ht : ∀ z, |t z| ≤ 1) (hφ : ∀ z, φ z = d n * (ζ (A z) * t z)) :
        (∫⁻ ω, ENNReal.ofReal (Y ω φ ^ 2) ∂P) ≤ ENNReal.ofReal (C * (d n * M) ^ 2 * (L / d n) ^ 3) := by
      have := hd n
      refine hdec φ (d n * M) (L / d n) (by positivity) (by positivity) hdn (fun z hz => ?_) fun z => ?_
      · have h1 : ζ (A z) ≠ 0 := fun h0 => hz (by rw [hφ, h0, zero_mul, mul_zero])
        have h2 := hheight _ h1
        rw [verticalScale_im] at h2
        rw [le_div_iff₀ (hd n), mul_comm]
        exact h2
      · rw [hφ, abs_mul, abs_mul, abs_of_pos (hd n)]
        refine mul_le_mul_of_nonneg_left ?_ (hd n).le
        exact (mul_le_mul (hM _) (ht z) (abs_nonneg _) hM0).trans_eq (mul_one _)
    have hc := hvar φc (fun z => Real.cos (2 * π * inner ℝ (A z) ξ)) (fun z => Real.abs_cos_le_one _) fun z => by
      change d n * (cosTest ζ ξ) (A z) = _
      rw [cosTest_apply]
    have hs := hvar φs (fun z => Real.sin (2 * π * inner ℝ (A z) ξ)) (fun z => Real.abs_sin_le_one _) fun z => by
      change d n * (sinTest ζ ξ) (A z) = _
      rw [sinTest_apply]
    simp_rw [fourierSq, hTc, hTs]
    have hmc : Measurable fun ω => ENNReal.ofReal (Y ω φc ^ 2) :=
      (((N25_2.measurable_eval φc).comp hm).pow_const 2).ennreal_ofReal
    simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    rw [lintegral_add_left hmc]
    refine (add_le_add hc hs).trans ?_
    have := hd n
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : C * (d n * M) ^ 2 * (L / d n) ^ 3 + C * (d n * M) ^ 2 * (L / d n) ^ 3 = K * (d n)⁻¹ := by
      have h0 := (hd n).ne'
      dsimp only [K]
      field_simp
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [show (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow]]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _))
  filter_upwards [key] with ω hω
  exact (tendsto_add_atTop_iff_nat n0).1 hω

/-- **Boundary decay.** Almost surely the field is good: its vertical rescalings go to zero. -/
theorem ae_good_of_cubeDecay {Y : Ω → HField} (hm : Measurable Y) (hY : CubeDecay P Y) :
    ∀ᵐ ω ∂P, N62_1Fin.Good (Y ω) := by
  let R := fun m : ℕ => (m : ℝ) + 2
  let a := fun m => (R m)⁻¹
  have hR (m : ℕ) : 1 < R m := by dsimp [R]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have ha (m : ℕ) : 0 < a m := inv_pos.2 (by linarith [hR m])
  have haR (m : ℕ) : a m < R m := (inv_lt_one_of_one_lt₀ (hR m)).trans (hR m)
  choose ζ ψ η M L c hψc hηc hψ hη hψmass hηmass hM hL hηsupp hζ hc hflat using fun m =>
    exists_rectangle_product_cutoff (R m) (a m) (ha m) (haR m)
  have hbound (m : ℕ) : ∃ B : ℝ, ∀ z, |ζ m z| ≤ B := by
    obtain ⟨B, hB⟩ := (ζ m).hasCompactSupport.exists_bound_of_continuous (ζ m).continuous
    exact ⟨B, fun z => by rw [← Real.norm_eq_abs]; exact hB z⟩
  choose B hB using hbound
  have hheight (m : ℕ) (z : ℂ) (hz : ζ m z ≠ 0) : z.im ≤ L m := by
    rw [hζ m] at hz
    exact (hηsupp m _ (right_ne_zero_of_mul hz)).2
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, Tendsto (fun n => negSobolevSq 2
      (transverseRescale ((2 : ℝ) ^ n) (by positivity) (Y ω)) (ζ m)) atTop (𝓝 0) :=
    ae_all_iff.2 fun m => ae_vertical hm hY (ζ m) (hB m) (hL m) (hheight m)
  filter_upwards [hall] with ω hg
  intro f hs K hK hKH hS B hB hnorm φ
  have hnc : ∀ n, HasCompactSupport (f n) := fun n => hK.of_isClosed_subset isClosed_closure (hS n)
  have hbox : ∃ m : ℕ, ∀ z ∈ K, |z.re| ≤ R m ∧ a m ≤ z.im ∧ z.im ≤ R m := by
    by_cases hne : K.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
      have hzpos : 0 < z.im := hKH hz
      obtain ⟨D, hD⟩ := hK.isBounded.exists_norm_le
      obtain ⟨m, hm⟩ := exists_nat_gt (max D z.im⁻¹)
      refine ⟨m, fun w hw => ⟨?_, ?_, ?_⟩⟩
      · exact (Complex.abs_re_le_norm w).trans ((hD w hw).trans (by dsimp [R]; linarith [le_max_left D z.im⁻¹]))
      · have hdz : z.im⁻¹ ≤ R m := by dsimp [R]; linarith [le_max_right D z.im⁻¹]
        have h := inv_anti₀ (inv_pos.2 hzpos) hdz
        rw [inv_inv] at h
        exact h.trans (hmin hw)
      · exact (Complex.im_le_norm w).trans ((hD w hw).trans (by dsimp [R]; linarith [le_max_left D z.im⁻¹]))
    · exact ⟨0, fun w hw => (hne ⟨w, hw⟩).elim⟩
  obtain ⟨m, hm'⟩ := hbox
  have hEq (n : ℕ) : mulTest (ζ m) (hs n) = c m • φ n := by
    ext z
    change ζ m z * f n z = c m * f n z
    by_cases hz : z ∈ K
    · obtain ⟨h1, h2, h3⟩ := hm' z hz
      rw [hflat m z h1 h2 h3]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hS n h)), mul_zero, mul_zero]
  have h := all_bounded_profiles_zero (fun n => transverseRescale (2 ^ n : ℝ) (by positivity) (Y ω)) (ζ m)
    (hg m) f hs hnc B hB hnorm
  simp_rw [hEq, map_smul, smul_eq_mul] at h
  have h' := h.const_mul (c m)⁻¹
  simp only [mul_zero] at h'
  refine h'.congr fun n => ?_
  rw [← mul_assoc, inv_mul_cancel₀ (hc m).ne', one_mul]

end IGBlueprint.PrintedIV
