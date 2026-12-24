import IGBlueprint.Lib.N62_1FinRdg
import IGBlueprint.Lib.N28_3BoundaryCutoffs

/-!
# A field with no more variance than the zero boundary field vanishes at the boundary

The boundary decay of the zero boundary GFF uses only the second moments of the field, and only as an upper bound.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Distributions Classical ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_3 LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The second moments of the field are at most those of the zero boundary GFF of the half plane. -/
def SqBelow (P : Measure Ω) (Y : Ω → HField) : Prop :=
  ∀ φ : HTest, (∫⁻ ω, ENNReal.ofReal (Y ω φ ^ 2) ∂P) ≤ ENNReal.ofReal (greenCov (points hWin) φ φ)

private theorem sq_int {Y : Ω → HField} (hm : Measurable Y) (hY : SqBelow P Y) (φ : HTest) :
    Integrable (fun ω => Y ω φ ^ 2) P := by
  have h1 : Measurable fun ω => Y ω φ := (N25_2.measurable_eval φ).comp hm
  refine ⟨(h1.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
  exact (hY φ).trans_lt ENNReal.ofReal_lt_top

private theorem sq_le {Y : Ω → HField} (hm : Measurable Y) (hY : SqBelow P Y) (φ : HTest) {c : ℝ}
    (hc : 0 ≤ c) (h : greenCov (points hWin) φ φ ≤ c) : (∫ ω, Y ω φ ^ 2 ∂P) ≤ c := by
  have h1 : ENNReal.ofReal (∫ ω, Y ω φ ^ 2 ∂P) ≤ ENNReal.ofReal c := by
    rw [ofReal_integral_eq_lintegral_ofReal (sq_int hm hY φ) (ae_of_all _ fun ω => sq_nonneg _)]
    exact (hY φ).trans (ENNReal.ofReal_le_ofReal h)
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h1

private theorem ae_vertical {Y : Ω → HField} (hm : Measurable Y) (hY : SqBelow P Y)
    {ψ η : ℝ → ℝ} (hψc : Continuous ψ) (hηc : Continuous η)
    (hψ : ∀ x, 0 ≤ ψ x) (hη : ∀ y, 0 ≤ η y)
    (hψmass : ∫ x, ψ x = 1) (hηmass : ∫ y, η y = 1)
    {M L : ℝ} (hM : ∀ x, ψ x ≤ M) (hL : 0 < L)
    (hηsupp : ∀ y, η y ≠ 0 → 0 < y ∧ y ≤ L)
    (ζ : HTest) (hζ : ∀ z, ζ z = ψ z.re * η z.im) :
    ∀ᵐ ω ∂P, Tendsto (fun n => negSobolevSq 2
      (transverseRescale ((2 : ℝ) ^ n) (by positivity) (Y ω)) ζ) atTop (𝓝 0) := by
  let d := fun n : ℕ => (2 : ℝ) ^ n
  let hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  let T := fun n ω => transverseRescale (d n) (hd n) (Y ω)
  have hT (n : ℕ) : Measurable (T n) := (measurable_transverseRescale _ _).comp hm
  have hM0 : 0 ≤ M := (hψ 0).trans (hM 0)
  let a := fun n : ℕ => ENNReal.ofReal (4 * π * L * M * ((1 / 2 : ℝ) ^ n))
  have ha : (∑' n, a n) ≠ ⊤ := by
    refine ENNReal.tsum_coe_ne_top_iff_summable_coe.2 ?_
    have hs : Summable (fun n : ℕ => 4 * π * L * M * ((1 / 2 : ℝ) ^ n)) :=
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
    simpa only [Real.coe_toNNReal', max_eq_left (by positivity : 0 ≤ 4 * π * L * M * ((1 / 2 : ℝ) ^ (_ : ℕ)))]
      using hs
  refine ae_negSobolev_zero_of_summable_fourier T hT ζ a ha ?_
  intro n ξ
  let A := verticalScale (d n) (hd n).ne'
  let hA : ∀ z, A z ∈ points hWin ↔ z ∈ points hWin := fun z => by
    change 0 < (verticalScale (d n) (hd n).ne' z).im ↔ 0 < z.im
    rw [verticalScale_im]
    exact mul_pos_iff_of_pos_left (hd n)
  let C := halfPlaneComp A hA
  let φc := d n • C (cosTest ζ ξ)
  let φs := d n • C (sinTest ζ ξ)
  have hTc (ω : Ω) : T n ω (cosTest ζ ξ) = Y ω φc := by
    change (d n) * Y ω (C (cosTest ζ ξ)) = Y ω (d n • C (cosTest ζ ξ))
    rw [map_smul, smul_eq_mul]
  have hTs (ω : Ω) : T n ω (sinTest ζ ξ) = Y ω φs := by
    change (d n) * Y ω (C (sinTest ζ ξ)) = Y ω (d n • C (sinTest ζ ξ))
    rw [map_smul, smul_eq_mul]
  have hv := transverse_fourier_variance hψc hηc hψ hη hψmass hηmass hM hL hηsupp ζ hζ (d n) (hd n) ξ
  have hv' : greenCov (points hWin) φc φc ≤ 2 * π * (L / (d n)) * M ∧
      greenCov (points hWin) φs φs ≤ 2 * π * (L / (d n)) * M := hv
  have hci := sq_int hm hY φc
  have hsi := sq_int hm hY φs
  simp_rw [fourierSq, hTc, hTs]
  have hi : Integrable (fun ω => Y ω φc ^ 2 + Y ω φs ^ 2) P := hci.add hsi
  have hadd : (∫ ω, Y ω φc ^ 2 + Y ω φs ^ 2 ∂P) = (∫ ω, Y ω φc ^ 2 ∂P) + (∫ ω, Y ω φs ^ 2 ∂P) :=
    integral_add hci hsi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity), hadd]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ 2 * π * (L / (d n)) * M := by
    have := hd n
    positivity
  have hdinv : (d n)⁻¹ = (1 / 2 : ℝ) ^ n := by
    dsimp [d]
    rw [← inv_pow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  calc _ ≤ 2 * π * (L / (d n)) * M + 2 * π * (L / (d n)) * M :=
        add_le_add (sq_le hm hY _ h0 hv'.1) (sq_le hm hY _ h0 hv'.2)
    _ = _ := by rw [div_eq_mul_inv, hdinv]; ring

/-- **Boundary decay.** Almost surely the field is good: its vertical rescalings go to zero. -/
theorem ae_good_of_sq_le {Y : Ω → HField} (hm : Measurable Y) (hY : SqBelow P Y) :
    ∀ᵐ ω ∂P, N62_1Fin.Good (Y ω) := by
  let R := fun m : ℕ => (m : ℝ) + 2
  let a := fun m => (R m)⁻¹
  have hR (m : ℕ) : 1 < R m := by dsimp [R]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have ha (m : ℕ) : 0 < a m := inv_pos.2 (by linarith [hR m])
  have haR (m : ℕ) : a m < R m := (inv_lt_one_of_one_lt₀ (hR m)).trans (hR m)
  choose ζ ψ η M L c hψc hηc hψ hη hψmass hηmass hM hL hηsupp hζ hc hflat using fun m =>
    exists_rectangle_product_cutoff (R m) (a m) (ha m) (haR m)
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, Tendsto (fun n => negSobolevSq 2
      (transverseRescale ((2 : ℝ) ^ n) (by positivity) (Y ω)) (ζ m)) atTop (𝓝 0) :=
    ae_all_iff.2 fun m => ae_vertical hm hY (hψc m) (hηc m) (hψ m) (hη m) (hψmass m) (hηmass m)
      (hM m) (hL m) (hηsupp m) (ζ m) (hζ m)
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
