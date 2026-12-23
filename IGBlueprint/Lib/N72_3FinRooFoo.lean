import IGBlueprint.Lib.N72_3FinRooNul
import IGBlueprint.Lib.N72_3FinRooRea

/-!
# Node 72.3, `RootStep`: `footStep`

`rf_null`: the path from the root is the reflection of a path with the force at the gap `2π`, so `foot_null` applies to its foot.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (AllGen cis_eq_exp)

/-- The path of the law is whole. -/
theorem ae_whole {K c μ w x : ℝ} (hK : 0 < K) (hc : -2 < c) (hx : x ∈ Icc 0 (2 * π)) : ∀ᵐ r ∂OneRadial K c μ w x, Whole r ∧ AllGen r.W := by
  filter_upwards [N20_1G.good (w := w) (μ := μ) hK hc hx, N23_1Fin.ae_allGen (w := w) (μ := μ) hK hc hx,
    (N20_1.n20_1_from_planeLaw K c μ hK hc (N20_0.exists_planeLaw hK hc)).1 w x hx] with r h1 hA h2
  exact ⟨whole_of hA h2.1 h1.1, hA⟩

/-- The contacts of the reflected path. -/
theorem ft_of_rf {r : Radial} (hA : AllGen r.W) {q : ℝ} (h : Rfo r q) : Ft (fun t => -r.W t) (-(2 * π) * (1 + q)) := by
  have hpi := Real.pi_pos
  have hA' : AllGen fun t => -r.W t := N66_2Fin.allGen_neg hA
  have hft : (fullTurn : ℂ) ≠ 0 := by unfold fullTurn; push_cast; simp [Real.pi_ne_zero]
  obtain ⟨hq, ⟨t, ht⟩, h1⟩ := h
  refine ⟨⟨by nlinarith [hq.2], by nlinarith [hq.1]⟩, ⟨t, ?_⟩, fun s y hy hyb => ?_⟩
  · have h2 : radialCoverTip r.W t = ((r.W 0 + 2 * π * q : ℝ) : ℂ) := by
      unfold cv at ht; rw [div_eq_iff hft] at ht; unfold fullTurn at ht; push_cast at ht ⊢; linear_combination ht
    have h3 := cover_neg hA t
    rw [h2, Complex.conj_ofReal, ← Complex.ofReal_neg] at h3
    rw [← radialCoverTip_exp hA'.cont (hA'.gen0 t), h3, ← cis_eq_exp]
    have := cis_turn (-(r.W 0 + 2 * π * q)) (-1)
    rw [← this]; congr 1; push_cast; ring
  · have h3 := cover_neg hA s
    rw [hy] at h3
    have h4 : radialCoverTip r.W s = ((r.W 0 - y : ℝ) : ℂ) := by
      have := congrArg (fun z => -conj z) h3
      simp only [Complex.conj_ofReal, map_neg, Complex.conj_conj, neg_neg] at this
      rw [← this]; push_cast; ring
    have h5 : cv r s = ((-y / (2 * π) : ℝ) : ℂ) := by
      unfold cv; rw [h4, div_eq_iff hft]; unfold fullTurn; push_cast
      field_simp; ring
    obtain ⟨h6, h7⟩ := h1 s _ h5
    have h8 := abs_lt.1 hyb
    have h2p : 0 < 2 * π := by linarith
    rw [le_div_iff₀ h2p] at h6
    refine ⟨fun hy0 => ?_, fun hy0 => by linarith⟩
    have h9 := h7 ⟨div_nonneg (by linarith) h2p.le, (div_le_one h2p).2 (by linarith)⟩
    rw [div_le_iff₀ h2p] at h9; linarith

/-- **The foot is not in a null set.** -/
theorem rf_null {K c μ w : ℝ} (hK : 4 < K) (h1 : crit K ≤ c) (h2 : c < avoid K) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ r ∂OneRadial K c μ w 0, ∀ q, Rfo r q → q ∉ N := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have h00 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
  let f : ℝ → ℝ := fun q => -(2 * π) * (1 + q)
  have hN' : volume (f '' N) = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (by fun_prop) hN
  have h3 : ∀ᵐ r ∂OneRadial K c μ w 0, ∀ x, Ft (fun t => -r.W t) x → x ∉ f '' N := by
    refine N56_1Fin.ae_reflect_gap (p := fun W _ => ∀ x, Ft W x → x ∉ f '' N) hK0 hc h00 ?_
    rw [sub_zero]
    filter_upwards [foot_null (μ := -μ) (w := -w) hK h1 h2 hN', ae_whole (μ := -μ) (w := -w) (x := fullTurn) hK0 hc ⟨by unfold fullTurn; positivity, le_rfl⟩]
      with r h3 h4 using h3 h4.1
  filter_upwards [h3, N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hc h00] with r h4 hA q hq hqN
  exact h4 _ (ft_of_rf hA hq) ⟨q, hqN, rfl⟩

/-- **Step 5.** -/
theorem footStep : FootStep := by
  intro K c μ hK h1 h2 h3
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have h00 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
  have e : radial K μ (.one 0 0 c) = OneRadial K c μ 0 0 := by unfold OneRadial; rw [add_zero]
  rw [e] at h3 ⊢
  have hw := ae_whole (μ := μ) (w := 0) hK0 hc h00
  obtain ⟨Q, hQ, h4⟩ := foot_meas (hw.mono fun r h => h.2)
  have h5 : ∀ᵐ r ∂OneRadial K c μ 0 0, ∀ Y Z V q, Root K (c = crit K) r Y Z q V → q = Q r := by
    filter_upwards [hw, h4] with r ⟨a1, a2⟩ a3 Y Z V q h
    exact a3 q (rf_of_root a1 a2 h)
  refine ⟨Q, hQ, Measure.AbsolutelyContinuous.mk fun N hNm hN => ?_, h5⟩
  rw [Measure.map_apply hQ hNm, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h3, h5, hw, rf_null (μ := μ) (w := 0) hK h1 h2 hN] with r ⟨Y, Z, V, q, h⟩ h6 ⟨a1, a2⟩ h7 h8
  exact h7 q (rf_of_root a1 a2 h) (by rw [h6 Y Z V q h]; exact h8)

end IGBlueprint.Lib.N72_3Fin.Roo
