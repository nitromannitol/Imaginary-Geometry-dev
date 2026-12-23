import IGBlueprint.Lib.N80_3FinClkTwo
import IGBlueprint.Lib.N80_3FinClkOne

/-!
# Node 80.3: `ClockStep`

`short`: along one ray, if the capacity used is at most 2, the modulus falls by at least a fixed multiple of it. Compare the means, over a period, of the
exterior coordinate of the smaller hull read in the strip of the larger one: on the middle line, and close to the inner edge.
`clockStep : ClockStep`: longer times by `one_cut`, the gap by `gap_clause`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Clk

open N77_4Cht (openStrip Equiv' mean mean_le mean_nonneg mean_slope)
open Edg

local notation "per" => N77_4Cht.period

theorem fill_mono {I J : AnnularCut} {e : PlaneRay} (he : e.generated) (h1 : I.stub = e.prefixTo I.time) (h2 : J.stub = e.prefixTo J.time)
    (ht : I.time ≤ J.time) : I.fill ⊆ J.fill := by
  rw [fill_eq he h1, fill_eq he h2]
  exact compl_subset_compl.2 (N21_3.unboundedComp_anti (trace_mono e ht))

/-- The constant for short times. -/
def shortC : ℝ := edgeC + 14

theorem short {I J : AnnularCut} {e : PlaneRay} (hI : I.marked) (hJ : J.marked) (ho : I.outer = J.outer) (he : e.generated)
    (h1 : I.stub = e.prefixTo I.time) (h2 : J.stub = e.prefixTo J.time) (ht : I.time ≤ J.time) (hm8 : 8 * π ≤ J.modulus)
    (h2t : J.time - I.time ≤ 2) : (J.time - I.time) / 3 ≤ shortC * (I.modulus - J.modulus) := by
  have hπ := Real.pi_gt_three
  have h2π := Real.two_pi_pos
  have hE := one_le_edgeC
  have hJ1 : 1 ≤ J.modulus := by linarith
  have hK := fill_mono he h1 h2 ht
  have hI1 : 1 ≤ I.modulus := hJ1.trans (modulus_le hI hJ ho hK hJ1)
  obtain ⟨Ψ, hΨ, hΨs⟩ := inclusion hI hJ ho hK hJ1
  obtain ⟨A, hA, hAe⟩ := inner_uni hJ he h2 hJ1
  obtain ⟨B₀, hB₀, hBe⟩ := inner_uni hI he h1 hI1
  set Φ : ℂ → ℂ := fun w => (I.modulus : ℂ) - Ψ (J.modulus - w) with hΦ
  have hΦd : DifferentiableOn ℂ Φ (openStrip J.modulus) := (hΨ.dif.comp (by fun_prop) fun w hw => flip_mem hw).const_sub _
  have hΦe : ∀ w ∈ openStrip J.modulus, Φ (w + per) = Φ w + per := fun w hw => by
    have h3 := hΨ.equi (J.modulus - (w + per)) (by
      have := flip_mem (strip_add 1 hw); simpa using this)
    rw [show (J.modulus : ℂ) - (w + per) + per = J.modulus - w by ring] at h3
    show (I.modulus : ℂ) - Ψ (J.modulus - (w + per)) = I.modulus - Ψ (J.modulus - w) + per
    rw [h3]; ring
  set B : ℂ → ℂ := fun w => B₀ (Φ w) with hB
  have hBd : DifferentiableOn ℂ B (openStrip J.modulus) := hB₀.dif.comp hΦd fun w hw => (hΨs w hw).1
  have hBq : Equiv' B (openStrip J.modulus) := fun w hw => by
    show B₀ (Φ (w + per)) = B₀ (Φ w) + per
    rw [hΦe w hw, hB₀.equi _ (hΨs w hw).1]
  -- the two exterior coordinates of one point
  have eA : ∀ w ∈ openStrip J.modulus, ‖gq e J.time (Pl J w)‖ = Real.exp (-(A w).re) := fun w hw => by rw [← hAe w hw, norm_exp_neg]
  have eB : ∀ w ∈ openStrip J.modulus, ‖gq e I.time (Pl J w)‖ = Real.exp (-(B w).re) := fun w hw => by
    rw [← norm_exp_neg, hB]
    simp only
    rw [hBe _ (hΨs w hw).1]
    unfold Pl
    rw [(hΨs w hw).2]
  -- the means
  have hx : J.modulus / 2 ∈ Ioo 0 J.modulus := ⟨by linarith, by linarith⟩
  have hl := strip_line hx
  have mid : 2 * π * (J.modulus / 2 + (J.time - I.time) / 3) ≤ mean B (J.modulus / 2) := by
    have h3 : ∀ z : ℂ, z.re = J.modulus / 2 → (A z - B z).re ≤ -((J.time - I.time) / 3) := fun z hz => by
      have h4 := hA.mid hm8 hz
      have h5 := far_ratio he ht (Pl_ext hJ he h2 (hl z hz)) (by
        rw [eA z (hl z hz)]
        have h6 : Real.exp (-(A z).re) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
        have h7 := Real.exp_neg_one_lt_half
        linarith)
      rw [eA z (hl z hz), eB z (hl z hz), ← Real.exp_add, Real.exp_le_exp] at h5
      rw [sub_re]; linarith
    have h4 := mean_le (hA.dif.continuousOn.sub hBd.continuousOn) hl h3
    have h5 := mean_sub (N77_4Cht.col_cont hA.dif.continuousOn hl) (N77_4Cht.col_cont hBd.continuousOn hl)
    have h6 : mean (A - B) (J.modulus / 2) = mean (fun w => A w - B w) (J.modulus / 2) := rfl
    have h7 := h6 ▸ h4
    rw [h5, hA.mean_eq hJ1 hx] at h7
    linarith
  -- close to the inner edge
  have hC : 0 < shortC := by unfold shortC; linarith
  have near : ∀ x ∈ Ioo 0 (1 / (2 * edgeC)), mean B x ≤ 2 * π * (shortC * (x + (I.modulus - J.modulus))) := by
    intro x hx0
    have hE0 : 0 < edgeC := by linarith
    have hx1 : edgeC * x ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hx0.2.le hE0.le
      calc edgeC * x ≤ edgeC * (1 / (2 * edgeC)) := this
        _ = 1 / 2 := by field_simp
    have hx2 : x ≤ 1 / 2 := by nlinarith [hx0.1]
    have hxm : x ∈ Ioo 0 J.modulus := ⟨hx0.1, by linarith⟩
    have hl' := strip_line hxm
    have h3 : ∀ z : ℂ, z.re = x → (B z - shortC * Φ z).re ≤ 0 := fun z hz => by
      have hzS := hl' z hz
      have h4 := (hA.edge_lemma hJ1).2 z hzS (by rw [hz]; exact hx2)
      rw [hz] at h4
      have h5 := near_lower he ht (Pl_ext hJ he h2 hzS) (by
        rw [eA z hzS]
        have h6 : Real.exp (-(1 / 2)) ≤ Real.exp (-(A z).re) := Real.exp_le_exp.2 (by linarith)
        have h7 := Real.add_one_le_exp (-(1 / 2) : ℝ)
        linarith) h2t
      rw [eB z hzS, Real.exp_le_exp] at h5
      have h6 := (hΨs z hzS).1
      have h7 : 0 < (Φ z).re := h6.1
      have h8 : (B z).re ≤ shortC * (Φ z).re := by
        rcases le_total (Φ z).re (1 / 2) with h9 | h9
        · have h10 : (B z).re ≤ edgeC * (Φ z).re := (hB₀.edge_lemma hI1).2 (Φ z) h6 h9
          unfold shortC; nlinarith
        · unfold shortC; nlinarith
      rw [sub_re, re_ofReal_mul]; linarith
    have hBc := N77_4Cht.col_cont hBd.continuousOn hl'
    have hΦc := N77_4Cht.col_cont hΦd.continuousOn hl'
    have h4 := mean_le (hBd.continuousOn.sub (continuousOn_const.mul hΦd.continuousOn)) hl' h3
    have h5 := mean_sub (H := fun w => (shortC : ℂ) * Φ w) hBc (continuous_const.mul hΦc)
    have h7 : mean (fun w => B w - shortC * Φ w) x ≤ 2 * π * 0 := h4
    have h8 : mean (fun w => (shortC : ℂ) * Φ w) x = shortC * mean Φ x := by
      unfold N77_4Cht.mean
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => re_ofReal_mul _ _
    have h9 : mean Φ x = 2 * π * (x + (I.modulus - J.modulus)) := by
      have h10 := hΨ.mean_flip hJ1 hxm
      have h11 : mean (fun w => Φ w - ((I.modulus - J.modulus : ℝ) : ℂ)) x = mean Φ x - mean (fun _ => ((I.modulus - J.modulus : ℝ) : ℂ)) x :=
        mean_sub hΦc continuous_const
      have h12 : (fun w => Φ w - ((I.modulus - J.modulus : ℝ) : ℂ)) = fun w => (J.modulus : ℂ) - Ψ (J.modulus - w) := by
        funext w; rw [hΦ]; push_cast; ring
      have h13 : mean (fun _ => ((I.modulus - J.modulus : ℝ) : ℂ)) x = 2 * π * (I.modulus - J.modulus) := by
        unfold N77_4Cht.mean
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ofReal_re]
      rw [h12, h10, h13] at h11
      linarith
    rw [h5, h8, h9] at h7
    linarith
  -- the mean has slope one
  have fin : ∀ x ∈ Ioo 0 (1 / (2 * edgeC)), (J.time - I.time) / 3 ≤ shortC * (I.modulus - J.modulus) + shortC * x := by
    intro x hx0
    have h3 := near x hx0
    have hx2 : x ≤ J.modulus / 2 := by
      have : 1 / (2 * edgeC) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith [hx0.2]
    have h4 := mean_slope hBd hBq hx2 fun z hz => ⟨hx0.1.trans_le hz.1, by linarith [hz.2]⟩
    have h5 : 2 * π * ((J.time - I.time) / 3 + x) ≤ 2 * π * (shortC * (x + (I.modulus - J.modulus))) := by linarith
    have h6 := le_of_mul_le_mul_left h5 h2π
    linarith [hx0.1]
  have h3 : Tendsto (fun x : ℝ => shortC * (I.modulus - J.modulus) + shortC * x) (𝓝[>] 0) (𝓝 (shortC * (I.modulus - J.modulus) + shortC * 0)) :=
    ((by fun_prop : Continuous fun x : ℝ => shortC * (I.modulus - J.modulus) + shortC * x).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at h3
  refine ge_of_tendsto h3 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * edgeC) by positivity)] with x hx using fin x hx

/-- **`ClockStep`**, without any input. -/
theorem clockStep : ClockStep := by
  intro M hM
  obtain ⟨s₁, hs₁, hone⟩ := one_cut hM
  have hE := one_le_edgeC
  have hE0 : 0 < edgeC := by linarith
  have hC : 1 ≤ shortC := by unfold shortC; linarith
  have hπ := Real.pi_gt_three
  set c₀ := min edgeC⁻¹ (1 / (3 * shortC)) with hc
  have c0 : 0 < c₀ := lt_min (by positivity) (by positivity)
  have c1 : c₀ ≤ edgeC⁻¹ := min_le_left _ _
  have c2 : c₀ ≤ 1 / (3 * shortC) := min_le_right _ _
  have c3 : c₀ ≤ 1 / 2 := c2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  refine ⟨s₁, c₀, c0, fun I J e hI hJ hIM hJM he h1 h2 ht hs => ?_, fun J e x hJ hJM hs he h2 hr hf hx => ?_⟩
  · have ho : I.outer = J.outer := hIM.trans hJM.symm
    have hJ8 := hs₁.trans hs
    have hle := modulus_le hI hJ ho (fill_mono he h1 h2 ht.le) (by linarith)
    have a1 := abs_le.1 (hone I e hI hIM he h1 (hs.trans hle))
    have a2 := abs_le.1 (hone J e hJ hJM he h2 hs)
    refine ⟨?_, by linarith [a1.2, a2.1]⟩
    rcases le_total (J.time - I.time) 2 with h | h
    · have h3 := short hI hJ ho he h1 h2 ht.le hJ8 h
      have h4 := mul_le_mul_of_nonneg_right c2 (sub_nonneg.2 ht.le)
      refine h4.trans ?_
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    · have h4 := mul_le_mul_of_nonneg_right c3 (sub_nonneg.2 ht.le)
      linarith [a1.1, a2.2]
  · have h3 := gap_clause hJ he h2 (by linarith) hr hf hx
    exact ⟨(mul_le_mul_of_nonneg_right c1 hx.1.le).trans h3.1,
      (mul_le_mul_of_nonneg_right c1 (by linarith [hx.2])).trans h3.2⟩

end IGBlueprint.Lib.N80_3Fin.Clk
