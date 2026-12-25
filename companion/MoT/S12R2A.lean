import QuantumZipper.Proofs.Complex.JSLayerDecay
import QuantumZipper.Proofs.Complex.JSLayerShadowFinal
import MoT.S12R1Def

/-! # 12-R2, first part: a Hölder conformal map has summable shadows

The images of the segments from centre points to the centre points of the parents lie in the images of the
top boxes of the parents. Their square sums are bounded by the areas of the images of layers, and these
decay (`JS.layerDecay_of_holder`). -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Complex Filter Topology QuantumZipper QuantumZipper.JS
open scoped ENNReal

namespace MoT.S12R2

/-- The segment of level `n + 1` lies in the top box of level `n` of the parent. -/
theorem seg_sub {R : ℝ} (hR : 0 < R) (n j : ℕ) :
    S12R1.seg (-R) R (n + 1) j ⊆ topBox R n (j / 2) := by
  have hl : (R - -R) / 2 ^ n = dyLen R n := by unfold dyLen; ring
  have hl' : (R - -R) / 2 ^ (n + 1) = dyLen R n / 2 := by rw [← dyLen_succ]; unfold dyLen; ring
  have h0 := dyLen_pos hR n
  have hconv : Convex ℝ (topBox R n (j / 2)) :=
    ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)
  have hj : (j : ℝ) = 2 * ((j / 2 : ℕ) : ℝ) ∨ (j : ℝ) = 2 * ((j / 2 : ℕ) : ℝ) + 1 := by
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · left; rw [show 2 * m / 2 = m by omega]; push_cast; ring
    · right; rw [show (2 * m + 1) / 2 = m by omega]; push_cast; ring
  refine hconv.segment_subset ?_ ?_
  · rw [S12R1.cen, hl', topBox, dyI, mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im, mem_Icc]
    rcases hj with h | h <;> rw [h] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rw [Nat.add_sub_cancel, S12R1.cen, hl, topBox, dyI, mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem sum_half {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range (2 ^ (n + 1)), g (j / 2) = 2 • ∑ j ∈ Finset.range (2 ^ n), g j := by
  rw [pow_succ]
  generalize 2 ^ n = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * 2 = m * 2 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, show m * 2 / 2 = m by omega, show (m * 2 + 1) / 2 = m by omega, smul_add,
      two_nsmul (g m), add_assoc]

/-- **Decay for a chart over `[-R, R]`.** -/
theorem decay_sym {R : ℝ} {F : ℂ → ℂ} (hF : IsChart ∅ R F)
    (hH : IsHolderOn F (Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R))) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ Finset.range (2 ^ n), Metric.diam (F '' S12R1.seg (-R) R n j) ^ 2 ≤
        C * (2 : ℝ) ^ (-(δ * n)) := by
  obtain ⟨C, η, hC0, hη, hdecay⟩ := (layerDecay_of_holder hF hH).exists_nonneg
  have hR := hF.pos
  set A : ℝ := C * (5 / 4) ^ η * (2 * R) ^ η with hA
  have hA0 : 0 ≤ A := by positivity
  set q : ℝ := (1 / 2 : ℝ) ^ η with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) η
  set D : ℝ := 2 * (20 / Real.pi * (2 * A)) with hD
  have hsmall : ∀ᶠ n : ℕ in atTop, 5 * dyLen R n / 4 ≤ 1 := by
    have h : Tendsto (fun n => 5 * dyLen R n / 4) atTop (𝓝 (5 * 0 / 4)) :=
      ((tendsto_dyLen R).const_mul 5).div_const 4
    exact h.eventually (ge_mem_nhds (by norm_num))
  have hstep : ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ Finset.range (2 ^ (n + 1)), Metric.diam (F '' S12R1.seg (-R) R (n + 1) j) ^ 2 ≤
        D * q ^ n := by
    filter_upwards [hsmall] with n hn
    have hlay := volume_image_layer_le hC0 hη hdecay hR.le (dyLen_pos hR n) hn
    have h1 : ∑ j ∈ Finset.range (2 ^ (n + 1)),
        Metric.ediam (F '' S12R1.seg (-R) R (n + 1) j) ^ 2 ≤ ENNReal.ofReal (D * q ^ n) := by
      calc ∑ j ∈ Finset.range (2 ^ (n + 1)), Metric.ediam (F '' S12R1.seg (-R) R (n + 1) j) ^ 2
          ≤ ∑ j ∈ Finset.range (2 ^ (n + 1)), Metric.ediam (F '' topBox R n (j / 2)) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left' (Metric.ediam_mono (image_mono (seg_sub hR n j))) 2
        _ = 2 * ∑ j ∈ Finset.range (2 ^ n), Metric.ediam (F '' topBox R n j) ^ 2 := by
            rw [sum_half (fun i => Metric.ediam (F '' topBox R n i) ^ 2) n, nsmul_eq_mul]; norm_num
        _ ≤ 2 * ∑ j ∈ Finset.range (2 ^ n), ENNReal.ofReal (20 / Real.pi) * volume (F '' bigBox R n j) := by
            gcongr with j _
            exact ediam_image_topBox_sq_le hF n j
        _ ≤ 2 * (ENNReal.ofReal (20 / Real.pi) * (2 * (ENNReal.ofReal A * ENNReal.ofReal q ^ n))) := by
            rw [← Finset.mul_sum]
            gcongr
            refine (sum_volume_image_bigBox_le_layer hF n).trans ?_
            gcongr
            exact (measure_mono (image_mono (layerOpen_subset_layer R _))).trans hlay
        _ = ENNReal.ofReal (D * q ^ n) := by
            have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
            rw [← ENNReal.ofReal_pow hq0.le, h2, ← ENNReal.ofReal_mul hA0,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            rw [hD]; ring
    have hfin : ∀ j ∈ Finset.range (2 ^ (n + 1)),
        Metric.ediam (F '' S12R1.seg (-R) R (n + 1) j) ^ 2 ≠ ⊤ := fun j hj =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((Finset.single_le_sum (f := fun j => Metric.ediam (F '' S12R1.seg (-R) R (n + 1) j) ^ 2)
          (fun _ _ => zero_le) hj).trans h1)
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_sum hfin, ENNReal.toReal_ofReal (by positivity)] at h3
    simpa only [ENNReal.toReal_pow, Metric.diam] using h3
  refine ⟨D * 2 ^ η, η, hη, ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hstep
  refine eventually_atTop.2 ⟨n₀ + 1, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine (hn₀ n (by omega)).trans (le_of_eq ?_)
  have h2 : q ^ n = 2 ^ (-(η * n)) := by
    rw [hq, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [h2, mul_assoc D, ← Real.rpow_add (by norm_num)]
  congr 2
  push_cast; ring

/-- **Decay over `[a, b]`** for a map which is continuous on the closed half-plane, conformal on `ℍ` and
Hölder on bounded boxes. -/
theorem decay_box {F : ℂ → ℂ} (hc : ContinuousOn F Hbar) (hd : DifferentiableOn ℂ F H) (hi : InjOn F H)
    (hH : ∀ R : ℝ, 0 < R → IsHolderOn F (Icc (-R) R ×ℂ Icc 0 R)) {a b : ℝ} (hab : a < b) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ Finset.range (2 ^ n), Metric.diam (F '' S12R1.seg a b n j) ^ 2 ≤
        C * (2 : ℝ) ^ (-(δ * n)) := by
  set m : ℝ := (a + b) / 2 with hm
  set R : ℝ := (b - a) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  set G : ℂ → ℂ := fun z => F (z + m) with hG
  have him : ∀ z : ℂ, (z + m).im = z.im := fun z => by simp
  have hre : ∀ z : ℂ, (z + m).re = z.re + m := fun z => by simp
  have hmH : MapsTo (fun z : ℂ => z + m) H H := fun z hz => by
    show 0 < (z + m).im
    rw [him]; exact hz
  have hchart : IsChart ∅ R G := by
    refine ⟨hR0, ?_, ?_, ?_, fun _ _ => notMem_empty _⟩
    · refine hc.comp (by fun_prop) fun z hz => ?_
      show 0 ≤ (z + m).im
      rw [him]; exact hz.2.1
    · exact hd.comp (by fun_prop) hmH
    · intro z hz w hw h
      exact add_right_cancel (hi (hmH hz) (hmH hw) h)
  have hhol : IsHolderOn G (Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R)) := by
    set S : ℝ := 4 * R + |m| with hS
    have hS0 : 0 < S := by positivity
    obtain ⟨α, C, hα, h⟩ := hH S hS0
    have hin : ∀ z ∈ Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R), z + m ∈ Icc (-S) S ×ℂ Icc 0 S := by
      intro z hz
      rw [mem_reProdIm] at hz ⊢
      rw [him, hre]
      have h1 := neg_abs_le m
      have h2 := le_abs_self m
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2.1, by linarith [hz.2.2, abs_nonneg m]⟩
    refine ⟨α, C, hα, fun z hz w hw => ?_⟩
    simpa [hG] using h _ (hin z hz) _ (hin w hw)
  obtain ⟨C, δ, hδ, h⟩ := decay_sym hchart hhol
  refine ⟨C, δ, hδ, h.mono fun n hn => ?_⟩
  have hcen : ∀ n j, S12R1.cen a b n j = S12R1.cen (-R) R n j + m := by
    intro n j
    have h1 : R - -R = b - a := by rw [hR]; ring
    have h2 : a = -R + m := by rw [hR, hm]; ring
    rw [S12R1.cen, S12R1.cen, h1]
    nth_rw 1 [h2]
    push_cast; ring
  have hseg : ∀ j, F '' S12R1.seg a b n j = G '' S12R1.seg (-R) R n j := by
    intro j
    rw [S12R1.seg, S12R1.seg, hcen, hcen, hG, ← image_image F (fun z : ℂ => z + m)]
    congr 1
    have := segment_translate_image ℝ (m : ℂ) (S12R1.cen (-R) R n j) (S12R1.cen (-R) R (n - 1) (j / 2))
    simp only [add_comm (m : ℂ)] at this
    exact this.symm
  simpa only [hseg] using hn

end MoT.S12R2
