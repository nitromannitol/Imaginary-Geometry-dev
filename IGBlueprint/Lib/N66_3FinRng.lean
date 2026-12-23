import IGBlueprint.Lib.N66_3FinArc
import IGBlueprint.Lib.N34_5FinDskId

/-!
# Node 66.3: the range of the angle along an arc which contains no mark

`arc_range`: let the angle `θ` of `G` be strictly increasing on `(L, R)`, let `G W = cis ω` with `W ∈ [L, R]`, and let `G` avoid the marks `cis (v i)`,
`v i ∈ (ω, ω + 2π)`, on `(L, R)`. Then, up to one number of turns, `θ` is in `(v i - 2π, ω)` on the left of `W` and in `(ω, v i)` on the right.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib

theorem cis_turns (x : ℝ) (n : ℤ) : cis (x + n * (2 * π)) = cis x := N34_5FinDsk.cis_turn x n

theorem cis_eq_iff {x y : ℝ} (h : cis x = cis y) : ∃ n : ℤ, x = y + n * (2 * π) := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero,
    Complex.intCast_re, Complex.intCast_im, zero_mul] at h1
  simpa using h1

theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I x

variable {G : ℂ → ℂ}

/-- **The angle near the driver.** -/
theorem angle_near {L R W ω : ℝ} {θ : ℝ → ℝ} (hc : ContinuousOn G {z | 0 ≤ z.im}) (hθ : ContinuousOn θ (Ioo L R)) (hG : ∀ y ∈ Ioo L R, G y = cis (θ y))
    (hWω : G W = cis ω) : ∃ m : ℤ, Tendsto θ (𝓝[Ioo L R] W) (𝓝 (ω + m * (2 * π))) := by
  have hne : cis ω ≠ 0 := by rw [← norm_ne_zero_iff, cis_norm]; exact one_ne_zero
  have hcr : ContinuousOn (fun y : ℝ => G y / cis ω) univ := fun y _ =>
    ((hc (y : ℂ) (by simp)).comp (f := fun y : ℝ => (y : ℂ)) (s := univ) Complex.continuous_ofReal.continuousWithinAt (fun _ _ => by simp)).div_const _
  have hcr := continuousOn_univ.1 hcr
  have h1 : G W / cis ω = 1 := by rw [hWω, div_self hne]
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (hcr.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (show G W / cis ω ∈ Complex.slitPlane by rw [h1]; simp)))
  have hac : ContinuousOn (fun y : ℝ => ω + (G y / cis ω).arg) (ball W δ) := fun y hy =>
    (continuousAt_const.add ((Complex.continuousAt_arg (h2 hy)).comp (f := fun y : ℝ => G y / cis ω) hcr.continuousAt)).continuousWithinAt
  have harg : ∀ y ∈ Ioo L R ∩ ball W δ, ArgOf (ω + (G y / cis ω).arg) (G y) := fun y hy => by
    have a1 : ArgOf (G y / cis ω).arg (G y / cis ω) := N27_3Fin.argOf_arg (Complex.slitPlane_ne_zero (h2 hy.2))
    have a2 := N27_3Fin.argOf_mul (z := cis ω) (x := ω) ⟨hne, by rw [cis_norm]; simp⟩ a1
    rwa [mul_div_cancel₀ _ hne] at a2
  have harg' : ∀ y ∈ Ioo L R ∩ ball W δ, ArgOf (θ y) (G y) := fun y hy => by
    rw [hG y hy.1]; exact ⟨by rw [← norm_ne_zero_iff, cis_norm]; exact one_ne_zero, by rw [cis_norm]; simp⟩
  obtain ⟨m, hm⟩ := N29_7Fin.arg_const ((convex_Ioo L R).inter (convex_ball W δ)).isPreconnected (hθ.mono inter_subset_left) (hac.mono inter_subset_right) harg' harg
  refine ⟨m, ?_⟩
  have h3 : Tendsto (fun y : ℝ => ω + (G y / cis ω).arg + m * (2 * π)) (𝓝[Ioo L R] W) (𝓝 (ω + m * (2 * π))) := by
    have a1 := ((hac.continuousAt (ball_mem_nhds W hδ)).add_const (m * (2 * π))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo L R))
    rwa [h1, Complex.arg_one, add_zero] at a1
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds W hδ)] with y hy hy' using (hm y ⟨hy, hy'⟩).symm

/-- **The range of the angle.** -/
theorem arc_range {ι : Type*} {v : ι → ℝ} {L R W ω : ℝ} {θ : ℝ → ℝ} (hc : ContinuousOn G {z | 0 ≤ z.im}) (hθ : ContinuousOn θ (Ioo L R))
    (hm : StrictMonoOn θ (Ioo L R)) (hG : ∀ y ∈ Ioo L R, G y = cis (θ y)) (hW : W ∈ Icc L R) (hWω : G W = cis ω)
    (hv : ∀ i, v i ∈ Ioo ω (ω + 2 * π)) (hn : ∀ i, ∀ y ∈ Ioo L R, G y ≠ cis (v i)) :
    ∃ m : ℤ, ∀ y ∈ Ioo L R, (y < W → θ y - m * (2 * π) < ω ∧ ∀ i, v i < θ y - m * (2 * π) + 2 * π) ∧
      (W < y → ω < θ y - m * (2 * π) ∧ ∀ i, θ y - m * (2 * π) < v i) := by
  obtain ⟨m, hl⟩ := angle_near hc hθ hG hWω
  refine ⟨m, fun y hy => ⟨fun hyW => ?_, fun hyW => ?_⟩⟩
  · -- left of the driver
    have hF : 𝓝[Ioo y W] W ≤ 𝓝[Ioo L R] W := nhdsWithin_mono _ fun t ht => ⟨hy.1.trans ht.1, ht.2.trans_le hW.2⟩
    have hNB : (𝓝[Ioo y W] W).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hyW]; infer_instance
    have hl' := hl.mono_left hF
    have key : θ y < ω + m * (2 * π) := by
      have hq : (y + W) / 2 ∈ Ioo L R := ⟨by linarith [hy.1], by linarith [hW.2]⟩
      have a1 : θ y < θ ((y + W) / 2) := hm hy hq (by linarith)
      refine a1.trans_le (ge_of_tendsto hl' ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (y + W) / 2 < W by linarith))] with t ht ht'
      exact (hm hq ⟨hy.1.trans ht.1, ht.2.trans_le hW.2⟩ ht').le
    refine ⟨by linarith, fun i => ?_⟩
    by_contra! hcon
    obtain ⟨t, ht, ht'⟩ := (((hl'.eventually (lt_mem_nhds (show v i - 2 * π + m * (2 * π) < ω + m * (2 * π) by linarith [(hv i).2])))).and self_mem_nhdsWithin).exists
    have htI : t ∈ Ioo L R := ⟨hy.1.trans ht'.1, ht'.2.trans_le hW.2⟩
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc ht'.1.le (hθ.mono fun x hx => ⟨hy.1.trans_le hx.1, hx.2.trans_lt htI.2⟩)
      (show v i - 2 * π + m * (2 * π) ∈ Icc (θ y) (θ t) from ⟨by linarith, ht.le⟩)
    refine hn i x ⟨hy.1.trans_le hx.1, hx.2.trans_lt htI.2⟩ ?_
    rw [hG x ⟨hy.1.trans_le hx.1, hx.2.trans_lt htI.2⟩, hx']
    have := cis_turns (v i) (m - 1)
    rw [← this]; congr 1; push_cast; ring
  · have hF : 𝓝[Ioo W y] W ≤ 𝓝[Ioo L R] W := nhdsWithin_mono _ fun t ht => ⟨hW.1.trans_lt ht.1, ht.2.trans hy.2⟩
    have hNB : (𝓝[Ioo W y] W).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hyW]; infer_instance
    have hl' := hl.mono_left hF
    have key : ω + m * (2 * π) < θ y := by
      have hq : (y + W) / 2 ∈ Ioo L R := ⟨by linarith [hW.1], by linarith [hy.2]⟩
      have a1 : θ ((y + W) / 2) < θ y := hm hq hy (by linarith)
      refine (le_of_tendsto hl' ?_).trans_lt a1
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show W < (y + W) / 2 by linarith))] with t ht ht'
      exact (hm ⟨hW.1.trans_lt ht.1, ht.2.trans hy.2⟩ hq ht').le
    refine ⟨by linarith, fun i => ?_⟩
    by_contra! hcon
    obtain ⟨t, ht, ht'⟩ := (((hl'.eventually (gt_mem_nhds (show ω + m * (2 * π) < v i + m * (2 * π) by linarith [(hv i).1])))).and self_mem_nhdsWithin).exists
    have htI : t ∈ Ioo L R := ⟨hW.1.trans_lt ht'.1, ht'.2.trans hy.2⟩
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc ht'.2.le (hθ.mono fun x hx => ⟨htI.1.trans_le hx.1, hx.2.trans_lt hy.2⟩)
      (show v i + m * (2 * π) ∈ Icc (θ t) (θ y) from ⟨ht.le, by linarith⟩)
    refine hn i x ⟨htI.1.trans_le hx.1, hx.2.trans_lt hy.2⟩ ?_
    rw [hG x ⟨htI.1.trans_le hx.1, hx.2.trans_lt hy.2⟩, hx']
    exact cis_turns (v i) m

end IGBlueprint.Lib.N66_3Fin
