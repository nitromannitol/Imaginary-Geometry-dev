import IGBlueprint.Lib.N20_1Forward
import IGBlueprint.Lib.N35_3FinDetClr
import IGBlueprint.Lib.N20_2ColD
import IGBlueprint.Lib.N49_1FinAcf
import IGBlueprint.Lib.N21_1DiskLog

/-!
# Node 79.1, `KernelStep`: the radial map near an arc which has not been swallowed

`g = radialMap W s` satisfies `‖z‖ ≤ ‖g z‖ < 1`. So by the lemma of Schwarz and Pick the derivative is at most 2 near an arc of the circle whose neighbourhood in the disc lies in
the domain (`deriv_le_two`). The bound does not depend on the time: `g` is Lipschitz with the constant 2 there (`lip`), and has a limit on the circle at every point of the arc (`exists_lim`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N79_1Fok

open IGBlueprint IGBlueprint.Lib

theorem mobius_lt {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ < 1) : 1 - conj a * u ≠ 0 ∧ ‖(u - a) / (1 - conj a * u)‖ < 1 := by
  have h0 : ‖conj a * u‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)).trans_lt (by linarith)
  have h1 : 1 - conj a * u ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at h0; exact lt_irrefl _ h0
  refine ⟨h1, ?_⟩
  rw [norm_div, div_lt_one (norm_pos_iff.2 h1)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have e : ‖1 - conj a * u‖ ^ 2 - ‖u - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have h2 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) := mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg u])
  linarith

/-- **Schwarz and Pick** on a disc of radius `ρ`. -/
theorem deriv_pick {g : ℂ → ℂ} {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ g (ball z ρ)) (hm : MapsTo g (ball z ρ) D) :
    ‖deriv g z‖ ≤ (1 - ‖g z‖ ^ 2) / ρ := by
  have hz : z ∈ ball z ρ := mem_ball_self hρ
  have hn : ∀ x ∈ ball z ρ, ‖g x‖ < 1 := fun x hx => mem_ball_zero_iff.1 (hm hx)
  set a := g z with ha
  have ha1 : ‖a‖ < 1 := hn z hz
  let f : ℂ → ℂ := fun x => (g x - a) / (1 - conj a * g x)
  have hf : DifferentiableOn ℂ f (ball z ρ) := (hd.sub_const _).div ((differentiableOn_const _).sub (hd.const_mul _)) fun x hx => (mobius_lt ha1 (hn x hx)).1
  have hfz : f z = 0 := by show (g z - a) / _ = 0; rw [← ha, sub_self, zero_div]
  have hfm : MapsTo f (ball z ρ) (closedBall (f z) 1) := fun x hx => by
    rw [hfz, mem_closedBall_zero_iff]; exact (mobius_lt ha1 (hn x hx)).2.le
  have h1 := Complex.norm_deriv_le_div_of_mapsTo_ball hf hfm hρ
  have hg : HasDerivAt g (deriv g z) z := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h2 := (hg.sub_const a).div ((hg.const_mul (conj a)).const_sub 1) (mobius_lt ha1 ha1).1
  have e1 : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hq : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h3 : deriv f z = deriv g z / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    refine h2.deriv.trans ?_
    have hq' : (1 : ℂ) - conj a * a ≠ 0 := (mobius_lt ha1 ha1).1
    rw [← ha, sub_self, zero_mul, sub_zero, show ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - conj a * a by rw [e1]; push_cast; ring]
    field_simp
  rw [h3, norm_div, Complex.norm_real, Real.norm_of_nonneg hq.le, div_le_iff₀ hq] at h1
  calc _ ≤ _ := h1
    _ = _ := by ring

variable {W : Angle} {s : ℝ≥0}

theorem contW (hW : Continuous W) (s : ℝ≥0) : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (s : ℝ)) := (hW.comp continuous_real_toNNReal).continuousOn

theorem diff_map (hW : Continuous W) : DifferentiableOn ℂ (radialMap W s) (radialDomain W s) :=
  fun _ hz => (N21_1Pair.radialMap_deriv_inverse (contW hW _) hz).differentiableAt.differentiableWithinAt

theorem norm_ge {z : ℂ} (hz : z ∈ radialDomain W s) : ‖z‖ ≤ ‖radialMap W s z‖ := by
  have h := N35_3.norm_radialMap_mono35 hz (show (0 : ℝ≥0) ≤ s from bot_le) le_rfl
  rwa [N35_3.radialMap_time_zero35 (RadSew.radialDomain_subset_D hz)] at h

/-- **The derivative is at most 2**, at every time, near an arc which has not been swallowed. -/
theorem deriv_le_two (hW : Continuous W) {z : ℂ} (hz : z ∈ D) (hB : ball z (1 - ‖z‖) ⊆ radialDomain W s) : ‖deriv (radialMap W s) z‖ ≤ 2 := by
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hρ : 0 < 1 - ‖z‖ := by linarith
  have h2 := deriv_pick hρ ((diff_map hW).mono hB) fun x hx => radialMap_mem (hB hx)
  have hz' := hB (mem_ball_self hρ)
  have h3 := norm_ge hz'
  have h4 : ‖radialMap W s z‖ < 1 := mem_ball_zero_iff.1 (radialMap_mem hz')
  refine h2.trans ?_
  rw [div_le_iff₀ hρ]
  nlinarith [norm_nonneg (radialMap W s z)]

variable {c : ℂ} {δ : ℝ}

theorem ball_in (hc : ‖c‖ = 1) {z : ℂ} (hz : z ∈ ball c (δ / 2)) : ball z (1 - ‖z‖) ⊆ ball c δ ∩ D := by
  rw [mem_ball, dist_eq_norm] at hz
  have h1 : 1 - ‖z‖ ≤ ‖z - c‖ := by
    have := norm_sub_norm_le c z
    rw [hc, norm_sub_rev] at this; exact this
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    calc ‖x - c‖ = ‖(x - z) + (z - c)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < δ := by linarith
  · refine mem_ball_zero_iff.2 ?_
    calc ‖x‖ = ‖(x - z) + z‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < 1 := by linarith

/-- **`g` is Lipschitz near the arc**, with a constant which does not depend on the time. -/
theorem lip (hW : Continuous W) (hc : ‖c‖ = 1) (hB : ball c δ ∩ D ⊆ radialDomain W s) {z z' : ℂ}
    (hz : z ∈ ball c (δ / 2) ∩ D) (hz' : z' ∈ ball c (δ / 2) ∩ D) : ‖radialMap W s z - radialMap W s z'‖ ≤ 2 * ‖z - z'‖ := by
  have hin : ∀ x ∈ ball c (δ / 2) ∩ D, ball x (1 - ‖x‖) ⊆ radialDomain W s := fun x hx => (ball_in hc hx.1).trans hB
  have hx : ∀ x ∈ ball c (δ / 2) ∩ D, DifferentiableAt ℂ (radialMap W s) x := fun x hx =>
    ((diff_map hW).mono (hin x hx)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith [mem_ball_zero_iff.1 hx.2])))
  exact Convex.norm_image_sub_le_of_norm_deriv_le hx (fun x hx => deriv_le_two hW hx.2 (hin x hx)) ((convex_ball _ _).inter (convex_ball _ _)) hz' hz

theorem neBot_circle (hc : ‖c‖ = 1) : (𝓝[D] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N20_2.mem_closure_D hc)

theorem near_mem {r : ℝ} (hr : 0 < r) : ball c r ∩ D ∈ 𝓝[D] c := inter_comm D (ball c r) ▸ inter_mem_nhdsWithin D (ball_mem_nhds c hr)

/-- **The limit on the circle**. -/
theorem exists_lim (hW : Continuous W) (hc : ‖c‖ = 1) (hδ : 0 < δ) (hB : ball c δ ∩ D ⊆ radialDomain W s) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ Tendsto (radialMap W s) (𝓝[D] c) (𝓝 l) := by
  have := neBot_circle hc
  have hC : Cauchy (map (radialMap W s) (𝓝[D] c)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    have hr : 0 < min (δ / 2) (ε / 4) := lt_min (half_pos hδ) (by linarith)
    refine ⟨radialMap W s '' (ball c (min (δ / 2) (ε / 4)) ∩ D), image_mem_map (near_mem hr), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx' := (mem_ball.1 hx.1).trans_le (min_le_right _ _)
    have hy' := (mem_ball.1 hy.1).trans_le (min_le_right _ _)
    rw [dist_eq_norm]
    refine (lip hW hc hB ⟨(mem_ball.1 hx.1).trans_le (min_le_left _ _), hx.2⟩ ⟨(mem_ball.1 hy.1).trans_le (min_le_left _ _), hy.2⟩).trans_lt ?_
    rw [← dist_eq_norm]
    have := dist_triangle_right x y c
    linarith
  obtain ⟨l, hl⟩ := CompleteSpace.complete hC
  have hl' : Tendsto (radialMap W s) (𝓝[D] c) (𝓝 l) := hl
  refine ⟨l, le_antisymm ?_ ?_, hl'⟩
  · refine le_of_tendsto hl'.norm ?_
    filter_upwards [near_mem (c := c) hδ] with z hz
    exact (mem_ball_zero_iff.1 (radialMap_mem (hB hz))).le
  · have h1 : Tendsto (fun z : ℂ => ‖z‖) (𝓝[D] c) (𝓝 1) := by
      rw [← hc]; exact (continuous_norm.tendsto c).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 hl'.norm ?_
    filter_upwards [near_mem (c := c) hδ] with z hz
    exact norm_ge (hB hz)

end IGBlueprint.Lib.N79_1Fok
