import IGBlueprint.Lib.N52_1FinHeiA
import IGBlueprint.Lib.N27_5FinGap
import IGBlueprint.Lib.N27_1FinBkD
import IGBlueprint.Lib.N29_9FinSame

/-!
# Node 52.1: the branches of the secants at a contact of two ordered lines

Let `a` lie weakly below `b`, with a contact `a s = b t`, and let `F` straighten the projection of `a` at `s`. `chart_args`: the
branch of the incoming secants of `b`, read on the upper side of `F`, is the branch of the incoming secants of `a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {f g : ℝ → ℂ}

theorem contact_le_raw (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s t y u : ℝ} (h1 : f s = g t)
    (h2 : f y = g u) : s ≤ y ↔ t ≤ u := by
  obtain ⟨s', hs, rfl⟩ := N29_5Fin.exists_lt s
  obtain ⟨t', ht, rfl⟩ := N29_5Fin.exists_lt t
  obtain ⟨y', hy, rfl⟩ := N29_5Fin.exists_lt y
  obtain ⟨u', hu, rfl⟩ := N29_5Fin.exists_lt u
  rw [lt_strictMono.le_iff_le hs hy, lt_strictMono.le_iff_le ht hu]
  exact contact_le_iff hf hg hfg (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hy)
    (Ioo_subset_Icc_self hu) (by rw [lineArc_mid hs, lineArc_mid ht, h1]) (by rw [lineArc_mid hy, lineArc_mid hu, h2])

/-- An argument of a secant in the logarithmic plane, from an argument in the chart. -/
theorem chart_argOf {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (hL : PairLift univ F L) {z w : ℂ} (hz : F (Complex.exp z) = 0)
    (h : |(z - w).im| < π) (hne : w ≠ z) {x : ℝ} (hx : ArgOf x (-F (Complex.exp w))) :
    ArgOf (x - L (Complex.exp w) (Complex.exp z) - expTurn w z) (z - w) := by
  have h1 := N27_1Q5.argOf_expTurn h
  have h2 : N4_2.dd Complex.exp w z = (Complex.exp z - Complex.exp w) / (z - w) := by
    rw [N4_2.dd, ite_eq_right hne, ← neg_sub (Complex.exp z), ← neg_sub z, neg_div_neg_eq]
  rw [h2] at h1
  have h3 : Complex.exp w ≠ Complex.exp z := fun h' => h1.1 (by rw [h', sub_self, zero_div])
  have h4 := N29_7Fin.argOf_div (N29_7Fin.argOf_div hx (hL.2 _ (mem_univ _) _ (mem_univ _) h3).1) h1
  have e1 : z - w ≠ 0 := sub_ne_zero.2 hne.symm
  have e2 : Complex.exp z - Complex.exp w ≠ 0 := sub_ne_zero.2 h3.symm
  have e3 : F (Complex.exp w) ≠ 0 := neg_ne_zero.1 hx.1
  convert h4 using 1
  rw [hz, zero_sub]
  field_simp

/-- **The branches of the incoming secants of two ordered lines are equal.** -/
theorem chart_args {a : Passage} (ha : ProperLine a.pos) (hg : ProperLine g) (hB : Below a.pos g) {s t : ℝ}
    (hst : a.pos s = g t) {F : Flattening} (hF : F.straight (a.project 0) s) :
    ∀ᶠ r in 𝓝[<] s, ∀ᶠ u in 𝓝[<] t,
      logSecants univ g u t + expTurn (g u) (g t) + F.L (Complex.exp (g u)) (Complex.exp (g t)) -
          Flattening.halfArg .left (-F.F (Complex.exp (g u))) =
        logSecants univ a.pos r s + expTurn (a.pos r) (a.pos s) + F.L (Complex.exp (a.pos r)) (Complex.exp (a.pos s)) := by
  obtain ⟨W, hW, hside⟩ := N29_1.oriented_projected_sides ha hF
  obtain ⟨hL, hF0, N, hN, hmono, hreal⟩ := hF
  have epos : ∀ y, (a.project 0).pos y = Complex.exp (a.pos y) := fun y => add_zero _
  simp only [epos, add_zero] at hF0 hmono hreal hside
  set z := a.pos s with hz
  rw [← hst]
  -- a neighbourhood of the contact
  have hsN : s ∈ N := mem_of_mem_nhds hN
  obtain ⟨O₁, hO₁, hO₁N⟩ : ∃ O ∈ 𝓝 z, ∀ y, a.pos y ∈ O → y ∈ N := by
    rw [(N29_9Fin.line_embedding ha).isInducing.nhds_eq_comap s] at hN
    obtain ⟨O, hO, h⟩ := hN
    exact ⟨O, hO, fun y hy => h hy⟩
  set O := O₁ ∩ W ∩ ball z 1 with hOd
  have hO : O ∈ 𝓝 z := inter_mem (inter_mem hO₁ hW) (ball_mem_nhds _ one_pos)
  -- the inverse of the chart
  set κ : ℂ → ℂ := fun ζ => z + Complex.log (F.F.symm ζ * Complex.exp (-z)) with hκ
  have hs0 : F.F.symm 0 = Complex.exp z := by rw [← hF0, F.F.symm_apply_apply]
  have hone : F.F.symm 0 * Complex.exp (-z) = 1 := by rw [hs0, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hmc : Continuous fun ζ => F.F.symm ζ * Complex.exp (-z) := F.F.symm.continuous.mul continuous_const
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ ζ ∈ ball (0 : ℂ) ρ, F.F.symm ζ * Complex.exp (-z) ∈ Complex.slitPlane ∧ κ ζ ∈ O := by
    have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), F.F.symm ζ * Complex.exp (-z) ∈ Complex.slitPlane :=
      hmc.continuousAt.eventually_mem (by rw [hone]; exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    have h2 : ContinuousAt κ 0 := continuousAt_const.add
      (hmc.continuousAt.clog (by rw [hone]; exact Complex.one_mem_slitPlane))
    have h3 : κ 0 = z := by simp only [hκ]; rw [hone, Complex.log_one, add_zero]
    exact Metric.eventually_nhds_iff_ball.1 (h1.and (h2.eventually_mem (by rw [h3]; exact hO)))
  have hκe : ∀ ζ ∈ ball (0 : ℂ) ρ, F.F (Complex.exp (κ ζ)) = ζ := fun ζ hζ => by
    have h1 : Complex.exp (κ ζ) = F.F.symm ζ := by
      simp only [hκ]
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hball ζ hζ).1), mul_comm, mul_assoc, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, mul_one]
    rw [h1, F.F.apply_symm_apply]
  have hκF : ∀ w ∈ ball z 1, κ (F.F (Complex.exp w)) = w := fun w hw => by
    have h1 : |(w - z).im| < 1 := (Complex.abs_im_le_norm _).trans_lt (by rwa [mem_ball, dist_eq_norm] at hw)
    have h2 := abs_lt.1 h1
    have h3 := Real.pi_gt_three
    simp only [hκ]
    rw [F.F.symm_apply_apply, ← Complex.exp_add, ← sub_eq_add_neg, Complex.log_exp (by linarith) (by linarith)]
    ring
  have hκc : ContinuousOn κ (ball 0 ρ) := continuousOn_const.add (hmc.continuousOn.clog fun ζ hζ => (hball ζ hζ).1)
  have hFe : Continuous fun w => F.F (Complex.exp w) := F.F.continuous.comp Complex.continuous_exp
  have hFn : ∀ᶠ w in 𝓝 z, F.F (Complex.exp w) ∈ ball (0 : ℂ) ρ ∧ w ∈ O :=
    (hFe.continuousAt.eventually_mem (by rw [hF0]; exact ball_mem_nhds _ hρ)).and hO
  have hre : ∀ y ∈ N, (F.F (Complex.exp (a.pos y))).re < 0 ↔ y < s := fun y hy => by
    have h1 := hmono.lt_iff_lt hy hsN
    rw [← hz, hF0] at h1
    exact h1
  filter_upwards [((ha.cont.continuousAt (x := s)).eventually hFn).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with r ⟨hr1, hr2⟩ hrs
  filter_upwards [((hg.cont.continuousAt (x := t)).eventually (by rw [← hst]; exact hFn)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u ⟨hu1, hu2⟩ hut
  have hrs' : r < s := hrs
  have hut' : u < t := hut
  have hrN : r ∈ N := hO₁N r hr2.1.1
  set ζ₀ := F.F (Complex.exp (a.pos r)) with hζ₀
  set ζ₁ := F.F (Complex.exp (g u)) with hζ₁
  have i0 : ζ₀.im = 0 := hreal r hrN
  have r0 : ζ₀.re < 0 := (hre r hrN).2 hrs'
  have i1 : 0 ≤ ζ₁.im := by
    by_contra h
    exact hB.up hg u ((hside (g u) hu2.1.2).2.1 (not_le.1 h))
  have r1 : ζ₁.im = 0 → ζ₁.re < 0 := fun h => by
    obtain ⟨y, hy⟩ : g u ∈ range a.pos := mem_range_of_notMem ha
      (fun h' => ((hside (g u) hu2.1.2).1.2 h').ne' h) (fun h' => ((hside (g u) hu2.1.2).2.2 h').ne h)
    have hyN : y ∈ N := hO₁N y (hy ▸ hu2.1.1)
    rw [hζ₁, ← hy]
    refine (hre y hyN).2 (not_le.1 fun hsy => ?_)
    exact absurd ((contact_le_raw ha hg hB hst hy).1 hsy) (not_le.2 hut')
  -- the segment in the chart
  set ζ : ℝ → ℂ := fun l => ((1 - l : ℝ) : ℂ) * ζ₀ + (l : ℂ) * ζ₁ with hζd
  have hζc : Continuous ζ := by simp only [hζd]; fun_prop
  have him : ∀ l, (ζ l).im = l * ζ₁.im := fun l => by
    simp only [hζd]; rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, i0]; ring
  have hrel : ∀ l, (ζ l).re = (1 - l) * ζ₀.re + l * ζ₁.re := fun l => by
    simp only [hζd]; rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hζb : ∀ l ∈ Icc (0 : ℝ) 1, ζ l ∈ ball (0 : ℂ) ρ := fun l hl => by
    have h1 := (convex_ball (0 : ℂ) ρ) hr1 hu1 (sub_nonneg.2 hl.2) hl.1 (by ring)
    simpa only [Complex.real_smul] using h1
  have hζi : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ l).im := fun l hl => by rw [him]; exact mul_nonneg hl.1 i1
  have hζr : ∀ l ∈ Icc (0 : ℝ) 1, (ζ l).im = 0 → (ζ l).re < 0 := fun l hl h => by
    rw [hrel]
    rw [him] at h
    rcases mul_eq_zero.1 h with h | h
    · rw [h]; linarith
    · have h2 := r1 h
      rcases hl.1.eq_or_lt with h3 | h3
      · rw [← h3]; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hl.2) (neg_nonneg.2 r0.le), mul_pos h3 (neg_pos.2 h2)]
  have hζ0 : ∀ l ∈ Icc (0 : ℝ) 1, ζ l ≠ 0 := fun l hl h => by
    have := hζr l hl (by rw [h]; rfl); rw [h] at this; exact lt_irrefl _ this
  have e0 : ζ 0 = ζ₀ := by simp [hζd]
  have e1 : ζ 1 = ζ₁ := by simp [hζd]
  set σ : ℝ → ℂ := κ ∘ ζ with hσ
  have hσc : ContinuousOn σ (Icc 0 1) := hκc.comp hζc.continuousOn hζb
  have hσO : ∀ l ∈ Icc (0 : ℝ) 1, σ l ∈ O := fun l hl => (hball _ (hζb l hl)).2
  have hσe : ∀ l ∈ Icc (0 : ℝ) 1, F.F (Complex.exp (σ l)) = ζ l := fun l hl => hκe _ (hζb l hl)
  have s0 : σ 0 = a.pos r := by show κ (ζ 0) = _; rw [e0]; exact hκF _ hr2.2
  have s1 : σ 1 = g u := by show κ (ζ 1) = _; rw [e1]; exact hκF _ hu2.2
  have hav : ∀ l ∈ Icc (0 : ℝ) 1, ∀ y, s ≤ y → σ l ≠ a.pos y := fun l hl y hy h => by
    have hyN : y ∈ N := hO₁N y (h ▸ (hσO l hl).1.1)
    have h1 := hσe l hl
    rw [h] at h1
    have h2 := hζr l hl (by rw [← h1]; exact hreal y hyN)
    rw [← h1] at h2
    exact absurd ((hre y hyN).1 h2) (not_lt.2 hy)
  have hne : ∀ l ∈ Icc (0 : ℝ) 1, σ l ≠ z := fun l hl => hav l hl s le_rfl
  have hstrip : ∀ l ∈ Icc (0 : ℝ) 1, |(z - σ l).im| < π := fun l hl => by
    have h1 : ‖z - σ l‖ < 1 := by
      have := (hσO l hl).2; rw [mem_ball, dist_comm, dist_eq_norm] at this; exact this
    exact ((Complex.abs_im_le_norm _).trans_lt h1).trans (by linarith [Real.pi_gt_three])
  have key := args_along ha hg hB hst hrs' hut' hσc s0 s1 hav
    (D := fun l => Flattening.halfArg .left (-ζ l) - F.L (Complex.exp (σ l)) (Complex.exp z) - expTurn (σ l) z) ?_ ?_
  · rw [e0, e1, s0, s1, N27_4Fin.halfArg_pos .left (z := -ζ₀) (by simp [i0]) (by simpa using r0)] at key
    linarith
  · refine ((?_ : ContinuousOn (fun l => Flattening.halfArg .left (-ζ l)) (Icc 0 1)).sub ?_).sub ?_
    · refine (N27_5Fin.halfArg_contOn .left).comp hζc.neg.continuousOn fun l hl => ⟨?_, neg_ne_zero.2 (hζ0 l hl)⟩
      have := hζi l hl
      rw [Complex.neg_im, N27_3Fin.sign_left]; linarith
    · have h1 : ContinuousOn (fun l => (Complex.exp (σ l), Complex.exp z)) (Icc 0 1) :=
        (Complex.continuous_exp.comp_continuousOn hσc).prodMk continuousOn_const
      refine hL.1.comp h1 fun l hl => ⟨mem_univ _, mem_univ _, fun h => hζ0 l hl ?_⟩
      have h' : Complex.exp (σ l) = Complex.exp z := h
      rw [← hσe l hl, h', hF0]
    · exact N27_1Q5.expTurn_cont hσc continuousOn_const hstrip
  · intro l hl
    refine chart_argOf hL hF0 (hstrip l hl) (hne l hl) ?_
    rw [hσe l hl]
    exact N27_5Fin.argOf_halfArg .left (neg_ne_zero.2 (hζ0 l hl))

end IGBlueprint.Lib.N52_1Fin
