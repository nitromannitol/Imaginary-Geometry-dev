import IGBlueprint.Lib.N63_3FinAVwl
import IGBlueprint.Lib.N63_1FinRys

/-!
# Node 63.3: a ray which comes to the wall of a disk from inside and is outside afterwards

`wall_after`: `x` is the wall of the open set `C` near the time `s`. A path `y` which obeys the contact rule with `x`, is in the closure of `C` before the
contact and off `C` after it, runs on `x` after the contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc Fol Co neg follow_of_subset)
open IGBlueprint.Lib.N28_4Fin (CR pass)

variable {x y : ℝ → ℂ} {s t : ℝ} {C : Set ℂ}

theorem co_after (h : Co x y s t) {N : Set ℝ} (hN : N ∈ 𝓝 s) : ∀ᶠ r in 𝓝[>] t, y r ∈ x '' N := by
  obtain ⟨u, hu, σ, h0, hσ⟩ := h.symm
  have hc : Tendsto σ (𝓝[>] t) (𝓝 s) := by
    have h4 := hσ.cont t ⟨le_rfl, hu.le⟩
    rw [ContinuousWithinAt, h0] at h4
    exact h4.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT hu) Ioc_subset_Icc_self))
  filter_upwards [hc hN, Ioc_mem_nhdsGT hu] with r h4 h5
  exact ⟨σ r, h4, hσ.pos r ⟨h5.1.le, h5.2⟩⟩

/-- A path which is on the wall before the contact goes on along the wall. -/
theorem co_of_before (hx : Continuous x) (hy : Continuous y) (ly : LocArc y t) (h : CR x y s t) (hp : x s = y t) {f : ℂ ≃ₜ ℂ} {d : ℝ}
    (hf : N27_3Fin.Straight f x s d) (h1 : ∀ᶠ r in 𝓝[<] t, y r ∈ x '' Icc (s - d) (s + d)) : Co x y s t := by
  have hd := hf.pos
  have ix : InjOn x (Icc (s - d) (s + d)) := fun a ha b hb e => hf.mono.injOn ha hb (by simp only [e])
  have mid : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, -, iy⟩ := ly
  obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 h1
  have hl : l < t := hl
  set ε := min δ (t - l) with hε
  have he : 0 < ε := lt_min hδ (by linarith)
  have h2 : ∀ r ∈ Ico (t - ε) t, y r ∈ x '' Icc (s - d) (s + d) := fun r hr => hl' ⟨by linarith [hr.1, min_le_right δ (t - l)], hr.2⟩
  have iy' : InjOn y (Icc (t - ε) t) := iy.mono (Icc_subset_Icc (by linarith [min_le_left δ (t - l)]) (by linarith))
  -- the side of the contact
  set q : ℝ → ℝ := fun r => (f (y r)).re with hq
  have qc : Continuous q := Complex.continuous_re.comp (f.continuous.comp hy)
  have q0 : ∀ r ∈ Ico (t - ε) t, q r ≠ 0 := fun r hr h0 => by
    obtain ⟨a, ha, e⟩ := h2 r hr
    have h3 : (f (x a)).re = (f (x s)).re := by rw [hf.zero, e]; exact h0
    have h4 : a = s := hf.mono.injOn ha mid h3
    have h5 := iy' ⟨hr.1, hr.2.le⟩ ⟨by linarith, le_rfl⟩ (show y r = y t by rw [← e, h4, hp])
    exact hr.2.ne h5
  have sgn : (∀ r ∈ Ico (t - ε) t, q r < 0) ∨ ∀ r ∈ Ico (t - ε) t, 0 < q r := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h3, h4⟩ := hcon
    push Not at h3 h4
    obtain ⟨a, ha, ha'⟩ := h3
    obtain ⟨b, hb, hb'⟩ := h4
    obtain ⟨c, hc, e⟩ := isPreconnected_Ico.intermediate_value hb ha qc.continuousOn ⟨hb', ha'⟩
    exact q0 c hc e
  have cy : ContinuousOn (neg y) (Icc (-t) (-t + ε)) := (hy.comp continuous_neg).continuousOn
  have iny : InjOn (neg y) (Icc (-t) (-t + ε)) := fun a ha b hb e =>
    neg_injective (iy' ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩ e)
  have fs : (f (x s)).re = 0 := by rw [hf.zero]; rfl
  rcases sgn with h3 | h3
  · -- along the wall in its direction
    obtain ⟨σ, c1, c2, c3, c4, c5⟩ := follow_of_subset (α := neg y) (β := neg x) (s := -t) (u := -t + ε) (t := -s) (v := -s + d) (by linarith) (by linarith)
      cy (hx.comp continuous_neg).continuousOn iny
      (fun a ha b hb e => neg_injective (ix ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩ e))
      (by simp only [neg, neg_neg]; exact hp.symm) fun r hr => by
        rcases hr.1.eq_or_lt with h4 | h4
        · exact ⟨-s, ⟨le_rfl, by linarith⟩, by rw [← h4]; simp only [neg, neg_neg]; exact hp⟩
        · have m : -r ∈ Ico (t - ε) t := ⟨by linarith [hr.2], by linarith⟩
          obtain ⟨a, ha, e⟩ := h2 _ m
          have h5 : a < s := by
            by_contra hn
            have h6 := hf.mono.monotoneOn mid ha (not_lt.1 hn)
            simp only [fs, e] at h6
            exact absurd (h3 _ m) (not_lt.2 h6)
          exact ⟨-a, ⟨by linarith, by linarith [ha.1]⟩, by simp only [neg, neg_neg]; exact e⟩
    exact h.keep (Co.symm ⟨-t + ε, by linarith, σ, c3, c1, c2, c5⟩)
  · obtain ⟨σ, c1, c2, c3, c4, c5⟩ := follow_of_subset (α := neg y) (β := x) (s := -t) (u := -t + ε) (t := s) (v := s + d) (by linarith) (by linarith)
      cy hx.continuousOn iny (ix.mono (Icc_subset_Icc (by linarith) le_rfl))
      (by simp only [neg, neg_neg]; exact hp.symm) fun r hr => by
        rcases hr.1.eq_or_lt with h4 | h4
        · exact ⟨s, ⟨le_rfl, by linarith⟩, by rw [← h4]; simp only [neg, neg_neg]; exact hp⟩
        · have m : -r ∈ Ico (t - ε) t := ⟨by linarith [hr.2], by linarith⟩
          obtain ⟨a, ha, e⟩ := h2 _ m
          have h5 : s < a := by
            by_contra hn
            have h6 := hf.mono.monotoneOn ha mid (not_lt.1 hn)
            simp only [fs, e] at h6
            exact absurd (h3 _ m) (not_lt.2 h6)
          exact ⟨a, ⟨h5.le, ha.2⟩, e⟩
    exact absurd (Co.symm ⟨-t + ε, by linarith, σ, c3, c1, c2, c5⟩) h.norev

/-- **After the contact the path is on the wall.** -/
theorem wall_after (hx : Continuous x) (hy : Continuous y) (ly : LocArc y t) (h : CR x y s t) (hp : x s = y t)
    (hb : ∀ N ∈ 𝓝 s, ∀ᶠ p in 𝓝 (x s), p ∈ frontier C → p ∈ x '' N) (h1 : ∀ᶠ r in 𝓝[<] t, y r ∈ closure C) (h2 : ∀ᶠ r in 𝓝[>] t, y r ∉ C)
    {N : Set ℝ} (hN : N ∈ 𝓝 s) : ∀ᶠ r in 𝓝[>] t, y r ∈ x '' N := by
  rcases h.side with h3 | ⟨e, f, hf, hh⟩
  · exact co_after h3 hN
  obtain ⟨-, hf0, N₀, hN₀, hm, hr⟩ := hf
  obtain ⟨d, hd, hdN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN hN₀)
  rw [Real.closedBall_eq_Icc] at hdN
  have hst : N27_3Fin.Straight f.F x s d :=
    ⟨hd, hf0, fun u hu v hv huv => hm (hdN hu).2 (hdN hv).2 huv, fun u hu => hr u (hdN hu).2⟩
  have ev1 := hst.on_arc hx.continuousOn
  have ev2 := hb _ (Icc_mem_nhds (show s - d < s by linarith) (show s < s + d by linarith))
  -- a half-disk on the side of the path
  have hsy : f.F.symm 0 = x s := by rw [← hf0]; exact f.F.symm_apply_apply _
  have ev3 : ∀ᶠ w in 𝓝 (0 : ℂ), f.F.symm w ∈ frontier C → f.F.symm w ∈ x '' Icc (s - d) (s + d) := by
    have := (f.F.symm.continuous.tendsto 0)
    rw [hsy] at this
    exact this.eventually ev2
  obtain ⟨ρ, hρ, hB⟩ := Metric.eventually_nhds_iff_ball.1 ev3
  set G : Set ℂ := ball 0 ρ ∩ {w | 0 < -e.sign * w.im} with hG
  have hGc : Convex ℝ G := (convex_ball _ _).inter (by
    have : IsLinearMap ℝ fun w : ℂ => -e.sign * w.im := ⟨fun a b => by rw [Complex.add_im, mul_add], fun c a => by
      rw [Complex.smul_im, smul_eq_mul, smul_eq_mul]; ring⟩
    exact convex_halfSpace_gt this 0)
  set B : Set ℂ := f.F.symm '' G with hBd
  have hBp : IsPreconnected B := hGc.isPreconnected.image _ f.F.symm.continuous.continuousOn
  have hBf : ∀ w ∈ B, w ∉ frontier C := by
    rintro _ ⟨w, hw, rfl⟩ hc
    obtain ⟨a, ha, e1⟩ := hB w hw.1 hc
    have h4 := hst.real a ha
    rw [e1, f.F.apply_symm_apply] at h4
    have h5 : 0 < -e.sign * w.im := hw.2
    rw [h4, mul_zero] at h5; exact lt_irrefl _ h5
  have hBu : B ⊆ interior C ∪ (closure C)ᶜ := fun w hw => by
    by_cases h4 : w ∈ closure C
    · left
      by_contra h5
      exact hBf w hw ⟨h4, h5⟩
    · exact Or.inr h4
  -- the path near the contact
  have hF : Tendsto (fun r => f.F (y r)) (𝓝 t) (𝓝 0) := by
    have h4 := (f.F.continuous.comp hy).tendsto t
    have h5 : f.F (y t) = 0 := by rw [← hp]; exact hf0
    rwa [show (f.F ∘ y) t = 0 from h5] at h4
  have hyt : Tendsto y (𝓝 t) (𝓝 (x s)) := by rw [hp]; exact hy.tendsto t
  have ev4 : ∀ᶠ r in 𝓝 t, y r ∈ B ∨ y r ∈ x '' Icc (s - d) (s + d) := by
    filter_upwards [hh, hF.eventually (ball_mem_nhds _ hρ), hyt.eventually ev1] with r h4 h5 h6
    have h4 : 0 ≤ -e.sign * (f.F (y r)).im := h4
    rcases h4.eq_or_lt with h7 | h7
    · refine Or.inr (h6 ?_)
      rcases mul_eq_zero.1 h7.symm with h8 | h8
      · cases e <;> norm_num [Side.sign] at h8
      · exact h8
    · exact Or.inl ⟨f.F (y r), ⟨h5, h7⟩, f.F.symm_apply_apply _⟩
  rcases hBp.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_left.2 fun w hw hw' => hw' (subset_closure (interior_subset hw))) hBu with h4 | h4
  · filter_upwards [h2, nhdsWithin_le_nhds ev4] with r h5 h6
    obtain ⟨a, ha, e1⟩ := h6.resolve_left fun h7 => h5 (interior_subset (h4 h7))
    exact ⟨a, (hdN ha).1, e1⟩
  · refine co_after (co_of_before hx hy ly h hp hst ?_) hN
    filter_upwards [h1, nhdsWithin_le_nhds ev4] with r h5 h6
    exact h6.resolve_left fun h7 => h4 h7 h5

end IGBlueprint.Lib.N63_3Fin
