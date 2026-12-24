import IGBlueprint.Meetings

/-!
# IG IV 1.9, piece K5 (b): the planar lemma for the other order of a crossing

If the path `b` changes sides across the arc `a` at the times `q`, then near `q.1` the path `a`
has points strictly on both sides of every straightening of `b` at `q.2`. So `a` does not stay on
one closed side of `b`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV

/-- **A crossing is seen from both paths.** -/
theorem both_sides_of_crossPairs {a b : Passage} {q : ℝ × ℝ} (h : q ∈ a.crossPairs b)
    {g : Flattening} (hg : g.straight b q.2) (e : Side) :
    ∃ᶠ u in 𝓝 q.1, 0 < g.height e a u := by
  obtain ⟨e', ⟨ha, hb, hp⟩, f, ⟨-, hf0, Na, hNa, hmono, hreal⟩, hsw1, hsw2⟩ := h
  obtain ⟨-, hg0, Nb, hNb, -, hgreal⟩ := hg
  obtain ⟨da, hda, -, hac, -, -⟩ := ha
  obtain ⟨db, hdb, -, hbc, -, -⟩ := hb
  obtain ⟨s, t⟩ := q
  dsimp only at *
  by_contra hcon
  rw [not_frequently] at hcon
  have hbc' : ContinuousAt b.pos t := hbc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  -- a short closed interval of `a`
  have hev : ∀ᶠ u in 𝓝 s, u ∈ Na ∧ ¬ 0 < g.height e a u ∧ u ∈ Ioo (s - da) (s + da) := by
    filter_upwards [hNa, hcon, Ioo_mem_nhds (show s - da < s by linarith)
      (show s < s + da by linarith)] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  rw [Real.closedBall_eq_Icc] at hsub
  set φ : ℝ → ℝ := fun u => (f.F (a.pos u)).re with hφ
  have hφc : ContinuousOn φ (Icc (s - δ) (s + δ)) :=
    Complex.continuous_re.comp_continuousOn (f.F.continuous.comp_continuousOn
      (hac.mono fun u hu => Ioo_subset_Icc_self (hsub hu).2.2))
  have h0 : φ s = 0 := by simp [hφ, hf0]
  have ms : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have ml : s - δ ∈ Icc (s - δ) (s + δ) := ⟨le_rfl, by linarith⟩
  have mr : s + δ ∈ Icc (s - δ) (s + δ) := ⟨by linarith, le_rfl⟩
  have hlo : φ (s - δ) < 0 := h0 ▸ hmono (hsub ml).1 (hsub ms).1 (by linarith)
  have hhi : 0 < φ (s + δ) := h0 ▸ hmono (hsub ms).1 (hsub mr).1 (by linarith)
  set r := min (-φ (s - δ)) (φ (s + δ)) with hrdef
  have hr : 0 < r := lt_min (by linarith) hhi
  -- the real points near `0` of the chart `f` lie on this interval
  have hcover : ∀ z : ℂ, ‖z‖ < r → z.im = 0 → ∃ u ∈ Icc (s - δ) (s + δ), f.F (a.pos u) = z := by
    intro z hz hzi
    have hre : |z.re| < r := (Complex.abs_re_le_norm z).trans_lt hz
    have h1 : r ≤ -φ (s - δ) := min_le_left _ _
    have h2 : r ≤ φ (s + δ) := min_le_right _ _
    have hmem : z.re ∈ Icc (φ (s - δ)) (φ (s + δ)) :=
      ⟨by linarith [neg_abs_le z.re], by linarith [le_abs_self z.re]⟩
    obtain ⟨u, hu, hφu⟩ := intermediate_value_Icc (by linarith) hφc hmem
    exact ⟨u, hu, Complex.ext hφu (by rw [hreal u (hsub hu).1, hzi])⟩
  -- a small half disc on the side `e` in the chart `g`
  set H : ℂ → ℂ := fun w => f.F (g.F.symm w) with hH
  have hHc : Continuous H := f.F.continuous.comp g.F.symm.continuous
  have hH0 : H 0 = 0 := by
    have h1 : g.F.symm 0 = b.pos t := by rw [← hg0, g.F.symm_apply_apply]
    show f.F (g.F.symm 0) = 0
    rw [h1, ← hp, hf0]
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ → ‖H w‖ < r := by
    obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.1 (hHc.continuousAt (x := 0)) r hr
    refine ⟨ρ, hρ, fun w hw => ?_⟩
    simpa [hH0] using h1 (x := w) (by simpa using hw)
  set D : Set ℂ := Metric.ball 0 ρ ∩ {w | e.sign * w.im < 0} with hD
  have hDc : IsPreconnected D :=
    ((convex_ball _ _).inter
      (convex_halfSpace_lt (e.sign • Complex.imLm).isLinear 0)).isPreconnected
  have hne : ∀ w ∈ D, (H w).im ≠ 0 := by
    rintro w ⟨hw, hws⟩ h1
    rw [mem_ball_zero_iff] at hw
    obtain ⟨u, hu, hFu⟩ := hcover (H w) (hρr w hw) h1
    have hw' : g.F (a.pos u) = w := by rw [f.F.injective hFu, g.F.apply_symm_apply]
    apply (hsub hu).2.1
    have h2 : e.sign * w.im < 0 := hws
    simp only [Flattening.height, hw']
    linarith
  have hsign : (∀ w ∈ D, 0 ≤ (H w).im) ∨ (∀ w ∈ D, (H w).im ≤ 0) := by
    by_contra hc
    simp only [not_or, not_forall, not_le] at hc
    obtain ⟨⟨w1, hw1, h1⟩, w2, hw2, h2⟩ := hc
    obtain ⟨w, hw, h3⟩ := hDc.intermediate_value hw1 hw2
      (Complex.continuous_im.comp hHc).continuousOn ⟨h1.le, h2.le⟩
    exact hne w hw h3
  -- points of `b` near `t` are limits of points of the half disc
  have hcl : ∀ᶠ v in 𝓝 t, f.F (b.pos v) ∈ closure (H '' D) := by
    have h1 : ∀ᶠ v in 𝓝 t, ‖g.F (b.pos v)‖ < ρ :=
      ((g.F.continuous.continuousAt.comp hbc').norm).eventually_lt_const (by simpa [hg0] using hρ)
    filter_upwards [h1, hNb] with v hv hvN
    have h2 : g.F (b.pos v) ∈ closure D := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      set z := g.F (b.pos v) with hz
      set η := min ε (ρ - ‖z‖) / 2 with hη
      have hη0 : 0 < η := by
        have := lt_min hε (sub_pos.2 hv)
        positivity
      have hη1 : η < ε := by linarith [min_le_left ε (ρ - ‖z‖)]
      have hη2 : η < ρ - ‖z‖ := by linarith [min_le_right ε (ρ - ‖z‖)]
      have he : |e.sign| = 1 := by cases e <;> norm_num [Side.sign]
      have he2 : e.sign * e.sign = 1 := by cases e <;> norm_num [Side.sign]
      have hn : ‖((-(e.sign * η) : ℝ) : ℂ) * Complex.I‖ = η := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_mul, he, one_mul, abs_of_pos hη0]
      refine ⟨z + ((-(e.sign * η) : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff]
        exact (norm_add_le _ _).trans_lt (by rw [hn]; linarith)
      · show e.sign * (z + ((-(e.sign * η) : ℝ) : ℂ) * Complex.I).im < 0
        have hzi : z.im = 0 := hgreal v hvN
        rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, hzi, zero_add, mul_one,
          mul_neg, ← mul_assoc, he2, one_mul]
        linarith
      · rw [dist_self_add_right, hn]
        exact hη1
    have h3 : H (g.F (b.pos v)) = f.F (b.pos v) := by simp [hH]
    exact h3 ▸ image_closure_subset_closure_image hHc (mem_image_of_mem H h2)
  have hbim : (∀ᶠ v in 𝓝 t, 0 ≤ (f.F (b.pos v)).im) ∨ (∀ᶠ v in 𝓝 t, (f.F (b.pos v)).im ≤ 0) := by
    refine hsign.imp (fun h => ?_) (fun h => ?_)
    · filter_upwards [hcl] with v hv
      exact closure_minimal (t := {z : ℂ | 0 ≤ z.im}) (image_subset_iff.2 h)
        (isClosed_le continuous_const Complex.continuous_im) hv
    · filter_upwards [hcl] with v hv
      exact closure_minimal (t := {z : ℂ | z.im ≤ 0}) (image_subset_iff.2 h)
        (isClosed_le Complex.continuous_im continuous_const) hv
  have k1 : ∃ᶠ v in 𝓝 t, 0 < -e'.sign * (f.F (b.pos v)).im := hsw1.filter_mono nhdsWithin_le_nhds
  have k2 : ∃ᶠ v in 𝓝 t, 0 < -e'.opp.sign * (f.F (b.pos v)).im :=
    hsw2.filter_mono nhdsWithin_le_nhds
  obtain ⟨hpos, hneg⟩ : (∃ᶠ v in 𝓝 t, 0 < (f.F (b.pos v)).im) ∧
      (∃ᶠ v in 𝓝 t, (f.F (b.pos v)).im < 0) := by
    cases e' <;> simp [Side.opp, Side.sign] at k1 k2
    · exact ⟨k1, k2⟩
    · exact ⟨k2, k1⟩
  rcases hbim with h | h
  · obtain ⟨v, h1, h2⟩ := (hneg.and_eventually h).exists
    linarith
  · obtain ⟨v, h1, h2⟩ := (hpos.and_eventually h).exists
    linarith

end IGBlueprint.PrintedIV
