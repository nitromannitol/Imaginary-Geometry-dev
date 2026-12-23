import IGBlueprint.Lib.N79_2EdgeLimit

/-!
# `StripMeanStep`: the right edge

`tendsto_right`: a bounded harmonic function on a strip with affine limits along the horizontals near a height of the right edge
(countably many heights excepted) has that limit from the whole strip. `tendsto_cylinder_right`: the case of `IsCylinder`, companion of
`N79_2.tendsto_cylinder_left`. `finite_turns`: only finitely many heights of a progression are in a bounded interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos.Fsm

open IGBlueprint IGBlueprint.Lib.N79_2

theorem tendsto_right {m C k L y δ : ℝ} (hm : 0 < m) {u : ℂ → ℝ} (huh : InnerProductSpace.HarmonicOnNhd u {z : ℂ | z.re ∈ Ioo 0 m})
    (huC : ∀ z ∈ {z : ℂ | z.re ∈ Ioo 0 m}, |u z| ≤ C) {E : Set ℝ} (hE : E.Countable) (hδ : 0 < δ)
    (hlim : ∀ t ∉ E, |t - y| < δ → Tendsto (fun x : ℝ => u (x + t * I)) (𝓝[<] m) (𝓝 (L + k * t))) :
    Tendsto u (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 (L + k * y)) := by
  set ρ := min δ m with hρ
  have hρ0 : 0 < ρ := lt_min hδ hm
  set c : ℂ := (m : ℂ) + y * I with hc
  have hcre : c.re = m := by simp [hc]
  have hcim : c.im = y := by simp [hc]
  have hopen : IsOpen {z : ℂ | z.re ∈ Ioo 0 m} := isOpen_Ioo.preimage continuous_re
  set v : ℂ → ℝ := fun w => u (c - w) - k * (y - w.im) - L with hv
  have hmem (w : ℂ) (hw : 0 < w.re) (hwn : ‖w‖ < ρ) : c - w ∈ {z : ℂ | z.re ∈ Ioo 0 m} := by
    have h := (re_le_norm w).trans_lt (hwn.trans_le (min_le_right _ _))
    show (c - w).re ∈ Ioo 0 m
    rw [sub_re, hcre]
    exact ⟨by linarith, by linarith⟩
  have hvh : InnerProductSpace.HarmonicOnNhd v {w | 0 < w.re ∧ ‖w‖ < ρ} := fun w hw => by
    have h1 : InnerProductSpace.HarmonicAt (fun w => u (c - w)) w := by
      obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 hopen _ (hmem w hw.1 hw.2)
      obtain ⟨f, hf, hfu⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
        (fun z hz => huh z (hsub hz))
      have han : AnalyticAt ℂ (fun w => f (c - w)) w :=
        (hf _ (mem_ball_self hR)).comp (f := fun w : ℂ => c - w) (analyticAt_const.sub analyticAt_id)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 han.harmonicAt_re
      have hball : ∀ᶠ w' in 𝓝 w, c - w' ∈ ball (c - w) R :=
        (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hR)
      filter_upwards [hball] with w' hw' using hfu hw'
    have h2 : InnerProductSpace.HarmonicAt (fun w : ℂ => -k * w.im + (k * y + L)) w :=
      ((analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im.const_smul (c := -k)).add
        (InnerProductSpace.harmonicAt_const (x := w) (k * y + L))
    have h3 := h1.sub h2
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w' => ?_)).1 h3
    simp only [hv, Pi.sub_apply]; ring
  have hbound (w : ℂ) (hw : 0 < w.re) (hwn : ‖w‖ < ρ) : |v w| ≤ C + |k| * (|y| + ρ) + |L| := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      (huC _ (hmem w hw hwn)) ?_)) le_rfl)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_)) (abs_nonneg _)
    exact (abs_im_le_norm w).trans hwn.le
  have h0 := tendsto_zero_of_horizontal hρ0 hvh hbound (E := (fun t => y - t) ⁻¹' E)
    (hE.preimage sub_right_injective) (fun t ht htρ => by
      have h := ((hlim (y - t) ht (by
        rw [sub_sub_cancel_left, abs_neg]; exact htρ.trans_le (min_le_left _ _))).sub_const (k * (y - t))).sub_const L
      rw [add_sub_cancel_right, sub_self] at h
      have hs : Tendsto (fun x : ℝ => m - x) (𝓝[>] 0) (𝓝[<] m) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Tendsto (fun x : ℝ => m - x) (𝓝 0) (𝓝 (m - 0)) := ((continuous_const (y := m)).sub continuous_id).tendsto (0 : ℝ)
          rw [sub_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact sub_lt_self m hx
      refine (h.comp hs).congr fun x => ?_
      have e : ((m - x : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * I = c - (x + t * I) := by rw [hc]; push_cast; ring
      simp only [hv, Function.comp_apply]
      rw [e]
      simp)
  have hsh : Tendsto (fun z : ℂ => c - z) (𝓝[strip m] c) (𝓝[{w | 0 < w.re}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun z : ℂ => c - z) (𝓝 c) (𝓝 (c - c)) := ((continuous_const (y := c)).sub continuous_id).tendsto c
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h : z.re < m := hz.2
      show 0 < (c - z).re
      rw [sub_re, hcre]; linarith
  have h2 : Tendsto (fun z : ℂ => k * z.im + L) (𝓝[strip m] c) (𝓝 (k * y + L)) := by
    have h := ((continuous_im.const_mul k).add_const L).tendsto c
    rw [hcim] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 := (h0.comp hsh).add h2
  rw [zero_add, add_comm] at h3
  refine h3.congr fun z => ?_
  simp only [Function.comp_apply, hv, sub_sub_cancel, sub_im, hcim]
  ring

/-- Near a height whose reduction is not a change place the right datum is constant. -/
theorem eventually_rightData {r : ℝ} {b : ℝ → ℝ} {S : Set ℝ} (h0 : (0 : ℝ) ∈ S)
    (hb : ∀ u ∈ Ioo (0 : ℝ) (2 * π), u ∉ S → ∀ᶠ z in 𝓝 u, b z = b u) {y : ℝ}
    (hy : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ S) : ∀ᶠ z in 𝓝 y, rightData r b z = rightData r b y := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  set n := ⌊y / (2 * π)⌋ with hn
  have hj : ∀ j : ℤ, y ≠ 0 + 2 * π * j := by
    intro j he
    apply hy
    have : n = j := by rw [hn, he, zero_add, mul_div_cancel_left₀ _ h2.ne', Int.floor_intCast]
    rw [he, this, zero_add, sub_self]
    exact h0
  have hev : ∀ᶠ z in 𝓝 y, ⌊z / (2 * π)⌋ = n := by
    have := eventually_floor hj
    simpa only [sub_zero, ← hn] using this
  have hmem : y - 2 * π * (n : ℝ) ∈ Ioo (0 : ℝ) (2 * π) := by
    have h1 := (le_div_iff₀ h2).1 (Int.floor_le (y / (2 * π)))
    have h3 := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one (y / (2 * π)))
    rw [← hn] at h1 h3
    have h4 : y - 2 * π * (n : ℝ) ≠ 0 := fun he => hj n (by linarith)
    exact ⟨lt_of_le_of_ne (by linarith) h4.symm, by linarith⟩
  have hc : ContinuousAt (fun z : ℝ => z - 2 * π * (n : ℝ)) y := continuousAt_id.sub continuousAt_const
  filter_upwards [hev, hc.eventually (hb _ hmem hy)] with z hz hz'
  unfold rightData
  rw [hz, ← hn, hz']

theorem tendsto_cylinder_right {m r driver force a b₁ b₂ : ℝ} (hm : 0 < m) {bank : Steps} {u : ℂ → ℝ}
    (hu : IsCylinder m r driver force a b₁ b₂ bank u) (h0 : (0 : ℝ) ∈ (bank.changes : Set ℝ))
    (hb : ∀ v ∈ Ioo (0 : ℝ) (2 * π), v ∉ (bank.changes : Set ℝ) → ∀ᶠ z in 𝓝 v, bank.value z = bank.value v) {y : ℝ}
    (hy : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ bank.changes) :
    Tendsto u (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 (rightData r bank.value y + r / (2 * π) * y)) := by
  obtain ⟨huh, -, ⟨C, huC⟩, -, hur⟩ := hu
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (eventually_rightData (r := r) h0 hb (y := y) (by simpa using hy))
  refine tendsto_right hm huh huC (E := ⋃ n : ℤ, (fun c : ℝ => c + 2 * π * n) '' (bank.changes : Set ℝ))
    (countable_iUnion fun _ => bank.changes.countable_toSet.image _) hδ fun t ht htδ => ?_
  have h := hur t fun h => ht (mem_iUnion.2 ⟨⌊t / (2 * π)⌋, _, h, by ring⟩)
  rwa [hd (by rwa [Real.dist_eq])] at h

theorem finite_turns (c y₀ R : ℝ) : {y : ℝ | |y - y₀| < R ∧ ∃ j : ℤ, y = c + 2 * π * j}.Finite := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  refine ((finite_Icc ⌊(y₀ - R - c) / (2 * π)⌋ ⌈(y₀ + R - c) / (2 * π)⌉).image fun j : ℤ => c + 2 * π * (j : ℝ)).subset ?_
  rintro y ⟨h, j, rfl⟩
  rw [abs_lt] at h
  refine ⟨j, ⟨?_, ?_⟩, rfl⟩
  · have h3 : (y₀ - R - c) / (2 * π) ≤ (j : ℝ) := by rw [div_le_iff₀ h2]; linarith [h.1]
    exact Int.cast_le.1 ((Int.floor_le _).trans h3)
  · have h3 : (j : ℝ) ≤ (y₀ + R - c) / (2 * π) := by rw [le_div_iff₀ h2]; linarith [h.2]
    exact Int.cast_le.1 (h3.trans (Int.le_ceil _))

end IGBlueprint.Lib.N79_1Pos.Fsm
