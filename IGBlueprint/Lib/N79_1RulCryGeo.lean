import IGBlueprint.Lib.N79_1RulCryCmp
import IGBlueprint.Lib.N79_1RulRaySte
import IGBlueprint.Lib.N79_1Cut

/-!
# `CarryStep`: a common wall gives the event of `scale_bound`

`F` is a half disk in both windows whose wall lies outside both (`Collar`). In a small disk around `F 0` the two windows have the same
component next to the wall, and its frontier points in a smaller disk lie on the arc `F [-r, r]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric TopologicalSpace

namespace IGBlueprint.Lib.N79_1Rul.Cry

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul.Ray IGBlueprint.Lib.N34_4

variable {W W' : Window} {r : ℝ} {F : ℂ → ℂ}

/-- The points of the closed half disk: inside, on the real side, on the circle. -/
theorem half_cases {z : ℂ} (hz : z ∈ closure (halfDisk r)) : z ∈ halfDisk r ∨ (∃ x ∈ Icc (-r) r, z = (x : ℝ)) ∨ ‖z‖ = r := by
  obtain ⟨h1, h2⟩ := N27_6Fin.clHalf_sub hz
  rcases h2.lt_or_eq with h3 | h3
  · rcases h1.eq_or_lt with h4 | h4
    · exact Or.inr (Or.inl ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans h2),
        Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact h4.symm)⟩)
    · exact Or.inl ⟨h4, mem_ball_zero_iff.2 h3⟩
  · exact Or.inr (Or.inr h3)

/-- **The component next to the wall stays in the half disk.** -/
theorem stay (h : Collar (points W) r F) {q : ℂ} {R : ℝ} (hout : ∀ z ∈ closure (halfDisk r), ‖z‖ = r → F z ∉ ball q R) {w₀ : ℂ}
    (hw : w₀ ∈ halfDisk r) {S : Set ℂ} (hS : IsPreconnected S) (hSW : S ⊆ points W ∩ ball q R) (h0 : F w₀ ∈ S) : S ⊆ F '' halfDisk r := by
  obtain ⟨hr, hc, hi, hd, hm, hx⟩ := h
  have ho : IsOpen (F '' halfDisk r) :=
    (N79_1Cut.isOpen_image_and_inverse (N26_2.isOpen_halfDisk r) hd (hi.mono subset_closure)).1
  have hK : IsCompact (closure (halfDisk r)) := (isBounded_ball.subset inter_subset_right).isCompact_closure
  have hcl : IsClosed (F '' closure (halfDisk r)) := (hK.image_of_continuousOn hc).isClosed
  refine hS.subset_of_closure_inter_subset ho ⟨_, h0, ⟨w₀, hw, rfl⟩⟩ ?_
  rintro y ⟨hy1, hy2⟩
  obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono subset_closure) hcl hy1
  rcases half_cases hz with h1 | ⟨x, h1, rfl⟩ | h1
  · exact ⟨z, h1, rfl⟩
  · exact absurd (hSW hy2).1 (hx x h1)
  · exact absurd (hSW hy2).2 (hout z hz h1)

/-- **The rational data at a common wall.** -/
theorem exists_data (h : Collar (points W) r F) (h' : Collar (points W') r F) : ∃ (i j : ℕ) (R ρ : ℚ), 0 < (R : ℝ) ∧ 0 < (ρ : ℝ) ∧
    dist (F ((0 : ℝ) : ℂ)) (denseSeq ℂ i) < R ∧
    cmp (denseSeq ℂ i) (4 * R) (denseSeq ℂ j) W = cmp (denseSeq ℂ i) (4 * R) (denseSeq ℂ j) W' ∧
    W ∈ Cir (denseSeq ℂ i) (4 * R) (3 * R) (denseSeq ℂ j) ρ ∧ W' ∈ Cir (denseSeq ℂ i) (4 * R) (3 * R) (denseSeq ℂ j) ρ ∧
    ∀ᶠ w in 𝓝[H] (0 : ℂ), F w ∈ points (cmp (denseSeq ℂ i) (4 * R) (denseSeq ℂ j) W) := by
  obtain ⟨hr, hc, hi, hd, hm, hx⟩ := id h
  have real_in : ∀ x ∈ Icc (-r) r, ((x : ℝ) : ℂ) ∈ closure (halfDisk r) := fun x hx => by
    have h1 : Icc (-r) r = closure (Ioo (-r) r) := (closure_Ioo (by linarith : -r ≠ r)).symm
    rw [h1] at hx
    have h2 : MapsTo (fun t : ℝ => (t : ℂ)) (Ioo (-r) r) (closure (halfDisk r)) := fun t ht =>
      N27_6Fin.mem_clHalf (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht)
    have h3 := map_mem_closure Complex.continuous_ofReal hx h2
    rwa [closure_closure] at h3
  have h0r : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have h0 := real_in 0 h0r
  set z := F ((0 : ℝ) : ℂ) with hz
  have hK : IsCompact (closure (halfDisk r)) := (isBounded_ball.subset inter_subset_right).isCompact_closure
  -- the circle side is away from `z`
  have hKo : IsCompact (F '' (closure (halfDisk r) ∩ {w | ‖w‖ = r})) :=
    (hK.inter_right (isClosed_eq continuous_norm continuous_const)).image_of_continuousOn (hc.mono inter_subset_left)
  have hzo : z ∉ F '' (closure (halfDisk r) ∩ {w | ‖w‖ = r}) := by
    rintro ⟨w, ⟨hw1, hw2⟩, e⟩
    have := hi hw1 h0 e
    rw [mem_ofPred_eq, this, Complex.ofReal_zero, norm_zero] at hw2
    linarith
  obtain ⟨ε, hε, hεo⟩ := Metric.isOpen_iff.1 hKo.isClosed.isOpen_compl z hzo
  obtain ⟨R, hR0, hR1⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 5 by positivity)
  obtain ⟨i, hq⟩ := (denseRange_denseSeq ℂ).exists_dist_lt z hR0
  set q := denseSeq ℂ i
  have hout : ∀ w ∈ closure (halfDisk r), ‖w‖ = r → F w ∉ ball q (4 * R) := fun w hw hwr hb => by
    refine hεo ?_ ⟨w, ⟨hw, hwr⟩, rfl⟩
    rw [mem_ball] at hb ⊢
    rw [dist_comm] at hq
    linarith [dist_triangle (F w) q z]
  -- a small half disk is in the disk
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hc _ h0) R hR0
  set r' := min δ r with hr'
  have hr0 : 0 < r' := lt_min hδ hr
  have hsub : halfDisk r' ⊆ halfDisk r := fun w hw => ⟨hw.1, ball_subset_ball (min_le_right _ _) hw.2⟩
  have hsmall : ∀ w ∈ halfDisk r', F w ∈ ball q (4 * R) := fun w hw => by
    have h1 := hball (subset_closure (hsub hw)) (by
      rw [Complex.ofReal_zero]; exact (mem_ball.1 hw.2).trans_le (min_le_left _ _))
    rw [mem_ball]
    linarith [dist_triangle (F w) z q]
  have hw₀ : ((r' / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk r' := by
    refine ⟨?_, ?_⟩
    · show 0 < (((r' / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using half_pos hr0
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr0), Complex.norm_I, mul_one]
      linarith
  set w₀ := ((r' / 2 : ℝ) : ℂ) * Complex.I
  have hcv : IsPreconnected (halfDisk r') := ((convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)).isPreconnected
  have him : IsPreconnected (F '' halfDisk r') := hcv.image F (hd.continuousOn.mono hsub)
  -- the components at `F w₀`
  let C : Window → Set ℂ := fun X => connectedComponentIn (points X ∩ ball q (4 * R)) (F w₀)
  have hin : ∀ X : Window, Collar (points X) r F → F '' halfDisk r' ⊆ C X := fun X hX =>
    him.subset_connectedComponentIn ⟨_, hw₀, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact ⟨hX.2.2.2.2.1 (hsub hw), hsmall w hw⟩)
  have hst : ∀ X : Window, Collar (points X) r F → C X ⊆ F '' halfDisk r := fun X hX =>
    stay hX hout (hsub hw₀) isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (hin X hX ⟨_, hw₀, rfl⟩)
  have hone : ∀ X Y : Window, Collar (points X) r F → Collar (points Y) r F → C X ⊆ C Y := fun X Y hX hY => by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (hin X hX ⟨_, hw₀, rfl⟩) fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := hst X hX hy
    exact ⟨hY.2.2.2.2.1 hw, (connectedComponentIn_subset _ _ hy).2⟩
  have hCC : C W = C W' := (hone W W' h h').antisymm (hone W' W h' h)
  have hCo : ∀ X : Window, IsOpen (C X) := fun X => (X.isOpen.inter isOpen_ball).connectedComponentIn
  obtain ⟨j, hj⟩ := (denseRange_denseSeq ℂ).exists_mem_open (hCo W) ⟨_, hin W h ⟨_, hw₀, rfl⟩⟩
  have hcmp : ∀ X : Window, denseSeq ℂ j ∈ C X → points (cmp q (4 * R) (denseSeq ℂ j) X) = C X := fun X hX => by
    rw [points_cmp]; exact (connectedComponentIn_eq hX).symm
  -- the arc is large
  have hne : F (((-r : ℝ)) : ℂ) ≠ F ((r : ℝ) : ℂ) := fun e => by
    have := hi (real_in (-r) ⟨le_rfl, by linarith⟩) (real_in r ⟨by linarith, le_rfl⟩) e
    have := Complex.ofReal_injective this; linarith
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_rat_btwn (show (0 : ℝ) < dist (F (((-r : ℝ)) : ℂ)) (F ((r : ℝ) : ℂ)) / 2 from half_pos (dist_pos.2 hne))
  have harc : IsPreconnected (F '' ((fun x : ℝ => (x : ℂ)) '' Icc (-r) r)) :=
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).image F (hc.mono (by rintro _ ⟨x, hx, rfl⟩; exact real_in x hx))
  have hcir : ∀ X : Window, Collar (points X) r F → denseSeq ℂ j ∈ C X → X ∈ Cir q (4 * R) (3 * R) (denseSeq ℂ j) ρ := fun X hX hjX => by
    refine mem_Cir (by linarith) fun a ha haX hacl => ⟨_, harc, ?_, ?_, fun c s hs hsub => ?_⟩
    · rw [hcmp X hjX] at hacl
      have hcl : IsClosed (F '' closure (halfDisk r)) := (hK.image_of_continuousOn hc).isClosed
      obtain ⟨w, hw, rfl⟩ := closure_minimal ((hst X hX).trans (image_mono subset_closure)) hcl hacl
      rcases half_cases hw with h1 | ⟨x, h1, rfl⟩ | h1
      · exact absurd (hX.2.2.2.2.1 h1) haX
      · exact ⟨_, ⟨x, h1, rfl⟩, rfl⟩
      · exact absurd (ball_subset_ball (by linarith) ha) (hout w hw h1)
    · rw [disjoint_left]
      rintro _ ⟨_, ⟨x, h1, rfl⟩, rfl⟩ h2
      exact hX.2.2.2.2.2 x h1 h2
    · have h1 := mem_ball.1 (hsub ⟨_, ⟨-r, ⟨le_rfl, by linarith⟩, rfl⟩, rfl⟩)
      have h2 := mem_ball.1 (hsub ⟨_, ⟨r, ⟨by linarith, le_rfl⟩, rfl⟩, rfl⟩)
      have h3 := dist_triangle_right (F (((-r : ℝ)) : ℂ)) (F ((r : ℝ) : ℂ)) c
      linarith
  have hj' : denseSeq ℂ j ∈ C W' := hCC ▸ hj
  refine ⟨i, j, R, ρ, hR0, hρ0, hq, TopologicalSpace.Opens.ext ?_, hcir W h hj, hcir W' h' hj', ?_⟩
  · show points _ = points _
    rw [hcmp W hj, hcmp W' hj', hCC]
  · rw [hcmp W hj]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr0)] with w hw1 hw2
    exact hin W h ⟨w, ⟨hw1, hw2⟩, rfl⟩

end IGBlueprint.Lib.N79_1Rul.Cry
