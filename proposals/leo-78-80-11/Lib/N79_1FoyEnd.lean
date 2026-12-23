import IGBlueprint.Lib.N79_1FoyMea

/-!
# Node 79.1: `LayerStep`

The layer of charge near the mark exists. For `ε ≤ 2` it is the transported layer of dipoles (`tst`). For `ε > 2` the ball contains the closed disc; then a function
which has the limits `I * h` on the circle is constant, and the tests `0` do.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate Real

namespace IGBlueprint.Lib.N79_1Foy

open IGBlueprint IGBlueprint.Lib.N79_1Fom

theorem layer_small {q w w' ε : ℝ} (hq : 0 < q) (h : |w' - w| < ε) (h2 : ε ≤ 2) : ∃ φ : ℕ → DiskTest, Layer q w w' ε φ := by
  obtain ⟨r, R, H⟩ := exists_good h h2
  have hm := mass_pos H.pos
  have hs := Real.sqrt_pos.2 hq
  set c : ℝ := -2 / (mass r * Real.sqrt q) with hc
  refine ⟨H.tst c, H.tst_supp c, H.tst_cauchy c, fun χ hχ => ?_, fun F k hF hl => ?_⟩
  · have h1 := H.tst_mean h c χ hχ
    have h3 : against (markDiff q w w') χ =
        -(c * mass r / 2) * ∫ y, (w' - w - 2 * ((1 - y * cis (-w)).arg - (1 - y * cis (-w')).arg)) * χ y := by
      rw [against, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [markDiff, hc]
      field_simp
    rw [h3]; exact h1
  · have h1 := H.tst_edge c F k hF hl
    have h3 : c * ((k w' - k w) * mass r / 2) = (k w - k w') / Real.sqrt q := by
      rw [hc]; field_simp; ring
    rw [← h3]; exact h1

/-- A function with imaginary limits on the whole circle has constant limits. -/
theorem const_circle {F : ℂ → ℂ} {h : ℝ → ℝ} (hF : DifferentiableOn ℂ F D) (hl : ∀ x : ℝ, Tendsto F (𝓝[D] (cis x)) (𝓝 (I * h x))) (w w' : ℝ) :
    h w = h w' := by
  have hc : ∀ x ∈ frontier D, ∃ t : ℝ, x = cis t := fun x hx => by
    rw [D, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
    refine ⟨x.arg, ?_⟩
    have := norm_mul_exp_arg_mul_I x
    rw [hx, ofReal_one, one_mul] at this
    exact this.symm
  have h0 := N80GreenUnique.eq_zero_of_boundary (D := D) isOpen_ball (convex_ball _ _).isPreconnected isBounded_ball
    (d := fun z => (F z).re) (fun z hz => (hF.analyticAt (isOpen_ball.mem_nhds hz)).harmonicAt_re) fun x hx => by
      obtain ⟨t, rfl⟩ := hc x hx
      have h1 := (continuous_re.tendsto _).comp (hl t)
      simpa [Function.comp_def] using h1
  have h1 := const_of_re isOpen_ball (convex_ball (0 : ℂ) 1) hF h0
  have h2 : ∀ x : ℝ, I * h x = F 0 := fun x => by
    have hne : (𝓝[D] (cis x)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, cis_one]
    refine tendsto_nhds_unique (hl x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using h1 0 (mem_ball_self one_pos) z hz
  have h3 := (h2 w).trans (h2 w').symm
  exact ofReal_injective (mul_left_cancel₀ I_ne_zero h3)

theorem layer_large {q w w' ε : ℝ} (h2 : 2 < ε) : ∃ φ : ℕ → DiskTest, Layer q w w' ε φ := by
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∈ ball (cis w) ε := fun z hz => by
    rw [mem_ball, dist_eq]
    have h1 := norm_sub_le z (cis w)
    rw [cis_one] at h1
    linarith
  have hz : ∀ z, (0 : DiskTest) z = 0 := fun _ => rfl
  refine ⟨fun _ => 0, fun _ => ?_, ⟨_, tendsto_const_nhds⟩, fun χ hχ => ?_, fun F h hF hl => ?_⟩
  · have : tsupport (0 : DiskTest) = ∅ := tsupport_eq_empty_iff.2 (funext hz)
    rw [this]; exact empty_subset _
  · have h1 : ∀ z, χ z = 0 := fun z => by
      refine image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 hχ h (ball_subset_closedBall (hin z ?_))
      have h3 := (χ.tsupport_subset.trans_eq dWin_D) h
      exact (mem_ball_zero_iff.1 h3).le
    have h3 : greenCov D (0 : DiskTest) χ = against (markDiff q w w') χ := by
      rw [green_disk, against]
      simp only [hz, h1, mul_zero]
    rw [h3]; exact tendsto_const_nhds
  · have h1 : h w = h w' := const_circle (hF.mono fun z hz => ⟨hin z (mem_ball_zero_iff.1 hz).le, hz⟩)
      (fun x => hl x (hin _ (cis_one x).le)) w w'
    simp only [hz, mul_zero, integral_zero, h1, sub_self, zero_div]
    exact tendsto_const_nhds

/-- **The layer of charge near the mark exists.** -/
theorem layerStep : LayerStep := fun _ _ _ ε hq h => (le_or_gt ε 2).elim (layer_small hq h) layer_large

end IGBlueprint.Lib.N79_1Foy
