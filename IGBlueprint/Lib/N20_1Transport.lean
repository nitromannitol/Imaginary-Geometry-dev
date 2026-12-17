import IGBlueprint.Lib.N20_1

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_1

open IGBlueprint IGBlueprint.Lib.RadSew

/-- If the closed inverse takes every preimage of the original circle into account in `N`,
the part of the closed disc outside `N` maps into a strictly smaller disc. -/
theorem norm_inv_le_off_open {W : Angle} {s : ℝ≥0}
    (hinv : ContinuousOn (radialInv W s) (closure D)) {N : Set ℂ} (hN : IsOpen N)
    (hpre : ∀ z ∈ closure D, radialInv W s z ∉ D → z ∈ N) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ z ∈ closure D \ N, ‖radialInv W s z‖ ≤ b := by
  let K := closure D \ N
  have hK : IsCompact K := by
    unfold K
    have hD : IsCompact (closure D) := by
      change IsCompact (closure (ball (0 : ℂ) 1))
      rw [closure_ball _ one_ne_zero]
      exact isCompact_closedBall _ _
    exact hD.diff hN
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne (hinv.mono sdiff_subset).norm
    have hzD : radialInv W s z ∈ D := by
      by_contra h
      exact hz.2 (hpre z hz.1 h)
    exact ⟨_, norm_nonneg _, mem_ball_zero_iff.1 hzD, fun u hu => isMaxOn_iff.1 hmax u hu⟩
  · exact ⟨0, le_rfl, zero_lt_one, fun u hu => (hne ⟨u, hu⟩).elim⟩

/-- A screened resumed hull becomes compactly contained in the original disc. -/
theorem closure_radialDomain_add_subset_of_screen {W : Angle} (hW : Continuous W)
    {s u : ℝ≥0} (hinv : ContinuousOn (radialInv W s) (closure D)) {N : Set ℂ}
    (hpre : ∀ z ∈ closure D, radialInv W s z ∉ D → z ∈ N)
    (hscreen : Disjoint N (closure (radialDomain (shiftW W s) u))) :
    IsCompact (closure (radialDomain W (s + u))) ∧ closure (radialDomain W (s + u)) ⊆ D := by
  have hsub : closure (radialDomain (shiftW W s) u) ⊆ closure D :=
    closure_mono radialDomain_subset
  have hK : IsCompact (radialInv W s '' closure (radialDomain (shiftW W s) u)) :=
    isCompact_closure_radialDomain.image_of_continuousOn (hinv.mono hsub)
  refine ⟨isCompact_closure_radialDomain, ?_⟩
  rw [radialDomain_add hW]
  refine (closure_minimal (image_mono subset_closure) hK.isClosed).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  by_contra h
  exact Set.disjoint_left.1 hscreen (hpre z (hsub hz) h) hz

/-- If the resumed trace eventually avoids `N`, the trace before the change of chart
eventually stays in a compact subdisc. -/
theorem eventually_tip_norm_le_of_screen {W : Angle} (hW : Continuous W) {s : ℝ≥0}
    (hinv : ContinuousOn (radialInv W s) (closure D))
    (hrest : ∀ u, diskGenerated (shiftW W s) u) {N : Set ℂ} (hN : IsOpen N)
    (hpre : ∀ z ∈ closure D, radialInv W s z ∉ D → z ∈ N)
    (hscreen : ∀ᶠ u in atTop, radialTip (shiftW W s) u ∉ N) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ᶠ t in atTop, ‖radialTip W t‖ ≤ b := by
  obtain ⟨b, hb, hb1, hbound⟩ := norm_inv_le_off_open hinv hN hpre
  obtain ⟨R, hR⟩ := eventually_atTop.1 hscreen
  refine ⟨b, hb, hb1, eventually_atTop.2 ⟨s + R, fun t ht => ?_⟩⟩
  let u := t - s
  have hs : s ≤ t := le_self_add.trans ht
  have htu : t = s + u := (add_tsub_cancel_of_le hs).symm
  have hu : R ≤ u := le_tsub_of_add_le_left ht
  rw [htu, radialTip_add hW hinv (hrest u).1]
  exact hbound _ ⟨radialInv_mem_closure (continuous_shiftW hW s) (hrest u).1
    (mem_closure_D_cis _), hR u hu⟩

end IGBlueprint.Lib.N20_1
