import IGBlueprint.Lib.N72_7FinAbdDom
import IGBlueprint.Lib.N72_7FinAbdPoc

/-!
# Node 72.7, `AbkNew`: the part `AbkDom`

`abkDom`: the domains and the pocket of the free point at the time of the cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Abk
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_3Fin.Lap (em_cont)
open IGBlueprint.Lib.N47_2Fin (Whole)

namespace Abd

/-- Small places go near `α`. -/
theorem small_place {r : Radial} {τ : ℝ≥0} {α g : ℝ} (h : Fr r.W τ α g) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < κ → Gg r τ z ∈ ex '' hb α ε := by
  obtain ⟨κ, hκ, h1⟩ := Metric.continuousWithinAt_iff.1 ((em_cont h.gen (T := τ)) 0 (by simp)) ε hε
  refine ⟨κ, hκ, fun z hz hn => ⟨pt (N72_3Fin.Lap.em r.W τ z), ⟨_, ⟨?_, ?_⟩, rfl⟩, rfl⟩⟩
  · exact (N23_1.radialCoverInv_spec h.gen.cont (h.gen.gen0 τ)).2.2.1 (N72_3Fin.Lap.em_nonneg hz)
  · have := h1 (x := z) hz (by rwa [dist_zero_right])
    rwa [h.zero, dist_eq_norm] at this

/-- Images of places are in the closed domain. -/
theorem adh_dom {r : Radial} {τ : ℝ≥0} {α g : ℝ} (h : Fr r.W τ α g) {z : ℂ} (hz : 0 ≤ z.im) : Gg r τ z ∈ closure (pt '' r.dom τ) := by
  have h1 : z ∈ closure {z : ℂ | 0 < z.im} := by rw [Complex.closure_setOfPred_lt_im]; exact hz
  have h0 : {z : ℂ | 0 < z.im} ⊆ {z | 0 ≤ z.im} := fun w hw => by have h3 : 0 < w.im := hw; exact h3.le
  have h2 := (((gg_cont (τ := τ) h.gen) z hz).mono h0).mem_closure_image h1
  refine closure_mono (image_mono ?_) (image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h2, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  exact gg_mem h.gen hw

end Abd

open Abd

/-- **The domains and the pocket.** -/
theorem abkDom : AbkDom := by
  intro r τ α g hw h _
  have hA := h.gen
  obtain ⟨ε₀, hε₀, z₀, hz₀, κ, hκ, hfree⟩ := free_pt hw h
  refine ⟨ε₀, hε₀, z₀, hz₀, fun ε hε => ?_⟩
  obtain ⟨κ', hκ', hsm⟩ := small_place h hε
  refine ⟨min κ (min (κ' / 4) (1 / 12)), lt_min hκ (lt_min (by positivity) (by norm_num)), fun η y σ hη hy e _ hn hf hl => ?_⟩
  obtain ⟨ξ, hξ, hl⟩ := hl
  set ρ := min κ (min (κ' / 4) (1 / 12)) with hρ
  have h1 : ρ ≤ κ := min_le_left _ _
  have h2 : ρ ≤ κ' / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ρ ≤ 1 / 12 := (min_le_right _ _).trans (min_le_right _ _)
  have hρ0 : 0 < ρ := hη.1.trans hη.2
  have hη2 : η ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη.1, by linarith [hη.2]⟩
  have hn2 : ∀ u ≤ σ, ‖cv (r.rest τ) u‖ < 1 / 2 := fun u hu => (hn u hu).trans_le (by linarith)
  have hne : ∀ u ≤ σ, cv (r.rest τ) u ≠ (η : ℂ) := fun u hu => by
    rcases hu.eq_or_lt with rfl | hu
    · rw [hl]; exact fun h4 => hξ.1.ne' (Complex.ofReal_injective h4)
    · exact hf u hu η ⟨le_rfl, hη2.2.le⟩
  obtain ⟨M, hM, hM3, hfull⟩ := pocket hw h h3 hη hy e hn hne hξ.1 hl
  have htip : ∀ u ∈ Icc τ (τ + σ), ∃ v ≤ σ, pt (r.tip u) = Gg r τ (cv (r.rest τ) v) := fun u hu =>
    ⟨u - τ, tsub_le_iff_left.2 hu.2, by
      have := tip_gg hA (τ := τ) (u - τ)
      rw [add_tsub_cancel_of_le hu.1] at this
      rw [this]; rfl⟩
  refine ⟨M, fun s' hs => before_cut hw h hη2 hy e hn2 hf hs, hfree σ fun u hu => (hn u hu).trans_le h1, fun ht => ?_, hM, hfull, ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [hw.arc_trace] at ht
    obtain ⟨p, hp, e'⟩ := ht
    exact off_y h hη2 hy e hn2 hne (OnePoint.coe_injective e' ▸ hp)
  · have hK : IsCompact (closedBall (0 : ℂ) (3 * ρ) ∩ {z | 0 ≤ z.im}) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hKc : IsClosed (Gg r τ '' (closedBall (0 : ℂ) (3 * ρ) ∩ {z | 0 ≤ z.im})) :=
      (hK.image_of_continuousOn (OnePoint.continuous_coe.comp_continuousOn ((gg_cont hA).mono inter_subset_right))).isClosed
    have hMK : M ⊆ closedBall (0 : ℂ) (3 * ρ) ∩ {z | 0 ≤ z.im} := fun z hz => ⟨by rw [mem_closedBall_zero_iff]; exact hM3 z hz, (hM.up z hz).1.le⟩
    refine (closure_minimal (image_mono hMK) hKc).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    have := mem_closedBall_zero_iff.1 hz.1
    exact hsm z hz.2 (by linarith)
  · obtain ⟨v, hv, h4⟩ := htip u hu
    rw [h4]; exact hsm _ (cv_nn' hA v) (by linarith [hn v hv])
  · obtain ⟨v, -, h4⟩ := htip u hu
    rw [h4]; exact adh_dom h (cv_nn' hA v)

end IGBlueprint.Lib.N72_7Fin
