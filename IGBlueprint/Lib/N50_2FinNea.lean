import IGBlueprint.Lib.N50_2FinSwt
import IGBlueprint.Lib.N4_1Chain

/-!
# Node 50.2: labels which are swallowed at the same time

`near_label`: if the stage swallows `y` at the time `t` and is not at `y` then, the points close to `y` are swallowed at the same time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)

theorem hull_fill {b : Stage} (hb : b ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) : b.toDrive.hull t = InteractingSLE.fillH (b.track t) :=
  N4_1Chain.trace_hull hb.2.2.1.1 hb.2.2.2 (N2_5.continuous_eta_of_generated hb.1) hb.1 (S := t) (by rw [hb.2.1]; exact le_top) le_rfl (Or.inr ht)

theorem hull_zero' {b : Stage} (hb : b ∈ GoodSt) : b.toDrive.hull 0 = ∅ := by
  unfold Drive.hull
  rw [NNReal.coe_zero]
  exact QuantumZipper.RS.fwdHull_zero_eq_empty (contRd hb.2.2.1.1)

theorem closed_track {b : Stage} (hb : b ∈ GoodSt) (t : ℝ≥0) : IsClosed (b.track t) :=
  (isCompact_Icc.image (N2_5.continuous_eta_of_generated hb.1)).isClosed

/-- **Points close to a label are swallowed at the same time.** -/
theorem near_label {b : Stage} (hb : b ∈ GoodSt) {y : ℂ} (hy : y ∈ H) {t : ℝ≥0} (ht : swE y b = t) (hne : b.η t ≠ y) :
    ∃ ε > 0, ∀ y' ∈ ball y ε, y' ∈ H ∧ swE y' b = t := by
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life := fun s => by rw [hb.2.1]; exact ENNReal.coe_lt_top
  have hno : ∀ s < t, y ∉ b.toDrive.hull s := fun s hs h => by
    have h1 : swE y b ≤ s := sInf_le ⟨s, ⟨hlt s, h⟩, rfl⟩
    rw [ht] at h1
    exact absurd hs (not_lt.2 (by exact_mod_cast h1))
  have hmem : y ∈ b.toDrive.hull t := by
    obtain ⟨s, hs, e⟩ := swE_mem hy hb.2.2.1.1 (show swE y b ≠ ⊤ by rw [ht]; exact ENNReal.coe_ne_top)
    have : t = s := by rw [ht] at e; exact_mod_cast e
    rw [this]; exact hs.2
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, hull_zero' hb] at hmem
    exact hmem
  have hyt : y ∉ b.track t := by
    rintro ⟨s, hs, e⟩
    rcases hs.2.eq_or_lt with h | h
    · exact hne (h ▸ e)
    · rcases eq_or_ne s 0 with h0 | h0
      · have h1 : b.η 0 = 0 := hb.1.1.1
        rw [h0, h1] at e
        rw [← e] at hy
        exact lt_irrefl (0 : ℝ) hy
      · refine hno s h ?_
        rw [hull_fill hb (pos_iff_ne_zero.2 h0)]
        exact InteractingSLE.mem_fillH_of_mem_closure hy (subset_closure ⟨s, ⟨zero_le, le_rfl⟩, e⟩)
  have ho : IsOpen (H \ b.track t) := (isOpen_lt continuous_const Complex.continuous_im).sdiff (closed_track hb t)
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 ho y ⟨hy, hyt⟩
  have hiff : ∀ y' ∈ ball y ε, ∀ s : ℝ≥0, 0 < s → s ≤ t → (y' ∈ b.toDrive.hull s ↔ y ∈ b.toDrive.hull s) := by
    intro y' hy' s hs hst
    have hsub : b.track s ⊆ b.track t := image_mono (Icc_subset_Icc_right hst)
    have hc : ball y ε ⊆ H \ closure (b.track s) := fun w hw => by
      rw [(closed_track hb s).closure_eq]
      exact ⟨(hB hw).1, fun h => (hB hw).2 (hsub h)⟩
    have hK : IsPreconnected (ball y ε) := (convex_ball y ε).isPreconnected
    have e : connectedComponentIn (H \ closure (b.track s)) y' = connectedComponentIn (H \ closure (b.track s)) y :=
      (connectedComponentIn_eq (hK.subset_connectedComponentIn (mem_ball_self hε) hc hy')).symm
    rw [hull_fill hb hs]
    unfold InteractingSLE.fillH
    have h1 := hc hy'
    have h2 := hc (mem_ball_self hε)
    constructor
    · rintro ⟨-, h | h⟩
      · exact absurd h h1.2
      · exact ⟨hy, Or.inr (e ▸ h)⟩
    · rintro ⟨-, h | h⟩
      · exact absurd h h2.2
      · exact ⟨h1.1, Or.inr (e ▸ h)⟩
  refine ⟨ε, hε, fun y' hy' => ⟨(hB hy').1, le_antisymm (sInf_le ⟨t, ⟨hlt t, (hiff y' hy' t ht0 le_rfl).2 hmem⟩, rfl⟩) (le_sInf ?_)⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  by_contra hcon
  have hut : u < t := by exact_mod_cast not_le.1 hcon
  rcases eq_or_ne u 0 with h0 | h0
  · have := hu.2
    rw [h0, hull_zero' hb] at this
    exact this
  · exact hno u hut ((hiff y' hy' u (pos_iff_ne_zero.2 h0) hut.le).1 hu.2)

end IGBlueprint.Lib.N50_2Fin
