import IGBlueprint.S43Matching
import IGBlueprint.S44Order
import IGBlueprint.Lib.N46_1DiskGood
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N43_3Fin

/-! # 46.1, piece `disk_at`: the disk picture at a fixed point

For a fixed point `z` of the half plane and the disk field of the critical pair, the two arms from `z`
bound a disk, which is the past of the chordal flow line at `z` (44.3, with 43.3 for the start of the
arms and 43.4 for their only meeting). The arms are existential in `ChartPicture`: at a point of the
chart which depends on the walls only the set of good data is measurable, not a chosen pair. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

theorem critical_adjacent_filling {K : ℝ} (hK : 8 ≤ K) :
    (criticalPair K).filling K ∧ (criticalPair K).nonneg ∧ (criticalPair K).twoEnded K := by
  have h0 : 0 ≤ crit K := by unfold crit; linarith
  have h2 : -2 < crit K := by linarith
  have hc : ∀ (s : Side) (r : ℝ), 0 ≤ r → (criticalPair K).cum s r = crit K := by
    intro s r hr
    unfold criticalPair
    rw [IGBlueprint.Lib.N3_2.cum_adjacent_side _ _ s hr]
    cases s <;> rfl
  have hl : (criticalPair K).legal :=
    ⟨IGBlueprint.Lib.N3_2.ordered_adj _ _, fun s r hr => by rw [hc s r hr]; exact h2⟩
  refine ⟨⟨hl, fun s r hr => (hc s r hr).le⟩, fun s r hr => by rw [hc s r hr]; exact h0,
    hl, fun s r hr => ?_⟩
  rw [hc s r hr]
  unfold crit avoid
  linarith

/-- The disk picture at a fixed point, for the disk field. -/
theorem disk_fixed (K : ℝ) (hK : 8 ≤ K)
    (h434 : type_of% @IGBlueprint.n43_4) (h44 : type_of% @IGBlueprint.n44_3) (z : ℂ) (hz : z ∈ H) :
    ∀ᵐ g ∂(criticalPair K).field K,
      (graphPath K (criticalPair K) g).trace = closure half ∧
      ChartPicture z (graphPath K (criticalPair K) g) (matchingPair K (criticalPair K) z g).1.path
        (matchingPair K (criticalPair K) z g).2.path := by
  obtain ⟨hfill, hnn, htwo⟩ := critical_adjacent_filling hK
  obtain ⟨f, a, b, hf⟩ := IGBlueprint.Lib.N43_3Fin.exists_strip
  have hb : Bornology.IsBounded (points dWin) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    show interior D ⊆ Metric.ball 0 1
    exact interior_subset
  have h3 := (IGBlueprint.Lib.N43_3Fin.n43_3 K (criticalPair K) dWin a b f z ∅ hK htwo hz hb hf).2.2.2.2
  have h4 := h434 K (criticalPair K) z z hK htwo hz hz
  obtain ⟨⟨hconc, hproj, hbet⟩, -⟩ := h44 K (criticalPair K) dWin a b f hK hfill hnn hb hf
  have heq := hproj.2.2.2 hfill
  have htr := hconc.1.2.2.1
  filter_upwards [h3, h4, hbet z hz, heq.1, htr] with g g3 g4 gb ge gt
  refine ⟨ge ▸ gt.2.2, ?_⟩
  obtain ⟨-, hL, hR, hLs, hRs, -, hcross, hJ, hfr, hth, ht⟩ := gb
  set q := matchingPair K (criticalPair K) z g with hq
  have hsub : openingSide q ⊆ half := inter_subset_left
  have hin : q.1.path.trace ⊆ closure half ∧ q.2.path.trace ⊆ closure half := by
    have h := frontier_subset_closure.trans (closure_mono hsub)
    rw [hfr] at h
    exact ⟨fun y hy => h (Or.inl (Or.inr hy)), fun y hy => h (Or.inr hy)⟩
  have hstart : ∀ (s : Side) (c : Curve), c.trace ⊆ closure half →
      (c.map f).start = f (pt z) → c.start = pt z := by
    intro s c hc hs
    have hz' : pt z ∈ closure half := subset_closure (mem_image_of_mem pt hz)
    have hcs : c.start ∈ closure half := hc ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hcont : ContinuousOn f (closure half) := hf.1.1.2
    rw [IGBlueprint.Lib.N7_3Base.curve_start_map isClosed_closure.isCompact hcont hc] at hs
    exact hf.2 hcs hz' hs
  have s1 : q.1.path.start = pt z := hstart Side.left _ hin.1 (g3 Side.left).2.2.2.1
  have s2 : q.2.path.start = pt z := hstart Side.right _ hin.2 (g3 Side.right).2.2.2.1
  have hmeet : q.1.path.trace ∩ q.2.path.trace = {pt z} := by
    have h := (g4 Side.left).1
    rw [if_pos rfl] at h
    exact h
  rw [← ge]
  exact ⟨openingSide q, s1, s2, hL, hR, hLs, hRs, hmeet, hcross, hJ, hsub, hfr, hth, ht⟩

end IGBlueprint.Lib.N46_1
