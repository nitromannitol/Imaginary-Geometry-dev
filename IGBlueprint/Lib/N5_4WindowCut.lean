import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N37_3MushParams
import IGBlueprint.Lib.N15_1Simple

/-! An inner edge avoided by an earlier prefix and separating a later point is reached strictly between those two times. -/

set_option autoImplicit false
noncomputable section

open Set Topology Filter

namespace IGBlueprint.Lib.N5_4

/-- If an available prefix avoids the inner edge and a later point is
outside the closed cap image, the first edge cut lies strictly between. -/
theorem cap_cut_between {N : Nest} (hN : N.valid) {B : Launch} (hB : B.valid N)
    {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hpre : ∀ u ∈ Icc 0 s, c.run u ∉ B.embed '' N.inner.edge.trace)
    (hafter : c.run t ∉ B.embed '' closure (onSphere N.inner.inside)) :
    s < c.firstTime (B.embed '' N.inner.edge.trace) ∧
      c.firstTime (B.embed '' N.inner.edge.trace) < t := by
  let E := B.embed '' N.inner.edge.trace
  have hE := N4_1.isClosed_E hN hB
  have hlow : s < c.firstTime E := by
    by_contra hn
    rcases (N37_3.firstTime_le_iff hE c s).1 (le_of_not_gt hn) with hh | ⟨u,hu,he⟩
    · linarith
    · apply hpre u ⟨u.2.1,hu⟩
      rw [N1_2.run_eq_rep]
      exact he
  have hup : c.firstTime E < t := by
    by_contra hn
    have htr := N4_1.segment_trace_subset hN hB h0 hc
    change (c.part 0 (c.firstTime E)).trace ⊆ B.embed '' closure (onSphere N.inner.inside) at htr
    rw [N15_1.trace_part c le_rfl (N2_9.firstTime_nonneg c E) (N2_9.firstTime_le_one c E)] at htr
    exact hafter (htr ⟨t,⟨hs.trans hst.le,le_of_not_gt hn⟩,rfl⟩)
  exact ⟨hlow,hup⟩

open N37_3Mu N6_3Nest in
/-- An admissible shear whose inner norm is strictly below its radius
has no point on the inner edge. -/
theorem off_sheared_edge {p : ℚ × ℚ × ℕ × ℕ} {I : Set ℝ}
    (hp : GoodM I p.1 p.2.1 p.2.2.1) {z : ℂ}
    (hz : ‖shG p.1 ((p.2.1:ℝ)/p.2.2.1) p.2.2.2 z‖ < (p.2.2.1:ℝ)) :
    pt z ∉ (pNest p).inner.edge.trace := by
  have hR : (0:ℝ) < p.2.2.1 := Nat.cast_pos.2 hp.2.1
  have hε : 0 < (p.2.1:ℝ)/p.2.2.1 := div_pos hp.1 hR
  intro he
  change pt z ∈ (tCap p.1 ((p.2.1:ℝ)/p.2.2.1) p.2.2.2 p.2.2.1).edge.trace at he
  rw [tCap_trace hε.ne'] at he
  obtain ⟨q,hq,hqe⟩ := he
  obtain ⟨s,-,rfl⟩ := mem_arc_trace hq
  rw [shS_pt] at hqe
  have h := OnePoint.coe_injective hqe
  rw [← h,shG_shF hε.ne',norm_arcF hR.le] at hz
  exact lt_irrefl _ hz

end IGBlueprint.Lib.N5_4
