import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N3_2FreeLaw
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_HitSet
import IGBlueprint.Lib.N9_3_ClosedBank
import IGBlueprint.Lib.N9_3_BetweenChosen
import IGBlueprint.Lib.N3_2Joint

set_option autoImplicit false

/-! 9.3/62. The redraw misses a small disk when the shield avoids a larger one. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base

theorem RedrawRadius {k : ℝ} (hk : ordinary k) {B C a : ℝ}
    (hC : 0 < C) (ha : 0 < a)
    (hstrip : ∀ (w : Word) (s : Side), w.ready →
    (∀ t, 0 ≤ t → avoid k ≤ w.cum s t) →
    (∀ t, 0 ≤ t → w.cum s.opp t ≤ B) →
    ∀ (f : SphereMap) (U : Region), Extended f half U → U ⊆ half →
    ∀ (x : ℂ) (v r : ℝ), 0 < v → v < r/4 → pt x ∉ U →
    Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay) →
    (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤ C * (v/r)^a)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/4)) {s : Side} {x : ℝ} (hx : x ∈ s.opp.ray)
    (ht : avoid k ≤ B) {p : Profile} (ho : p.one = none) {M : Curve} {W : Walks}
    (hm : Middle M) (hl : SafeWalks .left M W.1) (hr : SafeWalks .right M W.2)
    (hd : shield (WalkSide s W) ∉ N9_2.approaches x (q^2)) :
    p.redraw k (shields W) (N9_2.approaches x (q^3)) ≤ ENNReal.ofReal (C*q^a) := by
  obtain ⟨U, hUh, hb⟩ := BetweenChosen hm hl hr
  set L := shield W.1 with hL
  set R := shield W.2 with hR
  set f := betweenChart L R with hfdef
  have hL0 : L.start = pt 0 := hl.2.1.1
  have hL1 : L.finish = pole := hl.2.1.2.1
  have hf : StripChart f U (pt 0) pole := hL0 ▸ hL1 ▸ hb.1
  have hav : -2 < avoid k := by
    have h := hk.1
    unfold avoid
    linarith
  set w := Word.adjacent (avoid k) (avoid k) with hw
  have he : ∀ s : Side, p.redrawWeight k s = avoid k := fun s => if_pos (Or.inl ho)
  have hred : p.redraw k (shields W) = (adjLaw k (avoid k) (avoid k)).map (fun c => c.map f) := by
    unfold Profile.redraw
    rw [he, he]
    rfl
  have hgood := N3_2.good_adjacent (k := k) hk hav hav
  have hmeas : AEMeasurable (fun c : Curve => c.map f) (adjLaw k (avoid k) (avoid k)) :=
    N17_2Chart.aemeasurable_map isClosed_closure.isCompact hf.1.1.2
      (hgood.mono fun c hc => hc.2.2.2)
  have hA : MeasurableSet (N9_2.approaches x (q^3)) := HitSet x (q^3 * |x|)
  rw [hred, Measure.map_apply_of_aemeasurable hmeas hA]
  haveI := N3_2.prob_adj hk.1 (avoid k) (avoid k)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Side.ray] at hx
  have hax : 0 < |x| := abs_pos.2 hx0
  have hq0 : 0 < q := hq.1
  have hcum : ∀ (d : Side) (t : ℝ), 0 ≤ t → w.cum d t = avoid k := by
    intro d t htt
    rw [hw, N3_2.cum_adjacent_side _ _ _ htt]
    cases d <;> rfl
  have hready : w.ready := by
    refine N5_2.ready_of_legal ⟨N3_2.ordered_adj _ _, fun d t htt => ?_⟩
    rw [hcum d t htt]
    exact hav
  have hv : 0 < q^3 * |x| := by positivity
  have hvr : q^3 * |x| < q^2 * |x| / 4 := by
    have h : 0 < q^2 * |x| := by positivity
    have h4 : q < 1/4 := hq.2
    nlinarith
  have hxU : pt (x:ℂ) ∉ U := by
    intro h
    have h1 := N6_6.mem_of_pt_mem_half (hUh h)
    simp [QuantumZipper.H] at h1
  have hS : (shield (WalkSide s W)).start = pt 0 ∧ (shield (WalkSide s W)).finish = pole ∧
      bank f s = (shield (WalkSide s W)).openTrace := by
    cases s
    · exact ⟨hL0, hL1, hb.2.2.2.1⟩
    · exact ⟨hr.2.1.1, hr.2.1.2.1, hb.2.2.2.2⟩
  have hsub : f '' closure s.physicalRay ⊆ (shield (WalkSide s W)).trace := by
    refine (ClosedBank hf s).trans (union_subset ?_ ?_)
    · rw [hS.2.2]
      exact image_mono Ioo_subset_Icc_self
    · rintro z (h | h)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h ▸ hS.1⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, (mem_singleton_iff.1 h) ▸ hS.2.1⟩
  have hdis : Disjoint (pt '' Metric.ball (x:ℂ) (q^2 * |x|))
      (f '' closure s.opp.opp.physicalRay) := by
    have e : s.opp.opp = s := by cases s <;> rfl
    rw [e, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ h
    exact hd ⟨z, hsub h, hz⟩
  have h := hstrip w s.opp hready (fun t htt => (hcum _ t htt).ge)
    (fun t htt => (hcum _ t htt).trans_le ht) f U hf.1.1 hUh (x:ℂ) _ _ hv hvr hxU hdis
  have e : q^3 * |x| / (q^2 * |x|) = q := by
    field_simp
  rw [e] at h
  exact h

end IGBlueprint.Lib.N9_3
