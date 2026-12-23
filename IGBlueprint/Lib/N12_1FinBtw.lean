import IGBlueprint.Lib.N12_1FinBet
import IGBlueprint.Lib.N9_4FinStep

/-!
# Node 12.1: the redraw between two shields as a chord in a composed chart

`between_reg`: the chart between two shields of a middle path is the composition of the chart of the
region behind the left shield and the chart of a region behind the right one. `redraw_lc`: for usable
pairs with the same stubs these charts agree at both ends up to symmetric maps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht Shield middle_side1 map_facts' simple_map' region_unique openTrace_simple)
open IGBlueprint.Lib.N7_3Fin (Side1 Walk Emb realPt_mem side1_incident realPt_zero realPt_inj start_mem finish_mem)
open IGBlueprint.Lib.N6_3 (stubSeq)

theorem between_reg {k : ℝ} (hk : ordinary k) {M L R : Curve} (hM : Middle M)
    (hL : Shield .left M L) (hR : Shield .right M R) (l r : ℝ)
    (htr : ∀ᵐ c ∂adjLaw k l r, c.trace ⊆ closure half) :
    ∃ (g G : SphereMap) (C : Set Sph), Reg .right L.trace g ∧ Reg .left C G ∧ g '' C = R.trace ∧
      betweenLaw L R (adjLaw k l r) = inChart (g ∘ G) (adjLaw k l r) := by
  have hp := (side1_incident (hL.walk hM) hL.simple hL.chord.2.1).2
  set p := incident L Side.left.opp.sign
  set g := p.chart
  have hg := hp.emb
  set K := g '' closure half with hK
  have hKc : IsCompact K := isClosed_closure.isCompact.image_of_continuousOn hg.cont
  have hBK : R.trace ⊆ K := by
    rw [hK, ← N9_3Fin.S1.closure_dom hp]
    exact hR.sub.trans (hL.far hM hp)
  set j := InverseOn g (closure half) with hj
  have hjc : ContinuousOn j K :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hg.cont hg.inj
  have hjs : ∀ q ∈ K, j q ∈ closure half ∧ g (j q) = q := fun q hq => N14_1.inverseOn_spec hq
  have hjg : ∀ q ∈ closure half, j (g q) = q := fun q hq =>
    hg.inj (hjs _ ⟨q, hq, rfl⟩).1 hq (hjs _ ⟨q, hq, rfl⟩).2
  have hji : InjOn j K := fun a ha b hb h => by rw [← (hjs a ha).2, ← (hjs b hb).2, h]
  obtain ⟨m1, m2, m3⟩ := map_facts' hKc hBK hjc
  set B' := R.map j with hB'
  have hs' : B'.Simple := simple_map' hKc hR.simple hBK hjc hji
  have hst : B'.start = pt 0 := by
    rw [m1, hR.chord.1]
    conv_lhs => rw [← hp.ends.1]
    exact hjg _ N17_2Chart.pt_zero_mem
  have hfi : B'.finish = pole := by
    rw [m2, hR.chord.2.1]
    conv_lhs => rw [← hp.ends.2]
    exact hjg _ N17_2Chart.pole_mem
  have hsub : B'.trace ⊆ closure half := by
    rw [m3]
    rintro _ ⟨q, hq, rfl⟩
    exact (hjs q (hBK hq)).1
  have hoff : Disjoint B'.trace Side.left.physicalRay := by
    refine disjoint_left.2 ?_
    rintro _ hq ⟨x, hx, rfl⟩
    rw [m3] at hq
    obtain ⟨b, hb, hbq⟩ := hq
    have h1 : g (realPt x) = b := by rw [← hbq]; exact (hjs b (hBK hb)).2
    have h2 : g (realPt x) ∈ L.trace := hp.right (le_of_lt hx)
    have h3 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
    rcases hL.meet hM hR (h1 ▸ h2) hb with h | h
    · rw [← h1, ← hp.ends.1, ← realPt_zero] at h
      exact h3 (realPt_inj (hg.inj (realPt_mem x) (realPt_mem 0) h))
    · rw [← h1, ← hp.ends.2] at h
      exact OnePoint.coe_ne_infty _ (hg.inj (realPt_mem x) N17_2Chart.pole_mem h)
  have hq := (side1_incident (s := Side.right) ⟨hst, hsub, hoff⟩ hs' hfi).2
  set q := incident B' Side.right.opp.sign
  have himg : g '' B'.trace = R.trace := by
    rw [m3]
    ext y
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [(hjs b (hBK hb)).2]; exact hb
    · intro hy
      exact ⟨j y, ⟨y, hy, rfl⟩, (hjs y (hBK hy)).2⟩
  refine ⟨g, q.chart, B'.trace, side1_reg hp, side1_reg hq, himg, ?_⟩
  have h0 : (g ∘ q.chart) (pt 0) = pt 0 := by
    rw [Function.comp_apply, hq.ends.1]
    exact hp.ends.1
  have h1 : bank (g ∘ q.chart) .left = L.openTrace := by
    rw [bank, image_comp]
    have h1 := hq.base
    rw [Pocket.base, bank, hq.side] at h1
    rw [show q.chart '' Side.left.physicalRay = _ from h1]
    exact N9_3Fin.S1.bank_opp hp
  have h2 : bank (g ∘ q.chart) .right = R.openTrace := by
    rw [bank, image_comp]
    have h1 := N9_3Fin.S1.bank_opp hq
    rw [bank] at h1
    rw [h1, openTrace_simple hs', openTrace_simple hR.simple,
      (hg.inj.mono hsub).image_sdiff_subset (by
        rintro x (rfl | rfl)
        exacts [start_mem B', finish_mem B']), himg, image_pair, hst, hfi, hp.ends.1, hp.ends.2,
      hR.chord.1, hR.chord.2.1]
  have hf : Emb (g ∘ q.chart) := hg.comp hq.emb
  have hbet : IsBetween L R ((g ∘ q.chart) '' half) (g ∘ q.chart) := by
    refine ⟨?_, ?_, ?_, h1, h2⟩
    · rw [hL.chord.1, hL.chord.2.1]
      exact hf.strip h0
    · rw [hR.chord.1, hL.chord.1]
    · rw [hR.chord.2.1, hL.chord.2.1]
  refine ChartChoice.betweenLaw_eq hbet hL.chord.2.1 (fun U' g' hg' => ?_)
    (ChartChoice.adjLaw_dil hk.1 l r) htr
  have hs := hg'.1
  rw [hL.chord.1, hL.chord.2.1] at hs
  refine region_unique hs (hf.strip h0) fun s => ?_
  cases s
  · rw [hg'.2.2.2.1, h1]
  · exact hg'.2.2.2.2.trans h2.symm

/-- The same trace near both ends. -/
def Near2 (A B : Set Sph) : Prop := Near (pt 0) A B ∧ Near pole A B

/-- **The charts of redraws between shields with the same ends**, beside two middle paths. -/
theorem shield_lc {k : ℝ} (hk : ordinary k) {S T : Shields} {M M' : Curve} (hM : Middle M)
    (a1 : Shield .left M S.1) (a2 : Shield .right M S.2) (hM' : Middle M') (a1' : Shield .left M' T.1)
    (a2' : Shield .right M' T.2) (h1 : Near2 S.1.trace T.1.trace) (h2 : Near2 S.2.trace T.2.trace) :
    ∃ f f' : SphereMap, Cht f ∧ Cht f' ∧ LC2 f f' ∧ f (pt 0) = pt 0 ∧ f pole = pole ∧ f' (pt 0) = pt 0 ∧
      f' pole = pole ∧
      N9_4Fin.rd k S = inChart f (adjLaw k (avoid k) (avoid k)) ∧
      N9_4Fin.rd k T = inChart f' (adjLaw k (avoid k) (avoid k)) := by
  obtain ⟨g, G, C, b1, b2, b3, b4⟩ := between_reg hk hM a1 a2 _ _ (N9_4Fin.adj_sub hk)
  obtain ⟨g', G', C', b1', b2', b3', b4'⟩ := between_reg hk hM' a1' a2' _ _ (N9_4Fin.adj_sub hk)
  have hid : Cht id := Emb.id.cht
  have c1 : LC2 g g' := by
    have := Reg.lc2 hid hid (LC2.refl id) b1 b1' (by simpa using h1.1) (by simpa using h1.2)
    simpa using this
  have c2 : LC2 (g ∘ G) (g' ∘ G') := Reg.lc2 b1.cht b1'.cht c1 b2 b2'
    (by rw [b1.zero, b3, b3']; exact h2.1) (by rw [b1.inf, b3, b3']; exact h2.2)
  refine ⟨_, _, b1.cht.comp b2.cht, b1'.cht.comp b2'.cht, c2, ?_, ?_, ?_, ?_, b4, b4'⟩
  · rw [Function.comp_apply, b2.zero, b1.zero]
  · rw [Function.comp_apply, b2.inf, b1.inf]
  · rw [Function.comp_apply, b2'.zero, b1'.zero]
  · rw [Function.comp_apply, b2'.inf, b1'.inf]

/-- **The charts of redraws between usable shields with the same ends.** -/
theorem redraw_lc {k : ℝ} (hk : ordinary k) {S T : Shields} (hS : usable S) (hT : usable T)
    (h1 : Near2 S.1.trace T.1.trace) (h2 : Near2 S.2.trace T.2.trace) :
    ∃ f f' : SphereMap, Cht f ∧ Cht f' ∧ LC2 f f' ∧ f (pt 0) = pt 0 ∧ f pole = pole ∧ f' (pt 0) = pt 0 ∧
      f' pole = pole ∧
      N9_4Fin.rd k S = inChart f (adjLaw k (avoid k) (avoid k)) ∧
      N9_4Fin.rd k T = inChart f' (adjLaw k (avoid k) (avoid k)) := by
  obtain ⟨M, hM, a1, a2⟩ := usable_shields hS
  obtain ⟨M', hM', a1', a2'⟩ := usable_shields hT
  exact shield_lc hk hM a1 a2 hM' a1' a2' h1 h2

end IGBlueprint.Lib.N12_1Fin
