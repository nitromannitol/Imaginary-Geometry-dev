import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_StripEdges
import IGBlueprint.Lib.N9_3_ShieldOrder

set_option autoImplicit false

/-! 9.3/52. Pull the second shield back through a strip chart. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

theorem PullShield {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole) {R : Curve}
    (hr : halfChord R) (hs : R.Simple)
    (ht : R.trace ⊆ closure U) (hd : Disjoint R.trace (bank f .left)) :
    ∃ S : Curve, halfChord S ∧ S.Simple ∧ Disjoint S.trace Side.left.physicalRay ∧
      f '' S.openTrace = R.openTrace := by
  obtain ⟨himg, _, hgc, hinv⟩ := StripEdges hf
  set g := InverseOn f (closure half) with hg
  have hKc : IsCompact (closure U) := isClosed_closure.isCompact
  have hfg : ∀ y ∈ closure U, g y ∈ closure half ∧ f (g y) = y := by
    intro y hy
    rw [← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hinv z hz]
    exact ⟨hz, rfl⟩
  have hginj : InjOn g (closure U) := by
    intro a ha b hb h
    rw [← (hfg a ha).2, ← (hfg b hb).2, h]
  have htr : (R.map g).trace = g '' R.trace := N7_3Base.curve_trace_map hKc hgc ht
  have hrun : ∀ t : ℝ, R.run t ∈ R.trace → t ∈ unitInterval → R.run t ∈ closure U :=
    fun t h _ => ht h
  have h0U : R.run 0 ∈ closure U := ht ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h1U : R.run 1 ∈ closure U := ht ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hg0 : g (pt 0) = pt 0 := by
    have h := hinv (pt 0) (by simpa [realPt] using N4_5J.realPt_mem_closure 0)
    rwa [hf.1.2.1] at h
  have hgp : g pole = pole := by
    have h := hinv pole N1_1.pole_mem_closure_half
    rwa [hf.1.2.2] at h
  have hS : (R.map g).Simple := N7_3Base.curve_simple_map hs hKc hgc ht hginj
  have hsubH : (R.map g).trace ⊆ closure half := by
    rw [htr]
    rintro _ ⟨y, hy, rfl⟩
    exact (hfg y (ht hy)).1
  have hends : (R.map g).start = pt 0 ∧ (R.map g).finish = pole := by
    have e := N17_2Chart.map_eq hKc ht hgc
    refine ⟨?_, ?_⟩
    · rw [e, N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
      show g (R.rep 0) = pt 0
      rw [show R.rep 0 = pt 0 from (N1_2.run_eq_rep R 0).symm.trans hr.1, hg0]
    · rw [e, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
      show g (R.rep 1) = pole
      rw [show R.rep 1 = pole from (N1_2.run_eq_rep R 1).symm.trans hr.2.1, hgp]
  have hSh : halfChord (R.map g) := ⟨hends.1, hends.2, hsubH⟩
  have hopen : ∀ c : Curve, halfChord c → c.Simple → c.openTrace = c.trace \ {pt 0,pole} := by
    intro c hc hcs
    refine subset_antisymm ?_ ?_
    · intro q hq
      refine ⟨image_mono Ioo_subset_Icc_self hq, ?_⟩
      have h := openTrace_ne_ends hc hcs hq
      rintro (e | e)
      · exact h.1 e
      · exact h.2 (mem_singleton_iff.1 e)
    · rintro q ⟨⟨t, htI, rfl⟩, hq⟩
      refine ⟨t, ⟨lt_of_le_of_ne htI.1 ?_, lt_of_le_of_ne htI.2 ?_⟩, rfl⟩
      · rintro rfl; exact hq (Or.inl hc.1)
      · rintro rfl; exact hq (Or.inr hc.2.1)
  refine ⟨R.map g, hSh, hS, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro q hq hqr
    rw [htr] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    have h1 : f (g y) ∈ bank f .left := mem_image_of_mem f hqr
    rw [(hfg y (ht hy)).2] at h1
    exact Set.disjoint_left.1 hd hy h1
  · rw [hopen _ hSh hS, hopen R hr hs, htr]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨y, hy, rfl⟩, hne⟩, rfl⟩
      rw [(hfg y (ht hy)).2]
      refine ⟨hy, fun h => hne ?_⟩
      rcases h with h | h
      · left; rw [h, hg0]
      · right; rw [mem_singleton_iff.1 h, hgp]; rfl
    · rintro y ⟨hy, hne⟩
      refine ⟨g y, ⟨mem_image_of_mem g hy, fun h => hne ?_⟩, (hfg y (ht hy)).2⟩
      have e := (hfg y (ht hy)).2
      rcases h with h | h
      · left; rw [← e, h, hf.1.2.1]
      · right; rw [mem_singleton_iff, ← e, mem_singleton_iff.1 h, hf.1.2.2]

end IGBlueprint.Lib.N9_3
