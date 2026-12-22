import IGBlueprint.Lib.N27_4_PrefixUnique
import IGBlueprint.Lib.N27_4_WindowTip

/-! The track up to a time determines the driver up to it (Node 27.4, card 178). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- Two interior simple curves with the same track up to `t` run through it in the same order. -/
theorem link_clock {a b : Stage} (ha : InnerStage a) (hb : InnerStage b) {t : ℝ≥0}
    (he : a.track t = b.track t) {u : ℝ≥0} (hu : u ≤ t) :
    ∃ v ≤ t, a.η u = b.η v ∧ a.track u = b.η '' Icc 0 v := by
  have ca := N2_5.continuous_eta_of_generated ha.1
  have cb := N2_5.continuous_eta_of_generated hb.1
  have ja := eta_injective_of_simple ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1
  have jb := eta_injective_of_simple hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1
  have hb1 : Topology.IsClosedEmbedding fun v : Icc (0 : ℝ≥0) t => b.η v :=
    (cb.comp continuous_subtype_val).isClosedEmbedding (jb.comp Subtype.val_injective)
  have hex : ∀ x : Icc (0 : ℝ≥0) t, ∃ v : Icc (0 : ℝ≥0) t, b.η v = a.η x := fun x => by
    obtain ⟨v, hv, h⟩ := he.subset ⟨x, x.2, rfl⟩
    exact ⟨⟨v, hv⟩, h⟩
  choose f hf using hex
  have cf : Continuous f := by
    refine hb1.isEmbedding.continuous_iff.2 ?_
    have e : (fun v : Icc (0 : ℝ≥0) t => b.η v) ∘ f = fun v : Icc (0 : ℝ≥0) t => a.η v :=
      funext hf
    rw [e]
    exact ca.comp continuous_subtype_val
  have h0m : (0 : ℝ≥0) ∈ Icc (0 : ℝ≥0) t := ⟨le_rfl, zero_le⟩
  have f0 : f ⟨0, h0m⟩ = ⟨0, h0m⟩ := by
    refine Subtype.ext (jb ?_)
    rw [hf]
    change a.η 0 = b.η 0
    rw [ha.1.1.1, hb.1.1.1]
  let g : ℝ≥0 → ℝ≥0 := fun v => (f (projIcc 0 t zero_le v) : ℝ≥0)
  have hg : ∀ v (hv : v ∈ Icc (0 : ℝ≥0) t), g v = f ⟨v, hv⟩ := fun v hv => by
    change ((f (projIcc 0 t zero_le v) : Icc (0 : ℝ≥0) t) : ℝ≥0) = _
    rw [projIcc_of_mem _ hv]
  have cg : Continuous g := continuous_subtype_val.comp (cf.comp continuous_projIcc)
  have g0 : g 0 = 0 := by
    rw [hg 0 h0m, f0]
  have ig : InjOn g (Icc 0 t) := fun x hx y hy h => by
    rw [hg x hx, hg y hy] at h
    have h1 : f ⟨x, hx⟩ = f ⟨y, hy⟩ := Subtype.ext h
    have h2 : a.η x = a.η y := by
      rw [← hf ⟨x, hx⟩, ← hf ⟨y, hy⟩, h1]
    exact ja h2
  have mg : StrictMonoOn g (Icc 0 t) :=
    cg.continuousOn.strictMonoOn_of_injOn_Icc zero_le (by rw [g0]; exact zero_le) ig
  have hum : u ∈ Icc (0 : ℝ≥0) t := ⟨zero_le, hu⟩
  have him : g '' Icc 0 u = Icc 0 (g u) := by
    have h1 := cg.continuousOn.image_Icc_of_monotoneOn (show (0 : ℝ≥0) ≤ u from zero_le)
      (mg.monotoneOn.mono (Icc_subset_Icc_right hu))
    rw [g0] at h1
    exact h1
  refine ⟨g u, ?_, ?_, ?_⟩
  · rw [hg u hum]
    exact (f ⟨u, hum⟩).2.2
  · rw [hg u hum]
    exact (hf ⟨u, hum⟩).symm
  · rw [← him, image_image]
    change a.η '' Icc 0 u = _
    refine image_congr fun x hx => ?_
    have hx' : x ∈ Icc (0 : ℝ≥0) t := ⟨hx.1, hx.2.trans hu⟩
    rw [hg x hx']
    exact (hf ⟨x, hx'⟩).symm

theorem driver_of_track {a b : Stage} (ha : InnerStage a) (hb : InnerStage b)
    {t : ℝ≥0} (he : a.track t = b.track t) :
    ∀ u ≤ t, a.W u = b.W u := by
  intro u hu
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ u from zero_le) with h0 | h0
  · rw [← h0, ha.2.2.1, hb.2.2.1]
  · obtain ⟨v, hv, h1, h2⟩ := link_clock ha hb he hu
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := id ha
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := id hb
    have h3 := (track_eq_of_chart_endpoint a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7
      (eta_injective_of_simple b1 b2 b3 b4 b5).injOn hv hu h2 rfl h1 rfl).2.1
    exact (window_tip ha hb h0 (by rw [h3])).2.2.1

end IGBlueprint.Lib.N27_4
