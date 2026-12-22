import IGBlueprint.Lib.N38_1FinRef
import IGBlueprint.S38ChordData

/-!
# Node 38.1 from its steps

`half_counts`: the counts for the half-plane chord. `counts_map`: the counts in the chart. `n38_1_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib

attribute [-instance] curveTopology

variable {f : SphereMap} {U : Region} {x y : Sph} {K : ℝ} {w : Word} {c : Curve}

local notation "cl" => closure (half : Set Sph)

theorem vis_anti {δ δ' : ℝ} (h : δ' ≤ δ) {k : ℕ} {z : Sph} (hm : Vis c δ k z) : Vis c δ' k z := by
  obtain ⟨t, h1, h2, h3⟩ := hm
  exact ⟨t, h1, h2, fun i hi => h.trans (h3 i hi)⟩

/-- The counts of visits in the half-plane. -/
structure Counts (c : Curve) : Prop where
  tr : c.trace = cl
  st : c.start = pt 0
  fin : c.finish = pole
  good : ∀ n : ℕ, Good (1 / ((n : ℝ) + 1)) (frontier half) c
  dense : ∀ s : Side, s.physicalRay ⊆ closure ({z | Many c 2 z} ∩ s.physicalRay)
  triple : ∃ z ∈ half, Many c 3 z
  one0 : ¬ Many c 2 (pt 0)
  one1 : ¬ Many c 2 pole

theorem many_scale {k : ℕ} {z : Sph} (h : Many c k z) : ∃ n : ℕ, Vis c (1 / ((n : ℝ) + 1)) k z := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  exact ⟨n, vis_anti hn.le h⟩

theorem many_iff_one_lt (hC : CountStep) (hc : c.start ≠ c.finish) (z : Sph) : Many c 2 z ↔ 1 < c.visits z := by
  rw [hC c hc 2 z, ← ENat.add_one_le_iff ENat.one_ne_top]
  norm_num

/-- **The clauses for a curve in the chart.** -/
theorem counts_map (hC : CountStep) (hCh : ChartStep) (h : Counts c) (hf : StripChart f U x y) :
    (c.map f).chordCounts U f ∧ x ∉ (c.map f).multiple ∧ y ∉ (c.map f).multiple := by
  obtain ⟨e1, e2, e3⟩ := frontier_strip hf
  have hfc := hf.1.1.2
  have hsub : c.trace ⊆ cl := h.tr.le
  have hc0 : c.start ≠ c.finish := by rw [h.st, h.fin]; exact OnePoint.coe_ne_infty _
  have hc1 : (c.map f).start ≠ (c.map f).finish := by
    rw [N6_4Fin.start_map_on hsub hfc, N6_4Fin.finish_map_on hsub hfc, h.st, h.fin]
    intro he
    exact OnePoint.coe_ne_infty _ (hf.2 N17_2Chart.pt_zero_mem N17_2Chart.pole_mem he)
  have hm := fun z hz k => hCh f c hfc hf.2 hsub z hz k
  have hfr : frontier half ⊆ cl := frontier_subset_closure
  have hhs : half ⊆ cl := subset_closure
  -- at most two visits on the boundary, at most three elsewhere
  have b3 : ∀ z ∈ frontier half, ¬ Many c 3 z := fun z hz hn => by
    obtain ⟨n, hn⟩ := many_scale hn
    exact (h.good n).edge z hz hn
  have i4 : ∀ z, ¬ Many c 4 z := fun z hn => by
    obtain ⟨n, hn⟩ := many_scale hn
    exact (h.good n).all z hn
  have hS : (c.map f).repetitions (frontier U) = f '' {z | z ∈ frontier half ∧ Many c 2 z} := by
    ext p
    constructor
    · rintro ⟨hp, hv⟩
      rw [e1] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      exact ⟨z, ⟨hz, (hm z (hfr hz) 2).1 ((many_iff_one_lt hC hc1 _).2 hv)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hv⟩, rfl⟩
      exact ⟨e1 ▸ mem_image_of_mem f hz, (many_iff_one_lt hC hc1 _).1 ((hm z (hfr hz) 2).2 hv)⟩
  have up : ∀ z ∈ cl, ∀ k : ℕ, ¬ Many c (k + 1) z → (c.map f).visits (f z) ≤ k := fun z hz k hn => by
    by_contra hlt
    refine hn ((hm z hz (k + 1)).1 ((hC _ hc1 _ _).2 ?_))
    push_cast
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top k)).2 (not_le.1 hlt)
  have h3 : ∀ z ∈ cl, (c.map f).visits (f z) = 3 → Many c 3 z := fun z hz he =>
    (hm z hz 3).1 ((hC _ hc1 _ _).2 (by rw [he]; norm_num))
  refine ⟨⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [hS]
    refine Countable.image ?_ f
    refine (countable_iUnion fun n : ℕ => ((h.good n).edgeFin).countable).mono ?_
    rintro z ⟨hz, hv⟩
    obtain ⟨n, hn⟩ := many_scale hv
    exact mem_iUnion.2 ⟨n, hz, hn⟩
  · intro p hp
    rw [hS] at hp
    obtain ⟨z, ⟨hz, hv⟩, rfl⟩ := hp
    refine le_antisymm (by simpa using up z (hfr hz) 2 (b3 z hz)) ?_
    have := (hC _ hc1 2 (f z)).1 ((hm z (hfr hz) 2).2 hv)
    simpa using this
  · rintro e _ ⟨z, hz, rfl⟩
    have hr : e.physicalRay ⊆ frontier half := fun p hp => N19_1Rep.ray_frontier hp
    have h1 := h.dense e hz
    have hcw : ContinuousWithinAt f ({z | Many c 2 z} ∩ e.physicalRay) z :=
      (hfc z (hfr (hr hz))).mono fun p hp => hfr (hr hp.2)
    refine closure_mono ?_ (hcw.mem_closure_image h1)
    rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    exact ⟨hS ▸ ⟨p, ⟨hr hp', hp⟩, rfl⟩, p, hp', rfl⟩
  · intro p hp
    rw [e3] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    simpa using up z (hhs hz) 3 (i4 z)
  · obtain ⟨z, hz, hv⟩ := h.triple
    refine ⟨f z, e3 ▸ mem_image_of_mem f hz, le_antisymm (by simpa using up z (hhs hz) 3 (i4 z)) ?_⟩
    have := (hC _ hc1 3 (f z)).1 ((hm z (hhs hz) 3).2 hv)
    simpa using this
  · refine Countable.mono ?_ ((countable_iUnion fun n : ℕ => ((h.good n).allFin).countable).image f)
    rintro p ⟨hp, hv⟩
    rw [e3] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨n, hn⟩ := many_scale (h3 z (hhs hz) hv)
    exact ⟨z, mem_iUnion.2 ⟨n, hn⟩, rfl⟩
  · intro hx
    rw [← hf.1.2.1] at hx
    exact h.one0 ((hm _ N17_2Chart.pt_zero_mem 2).1 ((many_iff_one_lt hC hc1 _).2 hx))
  · intro hx
    rw [← hf.1.2.2] at hx
    exact h.one1 ((hm _ N17_2Chart.pole_mem 2).1 ((many_iff_one_lt hC hc1 _).2 hx))

theorem ae_fill (hK : 8 ≤ K) (hw : w.filling K) : ∀ᵐ c ∂chordal K w, c.trace = cl := by
  have h := WideChildLaws.n19_2_of_corrected N19_1Rep.n19_1_corrected K hK w hw half (pt 0) pole id
    N17_2Close.stripChart_id
  rwa [chordIn, N19_3Fin.inChart_id] at h

/-- **The half-plane chord.** -/
theorem half_counts (hS : SingleStep) (hc : CutStep) (hG : GoodStep) (hD : DenseStep) (hT : TripleStep) (hK : 8 ≤ K)
    (hw : w.filling K) (hl : w.nonneg) : ∀ᵐ c ∂chordal K w, Counts c := by
  have h1 : ∀ᵐ c ∂chordal K w, ∀ n : ℕ, Good (1 / ((n : ℝ) + 1)) (frontier half) c :=
    ae_all_iff.2 fun n => hG hc hS K hK w hw hl _ (by positivity)
  have f0 : pt 0 ∈ frontier half := N19_1Rep.hopen.frontier_eq ▸ N4_5B.realPt_mem_frontier 0
  have f1 : pole ∈ frontier half := by
    rw [N19_1Rep.hopen.frontier_eq]
    exact ⟨N17_2Chart.pole_mem, N17_2Comp.pole_not_mem_half⟩
  filter_upwards [ae_fill hK hw, N19_1Cor.fill_facts (by linarith) hw, h1, hD K hK w hw, hT hD K hK w hw hl,
    hS K hK w hw hl _ f0, hS K hK w hw hl _ f1] with c g1 g2 g3 g4 g5 g6 g7
  exact ⟨g1, g2.half.1, g2.half.2.1, g3, g4, g5, g6, g7⟩

/-- **Node 38.1 from its steps.** -/
theorem n38_1_of (hC : CountStep) (hCh : ChartStep) (hS : SingleStep) (hc : CutStep) (hG : GoodStep) (hD : DenseStep)
    (hT : TripleStep) (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    (∀ z ∈ frontier U, ∀ᵐ c ∂chordIn f K w, c.visits z = 1) ∧
    ∀ᵐ c ∂chordIn f K w, c.chordCounts U f ∧ x ∉ c.multiple ∧ y ∉ c.multiple := by
  have hK0 : 0 < K := by linarith
  have := StageLaw.isProbabilityMeasure_chordal hK0 hw.1.1
  have ht := N3_2.ae_trace hK0 hw.1.1
  have hm : AEMeasurable (fun c : Curve => c.map f) (chordal K w) :=
    N17_2Chart.aemeasurable_map N19_1Rep.ccl hf.1.1.2 ht
  have hall := half_counts hS hc hG hD hT hK hw hl
  refine ⟨fun p hp => N19_1Cor.frame_ae hm ?_, N19_1Cor.frame_ae hm (hall.mono fun c h => counts_map hC hCh h hf)⟩
  rw [(frontier_strip hf).1] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  filter_upwards [hall, hS K hK w hw hl z hz] with c h h1
  have hsub : c.trace ⊆ cl := h.tr.le
  have hzc : z ∈ cl := frontier_subset_closure hz
  have hc1 : (c.map f).start ≠ (c.map f).finish := by
    rw [N6_4Fin.start_map_on hsub hf.1.1.2, N6_4Fin.finish_map_on hsub hf.1.1.2, h.st, h.fin]
    intro he
    exact OnePoint.coe_ne_infty _ (hf.2 N17_2Chart.pt_zero_mem N17_2Chart.pole_mem he)
  refine le_antisymm ?_ ?_
  · by_contra hlt
    exact h1 ((hCh f c hf.1.1.2 hf.2 hsub z hzc 2).1 ((many_iff_one_lt hC hc1 _).2 (not_le.1 hlt)))
  · rw [Order.one_le_iff_ne_zero, Curve.visits, encard_ne_zero]
    have h2 : f z ∈ (c.map f).trace := by
      rw [N6_4Fin.trace_map_on N19_1Rep.ccl hsub hf.1.1.2, h.tr]
      exact mem_image_of_mem f hzc
    obtain ⟨t, ht, he⟩ := h2
    exact ⟨t, ht, he⟩

end IGBlueprint.Lib.N38_1Fin
