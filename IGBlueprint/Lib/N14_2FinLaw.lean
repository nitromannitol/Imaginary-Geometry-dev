import IGBlueprint.Lib.N14_2FinTest
import IGBlueprint.Lib.N14_2FinStar
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N14_1Meas
import IGBlueprint.Lib.AeFactor

/-! Two chords, each an adjacent chord in the complement of the other: almost surely neither
returns to its start, and the pair of transformed curves has the same two conditional laws. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_2Fin

open IGBlueprint IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- The adjacent chord in some component of the complement of a curve (as in the statement
of node 14.2). -/
def slitLaw (k l r : ℝ) (c : Curve) (μ : Measure Curve) :=
  ∃ U f, IsComp c.traceᶜ U ∧ ChordChart f U (pt 0) pole ∧ μ = inChart f (adjLaw k l r)

/-- The end conditions of the statement of node 14.2. -/
def Ends (c : Curve) : Prop := c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace

theorem start_mem (c : Curve) : c.start ∈ c.trace := ⟨0, mem0, rfl⟩
theorem finish_mem (c : Curve) : c.finish ∈ c.trace := ⟨1, mem1, rfl⟩

/-- Avoiding a point during the open time interval is a measurable event. -/
theorem measurableSet_avoid (p : Sph) : MeasurableSet {c : Curve | p ∉ c.openTrace} := by
  let d : Curve := Curve.ofRaw (ContinuousMap.const _ p)
  have hd : d.trace = {p} := by
    rw [N19_2.trace_ofRaw]
    ext x
    simp [eq_comm]
  have e : {c : Curve | p ∉ c.openTrace} =
      (fun c : Curve => (c, d)) ⁻¹' {q : Curve × Curve | Disjoint q.1.openTrace q.2.trace} := by
    ext c
    simp only [mem_ofPred_eq, mem_preimage, hd, disjoint_singleton_right]
  rw [e]
  exact (measurable_id.prodMk measurable_const) N14_1.measurableSet_disjoint_openTrace

/-- Reading an almost sure joint event in the conditional laws. -/
theorem kernel_ae_of_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {E : Set (X × Y)} (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂P, (F ω, G ω) ∈ E) : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, (x, y) ∈ E := by
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have h' : ∀ᵐ p ∂(P.map F) ⊗ₘ κ, p ∈ E := by
    rw [← hlaw]
    exact (ae_map_iff (hG.1.prodMk hG.2.1) hE).2 h
  rw [Measure.ae_compProd_iff (p := fun q => q ∈ E) hE] at h'
  filter_upwards [h', hκK] with x hx hxK
  rw [← hxK]
  exact hx

/-- **Neither curve returns to its start.** Stated for the output of the first conditional law. -/
theorem ae_no_return {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    {μ : Measure (Curve × Curve)} [IsProbabilityMeasure μ] {X Y : Curve × Curve → Curve}
    (hX : Measurable X) (hY : Measurable Y)
    (hXe : ∀ᵐ z ∂μ, Ends (X z)) (hYe : ∀ᵐ z ∂μ, Ends (Y z))
    (h1 : Conditional μ Y X (slitLaw k l r)) (h2 : Conditional μ X Y (slitLaw k r l)) :
    ∀ᵐ z ∂μ, pt 0 ∉ (X z).openTrace := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  -- the second conditional law gives the test
  have hreach : ∀ᵐ z ∂μ, Reach (X z, Y z) := by
    obtain ⟨K, hG, hR⟩ := h2
    refine N1_1.ae_of_given hG measurableSet_reach ?_
    filter_upwards [hR, AeFactor.ae_map_of_ae hX hXe] with x hx hxe
    obtain ⟨V, g, hV, hg, hKx⟩ := hx
    rw [hKx]
    have hsec : MeasurableSet {y : Curve | (x, y) ∈ {p : Curve × Curve | Reach p}} :=
      measurable_prodMk_left measurableSet_reach
    have htr := ae_trace hk.1 (ordered_adj r l)
    refine (ae_map_iff (N17_2Chart.aemeasurable_map hK hg.1.2 htr) hsec).2 ?_
    filter_upwards [ae_good hk hr hl] with γ hγ
    exact reach_of_chart hV hg (hxe.2.1 ▸ finish_mem x) hγ.1 hγ.2.1 hγ.2.2
  -- the first conditional law gives the chart
  obtain ⟨K, hG, hR⟩ := h1
  have hE : MeasurableSet {p : Curve × Curve | Reach (p.2, p.1) ∧ pole ∉ p.2.openTrace} :=
    (measurable_swap measurableSet_reach).inter (measurable_snd (measurableSet_avoid pole))
  have hjoint := kernel_ae_of_ae hG hE (by
    filter_upwards [hreach, hXe] with z hz hze
    exact ⟨hz, hze.2.2⟩)
  refine N1_1.ae_of_given hG (E := {p : Curve × Curve | pt 0 ∉ p.2.openTrace})
    (measurable_snd (measurableSet_avoid (pt 0))) ?_
  filter_upwards [hR, hjoint, AeFactor.ae_map_of_ae hY hYe] with C hC hj hCe
  obtain ⟨U, f, hU, hf, hKC⟩ := hC
  rw [hKC] at hj ⊢
  have hm := N17_2Chart.aemeasurable_map hK hf.1.2 (ae_trace hk.1 (ordered_adj l r))
  refine (ae_map_iff hm (measurableSet_avoid (pt 0))).2 ?_
  filter_upwards [ae_of_ae_map hm hj, ae_good hk hl hr] with γ hγ hgood
  exact no_return hU hf hgood.1 hgood.2.1 rfl (hCe.1 ▸ start_mem C) (hCe.2.1 ▸ finish_mem C)
    hγ.2 fun p hp ε hε => dense_of_reach hγ.1 p hp ε hε

/-- The slit law is carried to the slit law of the transformed curve. -/
theorem slit_star {k l r : ℝ} (hk : 0 < k) (hP : (adjLaw k l r).map starPath = adjLaw k l r)
    {c : Curve} (hc : Ends c) {ν : Measure Curve} (h : slitLaw k l r c ν) :
    slitLaw k l r (starPath c) (ν.map starPath) := by
  obtain ⟨U, f, hU, hf, rfl⟩ := h
  have hsub := SphereTopology.isComp_subset hU
  exact ⟨_, _, star_comp hU, star_chart (fun h => hsub h (hc.1 ▸ start_mem c))
    (fun h => hsub h (hc.2.1 ▸ finish_mem c)) hf,
    star_law (ae_trace hk (ordered_adj l r)) hP hf.1.2⟩

/-- **One conditional law of the transformed pair.** -/
theorem conditional_star {k l r : ℝ} (hk : 0 < k)
    (hP : (adjLaw k l r).map starPath = adjLaw k l r)
    {μ : Measure (Curve × Curve)} [IsProbabilityMeasure μ] {X Y : Curve × Curve → Curve}
    (hX : Measurable X) (hY : Measurable Y) (hYe : ∀ᵐ z ∂μ, Ends (Y z))
    (hXs : X ∘ Prod.map starPath starPath = starPath ∘ X)
    (hYs : Y ∘ Prod.map starPath starPath = starPath ∘ Y)
    (h : Conditional μ Y X (slitLaw k l r)) :
    Conditional (μ.map (Prod.map starPath starPath)) Y X (slitLaw k l r) := by
  obtain ⟨K, hG, hR⟩ := h
  have hT : Measurable (Prod.map starPath starPath) :=
    measurable_starPath.prodMap measurable_starPath
  have hG' := N14_4.given_transform hY hX hG (A := starPath) (B := starPath) (C := starPath)
    measurable_starPath measurable_starPath (Eventually.of_forall fun z => star_star (Y z))
  rw [← hYs, ← hXs] at hG'
  refine ⟨_, N14_1.given_map hT hY hX hG', ?_⟩
  rw [Measure.map_map hY hT, hYs, ← Measure.map_map measurable_starPath hY]
  have hkey : ∀ᵐ x ∂μ.map Y,
      slitLaw k l r (starPath x) ((K (starPath (starPath x))).map starPath) := by
    filter_upwards [hR, AeFactor.ae_map_of_ae hY hYe] with x hx hxe
    rw [star_star]
    exact slit_star hk hP hxe hx
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  exact AeFactor.ae_map_of_ae measurable_starPath hkey

end IGBlueprint.Lib.N14_2Fin
