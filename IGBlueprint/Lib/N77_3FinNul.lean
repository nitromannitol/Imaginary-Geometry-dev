import IGBlueprint.Lib.N77_3FinEql
import IGBlueprint.Lib.N77_3FinCmp

/-!
# Node 77.3: the null events of the stopped laws

`stop_null`: an event is null for the law of the clause if and only if almost no chord, stopped in the chart, is in it and in a fixed
measurable event. `Rgn.compact`, `meas_offS`: measurability of the paths in a tube.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb closed_cases realPt_not_half realPt_mem realPt_inj finish_mem)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {φ f : SphereMap} {G U I : Region} {B : Ribbon} {w v : Word} {q : ℝ}

/-- The paths with interior in the union of an open set and a closed set are measurable. -/
theorem meas_two {O F : Set Sph} (hO : IsOpen O) (hF : IsClosed F) : MeasurableSet {c : Curve | c.openTrace ⊆ O ∪ F} := by
  obtain ⟨K, hK, -, hKU, -⟩ := hF.isOpen_compl.exists_iUnion_isClosed
  have e : {c : Curve | c.openTrace ⊆ O ∪ F} = ⋂ n : ℕ, {c : Curve | c.openTrace ⊆ (Oᶜ ∩ K n)ᶜ} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n x hx hx' => (h hx).elim hx'.1 fun h1 => ?_, fun h x hx => ?_⟩
    · have : x ∈ Fᶜ := by rw [← hKU]; exact mem_iUnion.2 ⟨n, hx'.2⟩
      exact this h1
    · by_contra h1
      rw [mem_union, not_or] at h1
      have h2 : x ∈ ⋃ n, K n := by rw [hKU]; exact h1.2
      obtain ⟨n, hn⟩ := mem_iUnion.1 h2
      exact h n hx ⟨h1.1, hn⟩
  rw [e]
  exact MeasurableSet.iInter fun n => meas_open ((hO.isClosed_compl.inter (hK n)).isOpen_compl)

theorem meas_ev (hi : IsOpen B.inner) (hU : IsClosed U) (hI : MeasurableSet I) {E : Region} (hE : IsClosed E) :
    MeasurableSet (EvE B U I E) := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have h1 : MeasurableSet {A : Curve | A.start = B.entry} :=
    (isClosed_singleton.preimage N4_3Start.continuous_start).measurableSet
  have h2 : MeasurableSet {A : Curve | A.finish ∈ I} := N17_2Ends.continuous_finish.measurable hI
  have h3 : MeasurableSet {A : Curve | A.firstTime U = 1} := N6_1C.measurable_firstTime hU (measurableSet_singleton 1)
  have e : EvE B U I E = {A | A.start = B.entry} ∩ ({A | A.openTrace ⊆ B.inner ∪ E} ∩
      ({A | A.finish ∈ I} ∩ ({_A | I ⊆ U} ∩ {A | A.firstTime U = 1}))) := by
    ext A; exact Iff.rfl
  rw [e]
  exact h1.inter ((meas_two hi hE).inter (h2.inter ((MeasurableSet.const _).inter h3)))

/-- The event with the closed set of the flanks. -/
def EvC (B : Ribbon) (U I : Region) : Set Curve := EvE B U I (closure B.inner \ B.outer)

theorem flanks_closed (hB : B.valid) : IsClosed (closure B.inner \ B.outer) :=
  isClosed_closure.sdiff hB.1.1.1.2.1.1

namespace Hold

theorem f0 (H : Hold B f G φ) : f (pt 0) = B.entry := by
  rw [← H.zero, H.fac _ pt_zero_mem, H.val.1.2.1]

/-- The ends of the ribbon are on the flanks. -/
theorem entry_mem (H : Hold B f G φ) : B.entry ∈ closure B.inner \ B.outer ∧ B.entry ∈ frontier B.outer := by
  have h1 : B.entry ∈ closure B.inner := by
    rw [← H.val.2.2.2.2.2.1]
    refine closure_mono H.val.2.2.2.2.2.2.2 (image_closure_subset_closure_image (N17_2Window.continuous_run B.model)
      (mem_image_of_mem _ ?_))
    rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have h2 : B.entry ∈ frontier B.outer := by
    rw [← H.val.1.2.1]; exact ext_front H.val.1.1 pt_zero_mem pt0_not
  refine ⟨⟨h1, ?_⟩, h2⟩
  rw [H.val.1.1.1.2.1.1.frontier_eq] at h2; exact h2.2

/-- **The three forms of the event agree on almost every path.** -/
theorem ae_ev (H : Hold B f G φ) (hU : IsClosed U) (hd : Disjoint U G) (h0 : B.entry ∉ U) (hq : ordinary q) (hv : v.ready) :
    ∀ᵐ Y ∂chordal q v, (Y.map f).through U = (Y.through (closure half ∩ f ⁻¹' U)).map f ∧
      ((Y.map f).through U ∈ EvE B U I (frontier B.outer) → Way f U (Y.through (closure half ∩ f ⁻¹' U)) ∧
        Hop B (frontier B.outer) f (Y.through (closure half ∩ f ⁻¹' U)) ∧ (Y.map f).through U ∈ EvC B U I) := by
  filter_upwards [ae_way hq hv H.ext.2 hU (by rw [H.f0]; exact h0), N3_2.ae_trace hq.1 hv.1] with Y h1 h2
  have h3 := through_pre H.ext.2 hU h2
  refine ⟨h3, fun h => ?_⟩
  rw [h3] at h ⊢
  set c := Y.through (closure half ∩ f ⁻¹' U) with hc
  have h4 : c.trace ⊆ closure half := (thr_sub _ _).trans h2
  have h5 : f c.finish ∈ U := by
    rw [← N15_4Fin.finish_map_on H.ext.2 h4]; exact h.2.2.2.1 h.2.2.1
  have hW := h1 h5
  have h6 := (ev_hop (H.ext.2.mono h4) hW H.entry_mem.2 H.f0).1 h
  exact ⟨hW, h6.1, (ev_hop (H.ext.2.mono h4) hW H.entry_mem.1 H.f0).2 ⟨(H.flank_iff hd hW).1 h6.1, h6.2⟩⟩

/-- **The null events of the law of the clause.** -/
theorem stop_null (H : Hold B f G φ) (he : endsFull B) (hU : IsClosed U) (hd : Disjoint U G) (h0 : B.entry ∉ U)
    (hI : MeasurableSet I) (hq : ordinary q) (hv : v.ready) {N : Set Curve} (hN : MeasurableSet N) :
    Ribbon.stopped B U I f q v N = 0 ↔ ∀ᵐ Y ∂chordal q v, (Y.map f).through U ∉ N ∩ EvC B U I := by
  obtain ⟨m, hm, hme⟩ := N7_4Fin.exists_mmap H.ext.2
  have hT : Measurable fun c : Curve => c.through U := N37_3.measurable_through hU
  have hae : ∀ᵐ Y ∂chordal q v, Y.map f = m Y := by
    filter_upwards [N3_2.ae_trace hq.1 hv.1] with Y hY using (hme Y hY).symm
  have e1 : (inChart f (chordal q v)).map (fun A => A.through U) = (chordal q v).map fun Y => (m Y).through U := by
    unfold inChart
    rw [Measure.map_congr hae, Measure.map_map hT hm]; rfl
  have hTm : Measurable fun Y => (m Y).through U := hT.comp hm
  have m1 : MeasurableSet (EvC B U I) := meas_ev he.1 hU hI (flanks_closed H.val)
  have m2 : MeasurableSet (EvE B U I (frontier B.outer)) := meas_ev he.1 hU hI isClosed_frontier
  have s1 : EvC B U I ⊆ {A | A.start = B.entry ∧ A.openTrace ⊆ B.inner ∪ B.endFlanks ∧ trueLanding U I A} := fun A hA =>
    ⟨hA.1, hA.2.1.trans (union_subset_union_right _ fun x hx => by
      by_contra h; exact hx.2 (H.val.2.2.1 ⟨hx.1, h⟩)), hA.2.2⟩
  have s2 : {A | A.start = B.entry ∧ A.openTrace ⊆ B.inner ∪ B.endFlanks ∧ trueLanding U I A} ⊆
      EvE B U I (frontier B.outer) := fun A hA =>
    ⟨hA.1, hA.2.1.trans (union_subset_union_right _ H.val.2.2.2.1), hA.2.2⟩
  have z : ((chordal q v).map fun Y => (m Y).through U) (EvE B U I (frontier B.outer) \ EvC B U I) = 0 := by
    rw [Measure.map_apply hTm (m2.diff m1)]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [H.ae_ev (I := I) hU hd h0 hq hv, hae] with Y h1 h2 h3
    rw [mem_preimage, ← h2] at h3
    exact h3.2 (h1.2 h3.1).2.2
  unfold Ribbon.stopped
  rw [Measure.restrict_apply hN, e1]
  have e2 : (∀ᵐ Y ∂chordal q v, (Y.map f).through U ∉ N ∩ EvC B U I) ↔
      ((chordal q v).map fun Y => (m Y).through U) (N ∩ EvC B U I) = 0 := by
    rw [Measure.map_apply hTm (hN.inter m1), measure_eq_zero_iff_ae_notMem]
    refine eventually_congr ?_
    filter_upwards [hae] with Y h2
    rw [h2]; rfl
  rw [e2]
  refine ⟨fun h => measure_mono_null (inter_subset_inter_right _ s1) h, fun h => ?_⟩
  refine measure_mono_null (t := N ∩ EvC B U I ∪ EvE B U I (frontier B.outer) \ EvC B U I) ?_ (measure_union_null h z)
  intro A hA
  by_cases h1 : A ∈ EvC B U I
  · exact .inl ⟨hA.1, h1⟩
  · exact .inr ⟨s2 hA.2, h1⟩

end Hold

/-! ### The paths in a tube -/

theorem Rgn.compact {n : ℕ} : ∀ {D G : Set ℝ}, Rgn n D G → IsCompact (G ∩ Ici 0) := by
  induction n with
  | zero =>
    intro D G h
    have : G ∩ Ici 0 = ∅ := eq_empty_of_forall_notMem fun x hx => absurd (h x hx.1) (not_lt.2 hx.2)
    rw [this]; exact isCompact_empty
  | succ n ih =>
    rintro D G ⟨x₀, a, b, h0, h1, h2, h3, h4, -, h5⟩
    have e : G ∩ Ici 0 = {x | x ∈ G ∧ x < x₀} ∩ Ici 0 ∪ Icc a b := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        rcases lt_trichotomy x x₀ with h | h | h
        · exact .inl ⟨⟨hx, h⟩, hx'⟩
        · exact absurd (h ▸ hx) h1
        · exact .inr ((h4 x h).1 hx)
      · rintro (h | h)
        · exact ⟨h.1.1, h.2⟩
        · exact ⟨(h4 x (h2.trans_le h.1)).2 h, h0.trans (h2.trans_le h.1).le⟩
    rw [e]; exact (ih h5).union isCompact_Icc

theorem Rgn.compact' {m n : ℕ} {D G : Set ℝ} (H1 : Rgn n D G) (H2 : Rgn m (ng D) (ng G)) : IsCompact G := by
  have e : G = G ∩ Ici 0 ∪ (fun x => -x) '' (ng G ∩ Ici 0) := by
    ext x
    constructor
    · intro hx
      rcases le_total 0 x with h | h
      · exact .inl ⟨hx, h⟩
      · exact .inr ⟨-x, ⟨by show - -x ∈ G; rwa [neg_neg], by show 0 ≤ -x; linarith⟩, neg_neg x⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact h.1
      · exact hy.1
  rw [e]; exact H1.compact.union (H2.compact.image continuous_neg)

theorem meas_offS {g : SphereMap} (hg : Emb g) {S : Set ℝ} (hS : IsCompact S) :
    MeasurableSet {Z : Curve | Z.trace ⊆ g '' OffS S} := by
  have h1 : IsClosed (g '' closure half) := (half_compact.image_of_continuousOn hg.cont).isClosed
  have hsub : realPt '' S ⊆ closure half := by rintro _ ⟨x, -, rfl⟩; exact realPt_mem x
  have h2 : IsClosed (g '' (realPt '' S)) := ((hS.image cont_real).image_of_continuousOn (hg.cont.mono hsub)).isClosed
  have e : {Z : Curve | Z.trace ⊆ g '' OffS S} =
      {Z : Curve | Z.trace ⊆ g '' closure half} ∩ {Z | Disjoint Z.trace (g '' (realPt '' S))} := by
    ext Z
    constructor
    · intro h
      refine ⟨fun x hx => ?_, disjoint_left.2 fun x hx hx' => ?_⟩
      · obtain ⟨y, hy, e⟩ := h hx; exact ⟨y, hy.1, e⟩
      · obtain ⟨y, hy, e⟩ := h hx
        obtain ⟨z, hz, e'⟩ := hx'
        exact hy.2 (hg.inj (hsub hz) hy.1 (e'.trans e.symm) ▸ hz)
    · rintro ⟨h3, h4⟩ x hx
      obtain ⟨y, hy, e⟩ := h3 hx
      exact ⟨y, ⟨hy, fun h5 => disjoint_left.1 h4 hx ⟨y, h5, e⟩⟩, e⟩
  rw [e]
  exact (N10_3Fin.isClosed_sub h1).measurableSet.inter (N10_3Fin.isOpen_miss h2).measurableSet

end IGBlueprint.Lib.N77_3Fin.Sup
