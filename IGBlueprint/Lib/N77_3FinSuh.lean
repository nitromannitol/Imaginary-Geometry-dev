import IGBlueprint.Lib.N77_3FinEqh
import IGBlueprint.Lib.N77_3FinSpf
import IGBlueprint.Lib.N77_3FinFirstBar
import IGBlueprint.Lib.N62_7FinFac

/-!
# Node 77.3: the model is in the support

`su_half`: step 4, `SuHalf`. The model is the image of a middle path `c` (`Rcv.middle`). All paths close to `c` run over the ribbon
(`Rcv.room`), so the closeness of the stopped chord to `c` (`land`) gives the closeness on the event of the clause.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin.Sup
open IGBlueprint.Lib.N7_3Fin (realPt_not_half realPt_mem finish_mem)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {q : ℝ} {B : Ribbon} {G U I : Region} {f ψ : SphereMap} {w v : Word}

/-- A chart is not constant along a boundary piece of a simple path. -/
theorem no_const (hψ : Extended ψ half G) {c : Curve} (hc : c.Simple) (hch : IsChord half (pt 0) pole c) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b < 1) {p : Sph} (h : ∀ s ∈ Icc a b, c.run s ∉ half ∧ ψ (c.run s) = p) : False := by
  have hI : ∀ s ∈ Icc a b, s ∈ unitInterval := fun s hs => ⟨ha.trans hs.1, hs.2.trans hb.le⟩
  have h1 : ∀ s ∈ Icc a b, c.run s = realPt (value (c.run s)).re := fun s hs => by
    rcases N7_3Fin.closed_cases (hch.2.2 ⟨s, hI s hs, rfl⟩) with h2 | h2 | ⟨x, h2⟩
    · exact absurd h2 (h s hs).1
    · have := hc (hI s hs) ⟨zero_le_one, le_rfl⟩ (h2.trans hch.2.1.symm); linarith [hs.2]
    · rw [h2]; rfl
  set g : ℝ → ℝ := fun s => (value (c.run s)).re with hg
  have hgc : ContinuousOn g (Icc a b) := fun s hs => by
    have h2 : ContinuousAt value (c.run s) := by
      exact N4_5.continuousAt_value (by rw [h1 s hs]; exact OnePoint.coe_ne_infty _)
    exact (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := value) (f := c.run) h2
      (N17_2Window.continuous_run c).continuousAt)).continuousWithinAt
  have hne : g a ≠ g b := fun e => hab.ne (hc (hI a ⟨le_rfl, hab.le⟩) (hI b ⟨hab.le, le_rfl⟩) (by
    rw [h1 a ⟨le_rfl, hab.le⟩, h1 b ⟨hab.le, le_rfl⟩]; exact congrArg realPt e))
  have h3 : uIcc (g a) (g b) ⊆ g '' Icc a b := by
    have := intermediate_value_uIcc (f := g) (a := a) (b := b) (by rwa [uIcc_of_le hab.le])
    rwa [uIcc_of_le hab.le] at this
  refine ext_const hψ (a := min (g a) (g b)) (b := max (g a) (g b)) (min_lt_max.2 hne) p fun t ht => ?_
  obtain ⟨s, hs, e⟩ := h3 ⟨ht.1.le, ht.2.le⟩
  rw [← e, ← h1 s hs]; exact (h s hs).2

namespace Rcv

/-- **The model comes from a middle path.** -/
theorem middle (H : Rcv q B G U I f w v) : ∃ c : Curve, Middle c ∧ c.map B.chart = B.model := by
  obtain ⟨c, hc, hch, hm⟩ := H.ends.2.2
  refine ⟨c, ⟨hch, hc, ?_⟩, hm⟩
  have hext := H.val.1.1
  have hsim : B.model.Simple := H.val.2.2.2.2.1
  obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock hc (hext.2.mono hch.2.2)
  rw [hm] at hr
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1, B.model.run u ∈ B.outer := fun u hu => H.val.2.1 (H.val.2.2.2.2.2.2.2 ⟨u, hu, rfl⟩)
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, B.model.run (φ u) ∉ B.outer → c.run u ∉ half := fun u hu h h1 =>
    h (by rw [hr u hu]; exact hext.1.2.2.1.mapsTo h1)
  have hend : B.model.run 0 ∉ B.outer ∧ B.model.run 1 ∉ B.outer := by
    rw [show B.model.run 0 = B.chart (pt 0) from H.val.2.2.2.2.2.1.trans H.val.1.2.1.symm,
      show B.model.run 1 = B.chart pole from H.val.2.2.2.2.2.2.1.trans H.val.1.2.2.symm]
    exact ⟨ext_out hext pt_zero_mem pt0_not, ext_out hext pole_mem N17_2Comp.pole_not_mem_half⟩
  rintro _ ⟨t, ht, rfl⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  by_contra hn
  have h1 : B.model.run (φ t) ∉ B.outer := by
    rw [hr t htI]; exact ext_out hext (hch.2.2 ⟨t, htI, rfl⟩) hn
  have h2 := hφ.maps htI
  rcases h2.1.eq_or_lt with e | e
  · refine no_const hext hc hch le_rfl ht.1 ht.2 (p := B.model.run 0) fun s hs => ?_
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2.le⟩
    have h3 : φ s = 0 := le_antisymm (by rw [e]; exact hφ.mono hsI htI hs.2) (hφ.maps hsI).1
    have h4 := hr s hsI
    rw [h3] at h4
    exact ⟨hout s hsI (by rw [h3]; exact hend.1), h4.symm⟩
  · rcases h2.2.eq_or_lt with e' | e'
    · have h5 : t < (t + 1) / 2 := by linarith [ht.2]
      refine no_const hext hc hch ht.1.le h5 (by linarith [ht.2]) (p := B.model.run 1) fun s hs => ?_
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le.trans hs.1, by linarith [hs.2, ht.2]⟩
      have h3 : φ s = 1 := le_antisymm (hφ.maps hsI).2 (by rw [← e']; exact hφ.mono htI hsI hs.1)
      have h4 := hr s hsI
      rw [h3] at h4
      exact ⟨hout s hsI (by rw [h3]; exact hend.2), h4.symm⟩
    · exact h1 (hin _ ⟨e, e'⟩)

/-- Near an end of the half-plane the chart goes to the inner part and its flanks. -/
theorem end_room (H : Rcv q B G U I f w v) {p : Sph} (h : ∀ᶠ u in 𝓝[half] p, B.chart u ∈ B.inner) :
    ∀ᶠ y in 𝓝 p, y ∈ closure half → B.chart y ∈ B.inner ∪ (closure B.inner \ B.outer) := by
  obtain ⟨O, hO, hpO, h1⟩ := mem_nhdsWithin.1 h
  filter_upwards [hO.mem_nhds hpO] with y hy hyc
  by_cases hyh : y ∈ half
  · exact .inl (h1 ⟨hy, hyh⟩)
  · refine .inr ⟨?_, ext_out H.val.1.1 hyc hyh⟩
    have hne : (𝓝[half] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hyc
    refine mem_closure_of_tendsto ((H.val.1.1.2 y hyc).mono_left (nhdsWithin_mono y subset_closure)) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hy)] with z hz hz'
    exact h1 ⟨hz', hz⟩

/-- **Room around the middle path.** -/
theorem room (H : Rcv q B G U I f w v) {c : Curve} (hc : Middle c) (hm : c.map B.chart = B.model) :
    ∃ δ > 0, ∀ C : Curve, c.fd C < δ → C.trace ⊆ closure half →
      (∀ p ∈ C.trace, B.chart p ∈ B.inner ∪ (closure B.inner \ B.outer)) ∧ (B.chart C.finish ∈ U → B.chart C.finish ∈ I) := by
  have hext := H.val.1.1
  obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock hc.2.1 (hext.2.mono hc.1.2.2)
  rw [hm] at hr
  set S := B.inner ∪ (closure B.inner \ B.outer) with hS
  -- a neighbourhood of the path
  have h1 : ∀ p ∈ c.trace, ∀ᶠ y in 𝓝 p, y ∈ closure half → B.chart y ∈ S := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, show c.run 0 = pt 0 from hc.1.1]; exact H.end_room (eventually_sup.1 H.ends.2.1).1
    rcases ht.2.eq_or_lt with e' | e'
    · rw [e', show c.run 1 = pole from hc.1.2.1]; exact H.end_room (eventually_sup.1 H.ends.2.1).2
    have h2 : c.run t ∈ half := hc.2.2 ⟨t, ⟨e, e'⟩, rfl⟩
    have h3 : B.chart (c.run t) ∈ B.inner := by
      have h4 : B.chart (c.run t) ∈ B.outer := hext.1.2.2.1.mapsTo h2
      have h5 := hφ.maps ht
      rw [← hr t ht] at h4 ⊢
      refine H.val.2.2.2.2.2.2.2 ⟨φ t, ⟨lt_of_le_of_ne h5.1 fun e1 => ?_, lt_of_le_of_ne h5.2 fun e1 => ?_⟩, rfl⟩
      · rw [← e1, show B.model.run 0 = B.chart (pt 0) from H.val.2.2.2.2.2.1.trans H.val.1.2.1.symm] at h4
        exact ext_out hext pt_zero_mem pt0_not h4
      · rw [e1, show B.model.run 1 = B.chart pole from H.val.2.2.2.2.2.2.1.trans H.val.1.2.2.symm] at h4
        exact ext_out hext pole_mem N17_2Comp.pole_not_mem_half h4
    have h6 : ContinuousAt B.chart (c.run t) :=
      (hext.2.mono subset_closure).continuousAt (N1_1.isOpen_half.mem_nhds h2)
    exact (h6.eventually (H.ends.1.mem_nhds h3)).mono fun y hy _ => .inl hy
  set O := interior {y | y ∈ closure half → B.chart y ∈ S} with hO
  have hcO : ∀ u ∈ Icc (0 : ℝ) 1, c.run u ∈ O := fun u hu => mem_interior_iff_mem_nhds.2 (h1 _ ⟨u, hu, rfl⟩)
  obtain ⟨δ₁, hδ₁, h2⟩ := part_room isOpen_interior hcO
  -- the end
  obtain ⟨OI, hOI, hI⟩ := H.rel
  have hex : B.chart pole ∈ OI := by
    have h3 : B.model.finish ∈ I := H.land.1
    rw [H.val.2.2.2.2.2.2.1, ← H.val.1.2.2, hI] at h3
    exact h3.1.1
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.mem_nhdsWithin_iff.1 ((hext.2 pole pole_mem) (hOI.mem_nhds hex))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun C hC hCh => ?_⟩
  obtain ⟨p1, p2⟩ := fd_pts (c := c) (s := 1) ⟨zero_le_one, le_rfl⟩ (by rw [N1_1.part_zero_one]; exact hC)
  have h5 : ∀ p ∈ C.trace, B.chart p ∈ S := fun p hp => by
    obtain ⟨t, ht, h6⟩ := p1 p hp
    exact interior_subset (h2 t ht p (h6.trans_le (min_le_left _ _))) (hCh hp)
  refine ⟨h5, fun hU => ?_⟩
  rw [hI]
  refine ⟨⟨h4 ⟨?_, hCh (finish_mem C)⟩, hU⟩, ?_⟩
  · rw [show c.run 1 = pole from hc.1.2.1] at p2
    exact mem_ball.2 (p2.trans_le (min_le_right _ _))
  · have hG : IsOpen G := H.sits.1.1.1.2.1.1
    rw [hG.frontier_eq]
    refine ⟨closure_mono (H.val.2.1.trans H.sits.2.1) ?_, fun h => disjoint_left.1 H.disj hU h⟩
    rcases h5 _ (finish_mem C) with h6 | h6
    · exact subset_closure h6
    · exact h6.1

end Rcv

/-- **Step 4.** -/
theorem su_half (hq : flowing q) : SuHalf q := by
  intro B G U I f w v H ε hε
  have ho : ordinary q := ⟨hq.1, hq.2.le⟩
  obtain ⟨c, hc, hm⟩ := H.middle
  have hext := H.val.1.1
  have H' := hold_self H.val H.ends
  have hd' : Disjoint U B.outer := H.disj.mono_right H.sits.2.1
  have hNm : MeasurableSet {A : Curve | B.model.fd A < ε} :=
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet
  refine ⟨_, hNm, subset_rfl, pos_iff_ne_zero.2 fun h0 => ?_⟩
  have h1 := (H'.stop_null H.ends H.shut hd' H.entry_not H.meas ho H.hw hNm).1 h0
  obtain ⟨δ₁, hδ₁, hroom⟩ := H.room hc hm
  obtain ⟨δ₂, hδ₂, hnear⟩ := map_near hext.2 hc.1.2.2 hε
  obtain ⟨R₁, hR₁⟩ := H.crit_far
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 H.low
  have h0U : B.chart (pt 0) ∉ U := by rw [H.val.1.2.1]; exact H.entry_not
  have hIU : I ⊆ U := H.land.2.1
  refine land hq w c (closure half ∩ B.chart ⁻¹' U) (max R₁ R₂) (min δ₁ δ₂) H.hw hc (pre_closed hext.2 H.shut) ⟨pole_mem, ?_⟩ ?_ ?_
    (lt_min hδ₁ hδ₂) ?_
  · have h3 : B.model.finish ∈ I := H.land.1
    rw [H.val.2.2.2.2.2.2.1, ← H.val.1.2.2] at h3
    exact hIU h3
  · intro t ht h2
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, show c.run 0 = pt 0 from hc.1.1] at h2; exact h0U h2.2
    · exact disjoint_left.1 hd' h2.2 (hext.1.2.2.1.mapsTo (hc.2.2 ⟨t, ⟨e, ht.2⟩, rfl⟩))
  · intro s r hr
    refine ⟨hR₁ s r ((le_max_left _ _).trans_lt hr), (hR₂ r ((le_max_right _ _).trans hr.le) s).imp_left fun h => ⟨realPt_mem _, h⟩⟩
  · filter_upwards [h1, ae_way ho H.hw hext.2 H.shut h0U, N3_2.ae_trace hq.1 H.hw.1] with Y y1 y2 y3 y4
    rw [through_pre hext.2 H.shut y3] at y1
    set C := Y.through (closure half ∩ B.chart ⁻¹' U) with hC
    have hCh : C.trace ⊆ closure half := (thr_sub _ _).trans y3
    obtain ⟨r1, r2⟩ := hroom C (y4.1.trans_le (min_le_left _ _)) hCh
    refine y1 ⟨?_, (ev_hop (hext.2.mono hCh) (y2 y4.2.2) H'.entry_mem.1 H'.f0).2
      ⟨fun t ht => r1 _ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, r2 y4.2.2, hIU⟩⟩
    show B.model.fd _ < ε
    rw [← hm]
    exact hnear C hCh (y4.1.trans_le (min_le_right _ _))

/-- **The third clause.** -/
theorem third_clause (hq : q ∈ Ioo (0 : ℝ) 4) : thirdClause q :=
  third_of (eq_half ⟨hq.1, hq.2.le⟩) (su_half hq)

/-- **Node 77.3, corrected.** -/
theorem corrected : Corrected := corrected_of fun _ hq => ⟨eq_half ⟨hq.1, hq.2.le⟩, su_half hq⟩

end IGBlueprint.Lib.N77_3Fin
