import IGBlueprint.Lib.N14_1PairReads
import IGBlueprint.Lib.N14_1Chain
import IGBlueprint.Lib.N14_1Ordered

/-!
# Node 14.1: the left conditional law passes the pair test

* `shoreLaw_eq_inChart`: for a good chord `R` missing the left ray, the left shore law is the image
  under the left pocket chart of a chordal law with a legal word reading `0` on the right.
* `pairTest_map`: a good chord missing the right ray, mapped by the left pocket chart of `R`,
  passes `PairTest` against `R`.
* **`kernel_pairTest`**: statement (K) of the 146 report. Hence **`ae_orderedPair`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- The left shore law in the pocket chart preserves every lower bound on the left reading. -/
theorem shoreLaw_eq_inChart_preserving_lower_bound {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {R : Curve}
    (hR : N4_5I.Good R) (hav : Disjoint R.realTrace Side.left.ray) :
    ∃ q : Pocket, q.ofChord R ∧ q.side = .left ∧ ∃ V : Word, V.legal ∧
      (∀ r, 0 ≤ r → V.cum .right r = 0) ∧
      (∀ l : ℝ, (∀ r, 0 ≤ r → l ≤ w.cum .left r) → ∀ r, 0 ≤ r → l ≤ V.cum .left r) ∧
      shoreLaw k w (alongRay .left) R true false = inChart q.chart (chordal k V) := by
  obtain ⟨q, hq, hqs, -, -, a, ha, heq⟩ := betweenChart_left hR hav
  obtain ⟨U, hgU, hgl⟩ := betweenChart_strip hR hav
  set g := betweenChart (alongRay .left) R with hg
  have hqc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hW' := ordered_rechart hgU hgl hw.1
  set W' : Word := ⟨w.rechart g .left, []⟩ with hW'def
  have hdc := N17_2Rev.continuous_dilation ha
  have hB : shoreLaw k w (alongRay .left) R true false =
      inChart q.chart (chordal k (N61_1.wdil a W')) := by
    show inChart g (chordal k W') = _
    rw [N61_1.chordal_wdil' hk hW' ha, inChart, inChart,
      AEMeasurable.map_map_of_aemeasurable ?_
        (N17_2Chart.continuous_mapCurve hdc).measurable.aemeasurable]
    · refine Measure.map_congr ?_
      filter_upwards [N3_2.ae_trace hk hW'] with c hc
      show c.map g = (c.map (dilation a)).map q.chart
      rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc
        hdc.continuousOn (N15_6P.dil_closure ha) hqc]
      exact N17_2Chart.map_congr hc heq
    · rw [← N61_1.chordal_wdil' hk hW' ha]
      exact aemeasurable_map_chordal hk (N61_1.ordered_wdil ha hW') hqc
  set V := N61_1.wdil a W' with hV
  have hright : ∀ r, 0 ≤ r → V.cum .right r = 0 := fun r _ => by
    rw [cum_wdil_div ha, cum_right_nil]
  have hleft (r : ℝ) (hr : 0 < r) :
      V.cum .left r = w.cum .left |phiL g (-(r / a))| := by
    rw [cum_wdil_div ha, cum_rechart_left hgU hgl hw.1 (div_pos hr ha)]
  obtain ⟨r₀, hr₀, hr₀pos⟩ := ((eventually_cum_zero V .left).and self_mem_nhdsWithin).exists
  have heach (r : ℝ) (hr : 0 ≤ r) : ∃ s ≥ 0, V.cum .left r = w.cum .left s := by
    rcases hr.lt_or_eq with hr | rfl
    · exact ⟨_, abs_nonneg _, hleft r hr⟩
    · exact ⟨_, abs_nonneg _, hr₀.symm.trans (hleft r₀ hr₀pos)⟩
  refine ⟨q, hq, hqs, V, ⟨N61_1.ordered_wdil ha hW', fun s r hr => ?_⟩, hright, ?_, hB⟩
  · cases s
    · obtain ⟨u, hu, he⟩ := heach r hr
      rw [he]
      exact hw.2 .left u hu
    · rw [hright r hr]; norm_num
  · intro l hl r hr
    obtain ⟨u, hu, he⟩ := heach r hr
    exact he ▸ hl u hu

/-- The left shore law in the pocket chart. -/
theorem shoreLaw_eq_inChart {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {R : Curve}
    (hR : N4_5I.Good R) (hav : Disjoint R.realTrace Side.left.ray) :
    ∃ q : Pocket, q.ofChord R ∧ q.side = .left ∧ ∃ V : Word, V.legal ∧
      (∀ r, 0 ≤ r → V.cum .right r = 0) ∧
      shoreLaw k w (alongRay .left) R true false = inChart q.chart (chordal k V) := by
  obtain ⟨q, hq, hqs, V, hV, hright, -, hVlaw⟩ := shoreLaw_eq_inChart_preserving_lower_bound hk hw hR hav
  exact ⟨q, hq, hqs, V, hV, hright, hVlaw⟩

/-- At or above the left avoidance threshold, the resampled left path in pocket coordinates
misses both straight walls, including any marked points on them. -/
theorem shoreLaw_eq_inChart_avoiding {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    {R : Curve} (hR : N4_5I.Good R) (hav : Disjoint R.realTrace Side.left.ray)
    (hwall : ∀ r, 0 ≤ r → avoid k ≤ w.cum .left r) :
    ∃ q : Pocket, q.ofChord R ∧ q.side = .left ∧ ∃ V : Word, V.legal ∧
      shoreLaw k w (alongRay .left) R true false = inChart q.chart (chordal k V) ∧
      ∀ᵐ c ∂chordal k V, ∀ s : Side, Disjoint c.realTrace s.ray := by
  obtain ⟨q, hq, hqs, V, hV, hright, hleft, hVlaw⟩ :=
    shoreLaw_eq_inChart_preserving_lower_bound hk.1 hw hR hav
  refine ⟨q, hq, hqs, V, hV, hVlaw, ?_⟩
  have hL := ae_avoid_full_of_threshold hk hV .left (hleft (avoid k) hwall)
  have hRavoid := ae_avoid_full hk hV .right fun r hr => (hright r hr).symm.le
  filter_upwards [hL, hRavoid] with c hl hr s
  cases s
  · exact hl
  · exact hr

/-- **A chord in the left pocket chart passes the pair test.** -/
theorem pairTest_map {R : Curve} (hR : N4_5I.Good R) (hav : Disjoint R.realTrace Side.left.ray)
    {q : Pocket} (hq : q.ofChord R) (hqs : q.side = .left) {c : Curve} (hc : N4_5I.Good c)
    (hcav : Disjoint c.realTrace Side.right.ray) : PairTest (c.map q.chart, R) := by
  have hfl := first_last hR.1 hR.2.1 hR.2.2.1 hq (hqs ▸ hav)
  have hsc := hq.2.2.2.2.1
  rw [hfl.1, hfl.2, hR.2.1, hR.2.2.1] at hsc
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨-, hLo, -, -, -⟩ := map_inj hK hc.2.2.2.1 hsc.1.1.2 hsc.2 hc.1
  have himg : q.chart '' half = onSphere q.dom := hsc.1.1.1.2.2.1.image_eq
  have hbase : q.chart '' Side.left.physicalRay = Side.left.physicalRay := by
    have := base_eq hR hav hq hqs
    unfold Pocket.base bank at this
    rw [hqs] at this
    exact this
  obtain ⟨z0, -, he⟩ := dom_eq hq
  have hdomF : points q.dom ⊆ H \ R.finiteTrace := by
    rw [he]; exact connectedComponentIn_subset _ _
  -- the open trace of `c` lies in `half` or on the left ray
  have hct : ∀ y ∈ c.openTrace, y ∈ half ∨ y ∈ Side.left.physicalRay := by
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := Ioo_subset_Icc_self ht
    rcases N1_1.mem_cl_cases (hc.2.2.2.1 ⟨t, htI, rfl⟩) with h | ⟨z, hz, hze⟩
    · exfalso
      have := hc.1 htI ⟨zero_le_one, le_rfl⟩ (h.trans hc.2.2.1.symm)
      exact ht.2.ne this
    rcases hz.lt_or_eq with hz | hz
    · exact Or.inl (hze ▸ N17_2Chart.mem_half.2 hz)
    · right
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz.symm])
      have hre0 : z.re ≠ 0 := fun h0 => by
        have : c.run t = c.run 0 := by rw [hze, hc.2.1, hzr, h0]; rfl
        exact ht.1.ne' (hc.1 htI ⟨le_rfl, zero_le_one⟩ this)
      have hrepos : ¬ 0 < z.re := fun hp => Set.disjoint_left.1 hcav
        (show z.re ∈ c.realTrace from by
          show pt (z.re : ℂ) ∈ c.trace
          rw [← hzr, ← hze]; exact ⟨t, htI, rfl⟩) (show 0 < 1 * z.re by linarith)
      refine ⟨z.re, show 0 < -1 * z.re by
        rcases lt_or_gt_of_ne hre0 with h | h
        · linarith
        · exact absurd h hrepos, ?_⟩
      rw [hze, hzr]; rfl
  have hL : ∀ y ∈ (c.map q.chart).openTrace,
      y ∉ R.trace ∧ (y ∈ onSphere q.dom ∨ y ∈ Side.left.physicalRay) := by
    intro y hy
    rw [hLo] at hy
    obtain ⟨y0, hy0, rfl⟩ := hy
    rcases hct y0 hy0 with h | h
    · have hm : q.chart y0 ∈ onSphere q.dom := himg ▸ mem_image_of_mem _ h
      refine ⟨fun hR' => ?_, Or.inl hm⟩
      obtain ⟨w', hw', hwe⟩ := hm
      exact (hdomF hw').2 (show pt w' ∈ R.trace by rw [hwe]; exact hR')
    · have hm : q.chart y0 ∈ q.base := by
        show q.chart y0 ∈ q.chart '' q.side.physicalRay
        rw [hqs]; exact mem_image_of_mem _ h
      refine ⟨fun hR' => Set.disjoint_left.1 hq.2.2.2.2.2.2.1 hm hR', Or.inr ?_⟩
      rw [← hbase]; exact mem_image_of_mem _ h
  refine ⟨Set.disjoint_left.2 fun y hy => (hL y hy).1, ?_⟩
  have hmid : (c.map q.chart).run (1 / 2) ∈ (c.map q.chart).openTrace :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  rcases (hL _ hmid).2 with h | h
  · obtain ⟨z, hz, hze⟩ := h
    left
    show ChainTest ((c.map q.chart).run (1 / 2)) R
    rw [← hze]
    exact chainTest_of_mem_dom hR hav hq hqs hz
  · right
    exact Set.not_disjoint_iff.2 ⟨_, openTrace_subset_trace _ hmid, h⟩

/-- **(K): the left conditional law passes the pair test.** -/
theorem kernel_pairTest {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ R ∂chordal k (w.more 2 0),
      ∀ᵐ L ∂shoreLaw k w (alongRay .left) R true false, PairTest (L, R) := by
  filter_upwards [ae_right_path hk hw] with R hR
  obtain ⟨hRg, hav, -⟩ := hR
  obtain ⟨q, hq, hqs, V, hV, hV0, hlaw⟩ := shoreLaw_eq_inChart hk.1 hw hRg hav
  have hqc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hE : MeasurableSet {L : Curve | PairTest (L, R)} :=
    measurable_prodMk_right measurableSet_pairTest
  rw [hlaw, inChart, ae_map_iff (aemeasurable_map_chordal hk.1 hV.1 hqc) hE]
  filter_upwards [N4_5I.C3a k V hk (N5_2.ready_of_legal hV) hV,
    ae_avoid_full hk hV .right fun r hr => (hV0 r hr).ge] with c hc hcav
  exact pairTest_map hRg hav hq hqs hc hcav

/-- Once the two actual conditional laws have been identified, the pair is a
bichord for any legal ordinary word. This also gives the interface needed
for the direct pocket-graph argument at four. -/
theorem pairLaw_bichord_of_conditionals {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hL : Given (pairLaw k w) Prod.snd Prod.fst
      (fun y => shoreLaw k w (alongRay .left) y true false))
    (hR : Given (pairLaw k w) Prod.fst Prod.snd
      (fun x => shoreLaw k w x (alongRay .right) false true)) :
    Bichord k w (pairLaw k w) :=
  ⟨isProb_pairLaw hk.1 hw.1,
    ae_orderedPair_of_given_kernel hk hw hL (kernel_pairTest hk hw),hL,hR⟩

/-- **The two flow lines form an ordered pair almost surely.** -/
theorem ae_orderedPair {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (h4 : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0)) :
    ∀ᵐ z ∂pairLaw k w, OrderedPair z.1 z.2 :=
  ae_orderedPair_of_kernel hk hw h4 (kernel_pairTest hk hw)

/-- **The law of the two flow lines is a `Bichord`** (κ = 4 needs the `Raywise` words of 5.3). -/
theorem pairLaw_bichord {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (h4 : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0)) : Bichord k w (pairLaw k w) :=
  pairLaw_bichord_of_conditionals hk hw (pair_given_left hk hw h4) (pair_given_right hk hw h4)

/-- **14.1 below four, given uniqueness of `Bichord` laws.** -/
theorem n14_1_of_unique {k : ℝ} (hk : ordinary k) (hk4 : k ≠ 4) {w : Word} (hw : w.legal)
    {U : Region} {a b : Sph} {f : SphereMap} (hf : StripChart f U a b)
    (hU : ∀ ν ν', Bichord k w ν → Bichord k w ν' → ν = ν') :
    (∃! μ, BichordIn f k w μ) ∧
    ∀ μ, BichordIn f k w μ →
      μ.map Prod.fst = chordIn f k (w.more 0 2) ∧
      μ.map Prod.snd = chordIn f k (w.more 2 0) :=
  n14_1_of_pair hk hw hf.1.1.2 (pairLaw_bichord hk hw fun h => absurd h hk4) hU

/-- The raywise endpoint of the reduction to uniqueness uses precisely the raywise condition
on the original outside word. -/
theorem n14_1_of_unique_at_four {w : Word} (hw : w.legal) (hr : Raywise w)
    {U : Region} {a b : Sph} {f : SphereMap} (hf : StripChart f U a b)
    (hU : ∀ ν ν', Bichord 4 w ν → Bichord 4 w ν' → ν = ν') :
    (∃! μ, BichordIn f 4 w μ) ∧
    ∀ μ, BichordIn f 4 w μ →
      μ.map Prod.fst = chordIn f 4 (w.more 0 2) ∧
      μ.map Prod.snd = chordIn f 4 (w.more 2 0) := by
  have hk : ordinary (4 : ℝ) := ⟨by norm_num, le_rfl⟩
  have hr' : Raywise (w.more 0 2) ∧ Raywise (w.more 2 0) :=
    ⟨(raywise_more_iff w 0 2).2 hr, (raywise_more_iff w 2 0).2 hr⟩
  exact n14_1_of_pair hk hw hf.1.1.2 (pairLaw_bichord hk hw fun _ => hr') hU

end IGBlueprint.Lib.N14_1
