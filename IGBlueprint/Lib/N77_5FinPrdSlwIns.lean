import IGBlueprint.Lib.N77_5FinPrdSlwMid

/-!
# 77.5, `SecondLaw`: the middle piece in the lens and its image

`between_run`: the piece of a simple curve between two of its points. `md_in`: a path from the tip off the two paths runs in the image of the chart `Dom`.
`map_open`: the interior of the image of a path which stays in the open half-plane. `tip_in`, `half_of`: the middle path runs in the component with both
tips if and only if the piece of the chord stays in the open half-plane.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch outS Nice Chord)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

theorem first_run {T : Curve} (hT : T.Simple) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : T.firstTime {T.run a} = a := by
  have h3 : {u ∈ unitInterval | T.run u ∈ ({T.run a} : Set Sph)} = {a} := by
    ext u; constructor
    · exact fun h => hT h.1 ha h.2
    · rintro rfl; exact ⟨ha, rfl⟩
  unfold Curve.firstTime
  rw [h3, csInf_pair]
  exact inf_eq_right.2 ha.2

theorem between_run {T : Curve} (hT : T.Simple) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    T.between (T.run a) (T.run b) = T.part a b := by
  show T.part (T.firstTime _) (T.firstTime _) = _
  rw [first_run hT ha, first_run hT hb]

theorem open_part {T : Curve} (hT : T.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (T.part a b).openTrace = T.run '' Ioo a b := by
  rw [N9_3Fin.openTrace_simple (N4_5B.simple_part hT ha hab hb), N15_1.trace_part T ha hab.le hb, N31_6.start_part, N1_1J.part_finish]
  ext p; constructor
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    exact ⟨u, ⟨hu.1.lt_of_ne fun e => h (.inl (e ▸ rfl)), hu.2.lt_of_ne fun e => h (.inr (e ▸ rfl))⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hu.1.le, hu.2.le.trans hb⟩
    refine ⟨⟨u, Ioo_subset_Icc_self hu, rfl⟩, fun h => h.elim (fun h => ?_) fun h => ?_⟩
    · exact hu.1.ne (hT ⟨ha, hab.le.trans hb⟩ hu' h.symm)
    · exact hu.2.ne (hT hu' ⟨ha.trans hab.le, hb⟩ h)

/-- The middle piece is off the head and the tail. -/
theorem part_off {T : Curve} (hT : T.Simple) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Disjoint (T.part a b).openTrace (kept (hts T a b)) := by
  rw [open_part hT ha.le hab hb.le]
  refine disjoint_left.2 ?_
  rintro _ ⟨u, hu, rfl⟩ (h | h)
  · have h' : T.run u ∈ (T.part 0 a).trace := h
    rw [N15_1.trace_part T le_rfl ha.le (hab.trans hb).le] at h'
    obtain ⟨v, hv, e⟩ := h'
    have := hT ⟨hv.1, hv.2.trans (hab.trans hb).le⟩ ⟨ha.le.trans hu.1.le, hu.2.le.trans hb.le⟩ e
    linarith [hv.2, hu.1]
  · have h' : T.run u ∈ (T.part b 1).rev.trace := h
    rw [N14_1.trace_rev_eq, N15_1.trace_part T (ha.trans hab).le hb.le le_rfl] at h'
    obtain ⟨v, hv, e⟩ := h'
    have := hT ⟨(ha.trans hab).le.trans hv.1, hv.2⟩ ⟨ha.le.trans hu.1.le, hu.2.le.trans hb.le⟩ e
    linarith [hv.1, hu.2]

/-- **A path from the tip off the two paths runs in the image of the chart.** -/
theorem md_in {z : Curve × Curve} (hz : Tips z) {g : SphereMap} (hg : Dom z g) {m : Curve} (h0 : m.start = z.1.finish)
    (h : m.openTrace ⊆ half \ kept z) : m.openTrace ⊆ g '' half := by
  obtain ⟨O, hO, hbO, hc⟩ := Sup.tip_local hz.simple hz.tip hz.off (Sup.trace_shut z.2) hz.apart
  have n1 : ∃ y ∈ g '' half, y ∈ O \ kept z := by
    have h4 : g ⁻¹' O ∈ 𝓝[closure half] (pt 0) :=
      (hg.fine.cont _ pt_zero_mem).tendsto (by rw [hg.zero]; exact hO.mem_nhds hbO)
    obtain ⟨O', hO', heO, hsub⟩ := mem_nhdsWithin.1 h4
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 pt_zero_mem O' hO' heO
    exact ⟨g y, ⟨y, hy, rfl⟩, hsub ⟨hyO, subset_closure hy⟩, (hg.sub ⟨y, hy, rfl⟩).2⟩
  have n2 : ∃ y ∈ m.openTrace, y ∈ O \ kept z := by
    have h4 : m.run ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
      (N17_2Window.continuous_run m).continuousAt.preimage_mem_nhds (hO.mem_nhds (by show m.start ∈ O; rw [h0]; exact hbO))
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 h4
    have hu : min (ε / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
    have hy : m.run (min (ε / 2) (1 / 2)) ∈ m.openTrace := ⟨_, hu, rfl⟩
    refine ⟨_, hy, hs ?_, (h hy).2⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨y, hy, hyO⟩ := n1
  obtain ⟨y', hy', hyO'⟩ := n2
  obtain ⟨D, d1, d2, d3, d4⟩ := hc y hyO y' hyO'
  obtain ⟨p, -, e⟩ := hg.comp
  rw [e] at hy ⊢
  rw [connectedComponentIn_eq hy]
  have h2 : IsPreconnected m.openTrace := isPreconnected_Ioo.image _ (N17_2Window.continuous_run m).continuousOn
  exact (d1.union y' d4 hy' h2).subset_connectedComponentIn (.inl d3) (union_subset d2 h) |>.trans' subset_union_right

variable {Y X : Curve} {ι : Type} {L : ι → Lens} {i : ι} {s t a b : ℝ} {g : SphereMap}

theorem map_open (hF : Fam Y L) (hX : Nice X Y) {m : Curve} (hs : m.Simple) (hm : m.trace ⊆ half) :
    (m.map (lensMap (L i))).openTrace = lensMap (L i) '' m.openTrace := by
  have hc := lens_cont' hF hX i
  have hmc : m.trace ⊆ closure half := hm.trans subset_closure
  obtain ⟨h0, h1, h2⟩ := N7_3Fin.map_facts hmc hc
  have hK : IsCompact m.trace := isCompact_Icc.image (N17_2Window.continuous_run m)
  have hi : InjOn (lensMap (L i)) m.trace := fun p hp q hq e => lens_inj hF hX i (hmc hp) (hm hq) e
  have hs' := N9_3Fin.simple_map' hK hs subset_rfl (hc.mono hmc) hi
  rw [N9_3Fin.openTrace_simple hs', N9_3Fin.openTrace_simple hs, h0, h1, h2]
  have m0 : m.start ∈ m.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have m1 : m.finish ∈ m.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  ext p; constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, fun h' => h (h'.imp (fun e => by rw [e]) fun e => by rw [mem_singleton_iff.1 e]; rfl)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, fun h' => h (h'.imp (fun e => hi hz m0 e) fun e => hi hz m1 e)⟩

/-- The piece of the chord, with its ends. -/
theorem piece_half (hF : Fam Y L) (hX : Nice X Y) (T : Two Y (L i) X s t a b) (h : ((ch Y (L i) X).part a b).openTrace ⊆ half) :
    ((ch Y (L i) X).part a b).trace ⊆ half := by
  have hc := chord_of hF hX i
  rw [open_part hc.1 T.one.1.1.le T.lt T.two.1.2.le] at h
  rw [N15_1.trace_part _ T.one.1.1.le T.lt.le T.two.1.2.le]
  rintro _ ⟨u, hu, rfl⟩
  rcases hu.1.eq_or_lt with e | h1
  · exact e ▸ T.one.2.1
  rcases hu.2.eq_or_lt with e | h2
  · exact e ▸ T.two.2.1
  · exact h ⟨u, ⟨h1, h2⟩, rfl⟩

/-- **If the piece stays in the open half-plane, the middle path runs in the component.** -/
theorem tip_in (hF : Fam Y L) (hX : Nice X Y) (T : Two Y (L i) X s t a b) (hg : Dom (hts (ch Y (L i) X) a b) g)
    (h : ((ch Y (L i) X).part a b).openTrace ⊆ half) :
    (mid (retainedPair X s t).1 (outS (retainedPair X s t)) X).openTrace ⊆ (lensMap (L i) ∘ g) '' half := by
  have hc := chord_of hF hX i
  have h1 := md_in (hts_tips hF hX T) hg (m := (ch Y (L i) X).part a b) (by rw [N31_6.start_part, (hts_fin _ a b).1])
    fun p hp => ⟨h hp, disjoint_left.1 (part_off hc.1 T.one.1.1 T.lt T.two.1.2) hp⟩
  rw [mid_eq hF hX T, map_open hF hX (N4_5B.simple_part hc.1 T.one.1.1.le T.lt T.two.1.2.le) (piece_half hF hX T h), image_comp]
  exact image_mono h1

/-- **If the middle path stays off the second path, the piece stays in the open half-plane.** -/
theorem half_of (hF : Fam Y L) (hX : Nice X Y) (T : Two Y (L i) X s t a b)
    (hA : (retainedPair X s t).1.finish ∉ Y.trace) (hD : (outS (retainedPair X s t)).start ∉ Y.trace)
    (h : Disjoint (mid (retainedPair X s t).1 (outS (retainedPair X s t)) X).openTrace Y.trace) :
    ((ch Y (L i) X).part a b).openTrace ⊆ half := by
  have hc := chord_of hF hX i
  have hcl : ((ch Y (L i) X).part a b).trace ⊆ closure half := by
    rw [N15_1.trace_part _ T.one.1.1.le T.lt.le T.two.1.2.le]
    rintro _ ⟨u, hu, rfl⟩
    exact hc.2.2.2 ⟨u, ⟨T.one.1.1.le.trans hu.1, hu.2.trans T.two.1.2.le⟩, rfl⟩
  obtain ⟨h0, h1, h2⟩ := N7_3Fin.map_facts hcl (lens_cont' hF hX i)
  rw [mid_eq hF hX T] at h
  rintro p ⟨u, hu, rfl⟩
  by_contra hn
  have hp : ((ch Y (L i) X).part a b).run u ∈ ((ch Y (L i) X).part a b).trace := ⟨u, Ioo_subset_Icc_self hu, rfl⟩
  have h3 := lens_rim hF hX i (hcl hp) hn
  have h4 : lensMap (L i) (((ch Y (L i) X).part a b).run u) ∈ (((ch Y (L i) X).part a b).map (lensMap (L i))).trace := by
    rw [h2]; exact ⟨_, hp, rfl⟩
  obtain ⟨v, hv, e⟩ := h4
  rcases hv.1.eq_or_lt with e0 | h5
  · refine hA ?_
    rw [← T.one.2.2]
    rw [← e, ← e0] at h3
    have : (((ch Y (L i) X).part a b).map (lensMap (L i))).run 0 = _ := h0
    rw [this, N31_6.start_part] at h3
    exact h3
  rcases hv.2.eq_or_lt with e0 | h6
  · refine hD ?_
    rw [← T.two.2.2]
    rw [← e, e0] at h3
    have : (((ch Y (L i) X).part a b).map (lensMap (L i))).run 1 = _ := h1
    rw [this, N1_1J.part_finish] at h3
    exact h3
  · exact disjoint_left.1 h ⟨v, ⟨h5, h6⟩, rfl⟩ (e ▸ h3)

end IGBlueprint.Lib.N77_5FinPrd.Slw
