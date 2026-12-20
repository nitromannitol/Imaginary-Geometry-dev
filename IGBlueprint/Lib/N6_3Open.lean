import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N37_3G1
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N6_3Adj

/-!
# Node 6.3: the null half of `hgerm` from the opening comparison (node 4.1)

The null half asks that the unzipping chart `U` keep the null germ sets of the terminal reference
`termRef k u v = inChart exchange (adjLaw k u v)`. Conjugating by the exchange, this is a
statement about the adjacent chord near `0` and the chart `conjX U = exchange ∘ U ∘ exchange`,
which fixes `0` (`null_of_open`).

Node 4.1 compares the segments of two launches that match on a nest. With the identity launch
and a launch `B` whose segment is the image of the chord under `conjX U` near `0`, the
two segment laws are equivalent (`null_transfer`). The law of the curve part of the coupling is
the chord (`paired_fst`), and germ sets are read off small stubs (`germ_congr`).

What is left is the geometry of the launch: `OpenLaunch k u v U` below.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.StageMarkov

local notation "I" => unitInterval

/-! ### The curve part of the coupling is the chord -/

theorem paired_fst {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (paired k w).map Prod.fst = chordal k w := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, -⟩, hae⟩, -, hlaw⟩ := N37_3.coupled_spec hk hw
  have hR : Runs k w e.law X := ⟨hXm, ⟨F, B, ⟨hP, hC.1⟩⟩, hae⟩
  have hhm : Measurable h := hC.2.1
  rw [chordal_eq_raw hk hw hR]
  unfold paired
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (N37_3.aemeasurable_pathPair hk hw)]
  have e1 : (coupled k w).map (Prod.fst ∘ fun a : Stage × HField => (a.1.path, a.2)) =
      (coupled k w).map fun a => Curve.ofRaw (PathMeasurable.raw a.1) := by
    refine Measure.map_congr ?_
    filter_upwards [N37_3.ae_good2 hk hw] with a ha
    exact PathMeasurable.path_eq_raw ha.1
  have hg : Measurable fun a : Stage × HField => Curve.ofRaw (PathMeasurable.raw a.1) :=
    PathMeasurable.measurable_path'.comp measurable_fst
  rw [e1, ← hlaw, Measure.map_map hg (hXm.prodMk hhm)]
  rfl

/-! ### Germ sets are read off stubs -/

theorem germ_congr {G : Set Curve} (hG : Germ stubSeq G) (M : ℕ) {c d : Curve}
    (h : c.stub (rad M) = d.stub (rad M)) : c ∈ G ↔ d ∈ G := by
  obtain ⟨B, -, hB⟩ := MeasurableSpace.measurableSet_comap.1 (hG M)
  rw [← hB]
  show c.stub (rad M) ∈ B ↔ d.stub (rad M) ∈ B
  rw [h]

/-- The exchange pulls germ sets back to germ sets. -/
theorem germ_exchange {G : Set Curve} (hG : Germ stubSeq G) :
    Germ stubSeq ((fun c : Curve => c.map exchange) ⁻¹' G) := by
  intro M
  obtain ⟨B, hB, hBG⟩ := MeasurableSpace.measurableSet_comap.1 (hG M)
  refine MeasurableSpace.measurableSet_comap.2
    ⟨N1_1.cmap iso_exchange ⁻¹' B, N1_1.measurable_cmap iso_exchange hB, ?_⟩
  ext c
  rw [← hBG]
  show N1_1.cmap iso_exchange (c.stub (rad M)) ∈ B ↔ (c.map exchange).stub (rad M) ∈ B
  rw [N1_1.map_eq_cmap iso_exchange c, stub_cmap]

/-! ### The comparison of node 4.1 for null sets -/

/-- **Null transfer through two matching launches.** The identity launch and a launch `B` of the
same word on a valid nest. If a measurable `G` is read on the identity segment as on the chord,
and on the segment of `B` as on the image of the chord under `Φ`, then the chord keeps the
null set `G` null after `Φ`. -/
theorem null_transfer {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) {N : Nest} (hN : N.valid)
    {B : Launch} (hBw : B.word = w)
    (hEq : Equivalent ((N37_3.idLaunch w).experiment N k) (B.experiment N k))
    (hSBm : AEMeasurable (fun x : Curve × HField => (B.segment N x.1, B.localField N k x.2))
      (paired k w)) {Φ : SphereMap} (hΦ : Continuous Φ)
    {G : Set Curve} (hG : MeasurableSet G)
    (hA : ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
      (c.through N.inner.edge.trace ∈ G ↔ c ∈ G))
    (hBG : ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
      (B.segment N c ∈ G ↔ c.map Φ ∈ G))
    (h0 : chordal k w G = 0) : chordal k w ((fun c : Curve => c.map Φ) ⁻¹' G) = 0 := by
  set SA := fun x : Curve × HField =>
    ((N37_3.idLaunch w).segment N x.1, (N37_3.idLaunch w).localField N k x.2) with hSA
  set SB := fun x : Curve × HField => (B.segment N x.1, B.localField N k x.2) with hSB
  have hexA : (N37_3.idLaunch w).experiment N k = (paired k w).map SA := rfl
  have hexB : B.experiment N k = (paired k w).map SB := by
    show (paired k B.word).map _ = _
    rw [hBw]
  have hT : MeasurableSet (Prod.fst ⁻¹' G : Set (Curve × Fld N.middle.inside)) :=
    measurable_fst hG
  -- the identity side is measurable
  have hSAm : AEMeasurable SA (paired k w) := by
    have hmeas : AEMeasurable (fun x : Curve × HField =>
        (x.1.through N.inner.edge.trace, restrictField N.middle.inside x.2)) (paired k w) :=
      (N37_3.MC k w N hN).prodMk
        ((N37_3.measurable_restrict_middle hN).comp measurable_snd).aemeasurable
    refine hmeas.congr ?_
    filter_upwards [N37_3.ae_paired_geom hk hw.1] with x hx
    show (x.1.through N.inner.edge.trace, restrictField N.middle.inside x.2) = SA x
    rw [hSA]
    simp only
    rw [N37_3.segment_id hN w hx.1 hx.2, N37_3.localField_id hN k w]
  have hAT : (N37_3.idLaunch w).experiment N k (Prod.fst ⁻¹' G) = 0 := by
    rw [hexA, Measure.map_apply_of_aemeasurable hSAm hT]
    have e : (paired k w) (SA ⁻¹' (Prod.fst ⁻¹' G)) = (paired k w) (Prod.fst ⁻¹' G) := by
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [N37_3.ae_paired_geom hk hw.1] with x hx
      show (N37_3.idLaunch w).segment N x.1 ∈ G ↔ x.1 ∈ G
      rw [N37_3.segment_id hN w hx.1 hx.2]
      exact hA x.1 hx.1 hx.2
    rw [e, ← Measure.map_apply measurable_fst hG, paired_fst hk hw.1, h0]
  have hBT : B.experiment N k (Prod.fst ⁻¹' G) = 0 := hEq.2 hAT
  rw [hexB, Measure.map_apply_of_aemeasurable hSBm hT] at hBT
  have hGΦ : MeasurableSet ((fun c : Curve => c.map Φ) ⁻¹' G) := N61_1.measurable_cmap hΦ hG
  rw [← paired_fst hk hw.1, Measure.map_apply measurable_fst hGΦ]
  have e : (paired k w) (Prod.fst ⁻¹' ((fun c : Curve => c.map Φ) ⁻¹' G)) =
      (paired k w) (SB ⁻¹' (Prod.fst ⁻¹' G)) := by
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [N37_3.ae_paired_geom hk hw.1] with x hx
    show x.1.map Φ ∈ G ↔ B.segment N x.1 ∈ G
    exact (hBG x.1 hx.1 hx.2).symm
  rw [e, hBT]

/-! ### The conjugated chart and the open launch -/

/-- The chart conjugated by the exchange: it acts near `0` as the chart acts near `pole`. -/
def conjX (f : SphereMap) : SphereMap := exchange ∘ f ∘ exchange

theorem continuous_conjX {f : SphereMap} (hf : Continuous f) : Continuous (conjX f) :=
  iso_exchange.continuous.comp (hf.comp iso_exchange.continuous)

/-- **The open launch of a chart**: a valid nest and a launch of the adjacent word, matching the
identity launch, whose segment is the image of the chord under `conjX f` on small stubs, while
the identity segment keeps the small stubs of the chord. -/
def OpenLaunch (k u v : ℝ) (f : SphereMap) : Prop :=
  ∃ N : Nest, N.valid ∧ ∃ B : Launch, B.word = Word.adjacent u v ∧ B.valid N ∧
    (N37_3.idLaunch (Word.adjacent u v)).matchesOn N k B ∧
    AEMeasurable (fun x : Curve × HField => (B.segment N x.1, B.localField N k x.2))
      (paired k (Word.adjacent u v)) ∧ ∃ M : ℕ, ∀ c : Curve,
      c.start = pt 0 → c.trace ⊆ closure half →
        (c.through N.inner.edge.trace).stub (rad M) = c.stub (rad M) ∧
        (B.segment N c).stub (rad M) = (c.map (conjX f)).stub (rad M)

theorem map_exchange_conjX {f : SphereMap} (hf : Continuous f) (c : Curve) :
    (c.map (conjX f)).map exchange = (c.map exchange).map f := by
  have hx := iso_exchange.continuous
  rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
      (continuous_conjX hf).continuousOn (mapsTo_univ _ _) hx.continuousOn,
    N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hx.continuousOn
      (mapsTo_univ _ _) hf.continuousOn]
  congr 1
  funext x
  show exchange (exchange (f (exchange x))) = f (exchange x)
  exact N3_2.exchange_exchange _

/-- **The null half for one chart**, from its open launch. -/
theorem null_of_open {k : ℝ} (hk : 0 < k) {u v : ℝ} (hu : -2 < u) (hv : -2 < v) {f : SphereMap}
    (hf : Continuous f) (hopen : OpenLaunch k u v f) (G : Set Curve) (hG : Germ stubSeq G)
    (h0 : termRef k u v G = 0) : termRef k u v ((fun c : Curve => c.map f) ⁻¹' G) = 0 := by
  obtain ⟨N, hN, B, hBw, hB, hm, hSBm, M, hM⟩ := hopen
  have hx := iso_exchange.continuous
  set G' := (fun c : Curve => c.map exchange) ⁻¹' G with hG'
  have hG'g : Germ stubSeq G' := germ_exchange hG
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hG'm : MeasurableSet G' := germ_measurable (measurable_stub _) hG'g
  have hmx : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap hx
  have h0' : adjLaw k u v G' = 0 := by
    rw [← h0]
    show _ = (adjLaw k u v).map (fun c : Curve => c.map exchange) G
    rw [Measure.map_apply hmx hGm]
  have hfm : MeasurableSet ((fun c : Curve => c.map f) ⁻¹' G) := N61_1.measurable_cmap hf hGm
  show (adjLaw k u v).map (fun c : Curve => c.map exchange) ((fun c : Curve => c.map f) ⁻¹' G) = 0
  rw [Measure.map_apply hmx hfm]
  have e : (fun c : Curve => c.map exchange) ⁻¹' ((fun c : Curve => c.map f) ⁻¹' G) =
      (fun c : Curve => c.map (conjX f)) ⁻¹' G' := by
    ext c
    show (c.map exchange).map f ∈ G ↔ (c.map (conjX f)).map exchange ∈ G
    rw [map_exchange_conjX hf]
  rw [e]
  have hwr := N37_3.adjacent_ready hu hv
  have hEq := ((n4_1 k hk).1 N (N37_3.idLaunch _) B hN (N37_3.idLaunch_valid hN hwr) hB hm).1
  exact null_transfer hk hwr hN hBw hEq hSBm (continuous_conjX hf) hG'm
    (fun c h1 h2 => germ_congr hG'g M (hM c h1 h2).1)
    (fun c h1 h2 => germ_congr hG'g M (hM c h1 h2).2) h0'

/-! ### Node 6.3 from `hid` and the open launches -/

/-- **Node 6.3 from the terminal identification and the open launch of every unzipping chart.** -/
theorem n6_3_of_hid_open (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hopen : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a =>
      OpenLaunch k (w.total .right) (w.total .left) (N6_3Inv.uzChart a.toDrive.realDriver t)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_hid_null k w hk hw hid fun t ht =>
    ((uzChart_cont_run hk.1 hw ht).and (hopen t ht)).mono fun _ h G hG h0 =>
      null_of_open hk.1 (total_gt hw .right) (total_gt hw .left) h.1 h.2 G hG h0

/-! ### The identity segment keeps small stubs -/

/-- Cutting a raw curve after its exit from a ball keeps its stub. -/
theorem stub_cutR {p : RawCurve} {σ : I} (hσ : 0 < (σ : ℝ)) {r : ℝ} (hr : 0 < r)
    (hhit : r ≤ sdist (p 0) (p σ)) :
    (Curve.ofRaw (cutR p σ)).stub r = (Curve.ofRaw p).stub r := by
  set χ : I → I := fun u => projIcc 0 1 zero_le_one ((u : ℝ) / σ) with hχ
  have hχc : Continuous χ :=
    continuous_projIcc.comp (continuous_subtype_val.div_const _)
  have hχm : Monotone χ := fun u u' h =>
    monotone_projIcc zero_le_one (div_le_div_of_nonneg_right h hσ.le)
  have hχ0 : χ 0 = 0 := by
    show projIcc 0 1 zero_le_one (((0 : I) : ℝ) / σ) = 0
    simp
  have hχ1 : χ 1 = 1 := by
    show projIcc 0 1 zero_le_one (((1 : I) : ℝ) / σ) = 1
    rw [projIcc_of_right_le _ (by rw [Set.Icc.coe_one, le_div_iff₀ hσ, one_mul]; exact σ.2.2)]
    rfl
  set p₂ : RawCurve := (cutR p σ).comp ⟨χ, hχc⟩ with hp₂
  have hq2 : Curve.ofRaw p₂ = Curve.ofRaw (cutR p σ) :=
    ofRaw_comp_mono hχc hχm hχ0 hχ1 fun _ => rfl
  have heq : ∀ u ≤ σ, p u = p₂ u := by
    intro u hu
    show p u = p (N2_9.tmul σ (χ u))
    congr 1
    apply Subtype.ext
    have hle : (u : ℝ) / σ ≤ 1 := (div_le_one hσ).2 hu
    show (u : ℝ) = σ * (projIcc 0 1 zero_le_one ((u : ℝ) / σ) : ℝ)
    rw [projIcc_of_mem _ ⟨div_nonneg u.2.1 hσ.le, hle⟩]
    field_simp
  rw [← hq2]
  exact (stub_congr hr heq ⟨σ, le_rfl, hhit⟩).symm

/-- **Cutting at a closed set outside a ball keeps the stub of that radius.** -/
theorem stub_through {c : Curve} {A : Set Sph} (hA : IsClosed A) {r : ℝ} (hr : 0 < r)
    (hAr : A ⊆ outside c.start r) : (c.through A).stub r = c.stub r := by
  set p := c.rep with hpdef
  have hc' : Curve.ofRaw p = c := N17_2Chart.ofRaw_rep c
  by_cases hex : ∃ u, p u ∈ A
  · obtain ⟨σ, hσ, hmin⟩ := exists_first_raw p hA hex
    have hσr : r ≤ sdist (p 0) (p σ) := by
      have h := hAr hσ
      rw [outside_eq, start_eq_rep] at h
      exact h
    have hne : p σ ≠ p 0 := fun h => by
      rw [h, CurveBorel.sdist_self] at hσr
      linarith
    have hσpos : 0 < (σ : ℝ) := by
      rcases eq_or_lt_of_le σ.2.1 with h | h
      · exact absurd (by rw [show σ = 0 from Subtype.ext h.symm]) hne
      · exact h
    have ht : c.through A = Curve.ofRaw (cutR p σ) := by
      rw [← hc']
      exact through_ofRaw (clock_pos_of_ne hne) hσ hmin
    rw [ht, stub_cutR hσpos hr hσr, hc']
  · have hall : ∀ u : I, c.rep u ∉ A := fun u hu => hex ⟨u, hu⟩
    show (c.part 0 (c.firstTime A)).stub r = _
    rw [N2_9.firstTime_eq_one hall, N1_1.part_zero_one]

theorem trace_sub (c : Curve) : c.trace ⊆ c.openTrace ∪ {c.start, c.finish} := by
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact Or.inr (Or.inl (by rw [← h0]; rfl))
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact Or.inr (Or.inr (by rw [h1]; rfl))
  · exact Or.inl ⟨t, ⟨h0, h1⟩, rfl⟩

theorem zero_not_mem_edge {A : Cap} (hA : A.valid) : pt 0 ∉ A.edge.trace := by
  intro h
  have hreal : ∀ x : ℝ, x ≠ 0 → pt 0 ≠ realPt x := fun x hx he => by
    have e : (0 : ℂ) = (x : ℂ) := OnePoint.coe_injective he
    exact hx (Complex.ofReal_injective e.symm)
  rcases trace_sub _ h with h1 | h2
  · obtain ⟨z, hz, hz0⟩ := hA.2.2.1.1.2.1 h1
    have e : z = 0 := OnePoint.coe_injective hz0
    have him : (0 : ℝ) < z.im := hz
    rw [e, Complex.zero_im] at him
    exact lt_irrefl 0 him
  · rcases h2 with h | h
    · rw [hA.2.2.2.1] at h
      exact hreal A.l hA.1.ne h
    · rw [hA.2.2.2.2.1] at h
      exact hreal A.r hA.2.1.ne' h

theorem exists_rad_edge {A : Cap} (hA : A.valid) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, A.edge.trace ⊆ outside (pt 0) (rad M) := by
  have hK := N37_3.isCompact_trace A.edge
  rcases A.edge.trace.eq_empty_or_nonempty with he | hne
  · exact ⟨0, fun M _ => by rw [he]; exact empty_subset _⟩
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hK.exists_isMinOn hne (continuous_sdist_map continuous_id (pt 0)).continuousOn
  have hpos : 0 < sdist (pt 0) x₀ := by
    rcases (IGBlueprint.Lib.sdist_nonneg (pt 0) x₀).lt_or_eq with h | h
    · exact h
    · have hx : x₀ = pt 0 := (N1_2.eq_of_sdist_eq_zero h.symm).symm
      exact absurd (hx ▸ hx₀) (zero_not_mem_edge hA)
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hpos
  refine ⟨M₀, fun M hM y hy => ?_⟩
  rw [outside_eq]
  have h1 : sdist (pt 0) x₀ ≤ sdist (pt 0) y := isMinOn_iff.1 hmin y hy
  have h2 : rad M ≤ rad M₀ := rad_anti hM
  have h3 : rad M₀ < sdist (pt 0) x₀ := hM₀
  show rad M ≤ sdist (pt 0) y
  linarith

/-- **The identity segment of a valid nest keeps the small stubs of a curve from `0`.** -/
theorem through_inner_stub {N : Nest} (hN : N.valid) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ c : Curve, c.start = pt 0 →
      (c.through N.inner.edge.trace).stub (rad M) = c.stub (rad M) := by
  obtain ⟨M₀, h⟩ := exists_rad_edge hN.1
  exact ⟨M₀, fun M hM c hc => stub_through (N37_3.isCompact_trace _).isClosed (rad_pos M)
    (by rw [hc]; exact h M hM)⟩

/-- **The segment launch of a chart**: `OpenLaunch` without its identity clause, which holds on
every valid nest (`through_inner_stub`). -/
def SegLaunch (k u v : ℝ) (f : SphereMap) : Prop :=
  ∃ N : Nest, N.valid ∧ ∃ B : Launch, B.word = Word.adjacent u v ∧ B.valid N ∧
    (N37_3.idLaunch (Word.adjacent u v)).matchesOn N k B ∧
    AEMeasurable (fun x : Curve × HField => (B.segment N x.1, B.localField N k x.2))
      (paired k (Word.adjacent u v)) ∧ ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ c : Curve,
      c.start = pt 0 → c.trace ⊆ closure half →
        (B.segment N c).stub (rad M) = (c.map (conjX f)).stub (rad M)

theorem openLaunch_of_seg {k u v : ℝ} {f : SphereMap} (h : SegLaunch k u v f) :
    OpenLaunch k u v f := by
  obtain ⟨N, hN, B, hBw, hB, hm, hSBm, M₁, hM₁⟩ := h
  obtain ⟨M₀, hM₀⟩ := through_inner_stub hN
  exact ⟨N, hN, B, hBw, hB, hm, hSBm, max M₀ M₁, fun c h1 h2 =>
    ⟨hM₀ _ (le_max_left _ _) c h1, hM₁ _ (le_max_right _ _) c h1 h2⟩⟩

/-- **Node 6.3 from the terminal identification and the segment launch of every unzipping
chart.** -/
theorem n6_3_of_hid_seg (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hseg : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a =>
      SegLaunch k (w.total .right) (w.total .left) (N6_3Inv.uzChart a.toDrive.realDriver t)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_hid_open k w hk hw hid fun t ht => (hseg t ht).mono fun _ h => openLaunch_of_seg h

/-! ### The adjacent case of `hid` -/

/-- **The terminal identification of every adjacent word**, from the frozen 3.2. -/
theorem termIdent_adjacent {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b) :
    TermIdent k (Word.adjacent a b) :=
  termIdent_adj (n3_2 k a b hk ha hb)

end IGBlueprint.Lib.N6_3
