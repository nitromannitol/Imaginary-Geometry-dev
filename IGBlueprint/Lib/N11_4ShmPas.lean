import IGBlueprint.Lib.N11_4ScaLan
import IGBlueprint.Lib.N11_4SgsThn
import IGBlueprint.Lib.N11_4SgsOff
import IGBlueprint.Lib.N11_4SglLaw

/-! # Node 11.4, the walk of one environment: almost every walk

`Fair`: a walk is simple, starts at its end point, keeps off the middle, and contains no interval of the flank where the wall is positive. `fair_ae`: almost every walk of a
lane is fair, for every wall. `bank_box`: near a boxed end the flank lies on the wall and the wall of the pass is positive there. `fair_thin`: so a fair walk contains no
interval of the wall there. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Sdp (Lane eta)
open IGBlueprint.Lib.N11_4Sdj (Geo Before ThinAt)
open IGBlueprint.Lib.N12_2Fin (bp bp_cont)
open IGBlueprint.Lib.N9_3Fin (Rim)
open IGBlueprint.Lib.N11_4Strokes (upLaw)

variable {A : Scheme} {Φ : Strand A} {x y c : Curve} {w : Wall} {φ : SphereMap} {t s : Side} {a : End} {η : Curve} {V : Region} {k d : ℝ}

/-- A walk along the flank `r ↦ φ (bp t r)` with the wall `w`, beside the middle `x`. -/
structure Fair (x : Curve) (t : Side) (w : Wall) (φ : SphereMap) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = φ (pt 0)
  fin : c.finish = φ pole
  sub : c.trace ⊆ closure half
  im : c.trace ⊆ φ '' closure half
  off : Disjoint c.trace x.openTrace
  bare : ∀ q r : ℝ, 0 < q → q < r → (∀ v ∈ Icc q r, φ (bp t v) ∈ c.trace) → ∃ v ∈ Icc q r, w.val v ≤ 0

theorem lane (hy : Before Φ y) (hx : Middle x) (b : BedOf Φ x y w φ) : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (sd Φ) φ (φ '' half) := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · obtain ⟨-, rfl⟩ := b.up hi
    exact N11_4Sca.lane₁ hi hx
  · obtain ⟨a, v, hB, -, rfl⟩ := b.down hi
    exact N11_4Sca.lane₂ hi hx hB (hy hi).1 (hy hi).2.1

theorem maps (K : Lane a s η x t φ V) : MapsTo φ (closure half) (closure half) := fun p hp => by
  have h1 := K.chart.2.image_closure (mem_image_of_mem φ hp)
  rw [show φ '' half = V from K.chart.1.2.2.1.image_eq] at h1
  exact closure_mono K.sub h1

section
attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem meas_bare (hφ : ContinuousOn φ (closure half)) :
    MeasurableSet {c : Curve | ∀ q r : ℝ, 0 < q → q < r → (∀ v ∈ Icc q r, φ (bp t v) ∈ c.trace) → ∃ v ∈ Icc q r, w.val v ≤ 0} := by
  have cb : Continuous fun v => φ (bp t v) := hφ.comp_continuous (bp_cont _) fun _ => realPt_mem _
  have mt : ∀ p : Sph, MeasurableSet {c : Curve | p ∈ c.trace} := fun p =>
    (measurable_const.prodMk measurable_id : Measurable fun c : Curve => (p, c)) ExtWangWuLevel.measurableSet_mem_trace_pair
  have e : {c : Curve | ∀ q r : ℝ, 0 < q → q < r → (∀ v ∈ Icc q r, φ (bp t v) ∈ c.trace) → ∃ v ∈ Icc q r, w.val v ≤ 0} =
      ⋂ q : ℚ, ⋂ r : ℚ, {c | (0 < (q : ℝ) ∧ (q : ℝ) < r ∧ ¬∃ v ∈ Icc (q : ℝ) r, w.val v ≤ 0) → ¬∀ v : ℚ, (v : ℝ) ∈ Icc (q : ℝ) r → φ (bp t v) ∈ c.trace} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro h q r ⟨h1, h2, h3⟩ h4
      refine h3 (h q r h1 h2 fun v hv => ?_)
      have hcl : IsClosed {v : ℝ | φ (bp t v) ∈ c.trace} := (N9_8.isClosed_trace c).preimage cb
      have hd : v ∈ closure (Ioo (q : ℝ) r ∩ range ((↑) : ℚ → ℝ)) := by
        have h5 : Ioo (q : ℝ) r ⊆ closure (Ioo (q : ℝ) r ∩ range ((↑) : ℚ → ℝ)) := Dense.open_subset_closure_inter Rat.denseRange_cast isOpen_Ioo
        exact closure_minimal h5 isClosed_closure (by rw [closure_Ioo h2.ne]; exact hv)
      refine hcl.closure_subset_iff.2 ?_ hd
      rintro _ ⟨hz, z, rfl⟩
      exact h4 z ⟨hz.1.le, hz.2.le⟩
    · intro h q r h1 h2 h4
      by_contra h3
      obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn h2
      obtain ⟨r', hr1, hr2⟩ := exists_rat_btwn hq2
      refine h q' r' ⟨h1.trans hq1, hr1, fun ⟨v, hv, h5⟩ => h3 ⟨v, ⟨hq1.le.trans hv.1, hv.2.trans hr2.le⟩, h5⟩⟩ fun v hv => ?_
      exact h4 v ⟨hq1.le.trans hv.1, hv.2.trans hr2.le⟩
  rw [e]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => N11_4.measurableSet_imp _ (MeasurableSet.compl (s := {c : Curve | ∀ v : ℚ, (v : ℝ) ∈ Icc (q : ℝ) r → φ (bp t v) ∈ c.trace}) ?_)
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun v => N11_4.measurableSet_imp _ (mt _)

/-- **Almost every walk is fair.** -/
theorem fair_ae (hk : ordinary k) (hw : w.valid) (K : Lane a s η x t φ V) : ∀ᵐ c ∂(upLaw k t w).map (fun c => c.map φ), Fair x t w φ c := by
  have hφ := K.chart.2
  have hmeas := (N8_1Fin.dbl_of (N7_3Fin.base k hk t w hw)).meas
  have hg := (N7_3.n7_3_strict k t w hk hw).2.2.1
  have ma : AEMeasurable (fun h => (upPass k t w h).arc) ((passWord k t w).field k) := hmeas.fst
  have hup : upLaw k t w = ((passWord k t w).field k).map (fun h => (upPass k t w h).arc) := by
    unfold upLaw directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas]
    rfl
  have half_cpt : IsCompact (closure half) := isClosed_closure.isCompact
  have hsub : ∀ᵐ c ∂upLaw k t w, c.trace ⊆ closure half := by
    rw [hup]
    refine (ae_map_iff ma (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    filter_upwards [hg] with h hh
    exact (N11_4Sdj.side1_of hh.1).walk.sub
  have mm : AEMeasurable (fun c : Curve => c.map φ) (upLaw k t w) := N17_2Chart.aemeasurable_map half_cpt hφ hsub
  rw [hup] at mm ⊢
  rw [AEMeasurable.map_map_of_aemeasurable mm ma]
  have mE : MeasurableSet {c : Curve | c.Simple ∧ c.start = φ (pt 0) ∧ c.finish = φ pole ∧ c.trace ⊆ φ '' closure half ∧ Disjoint c.trace x.openTrace ∧
      ∀ q r : ℝ, 0 < q → q < r → (∀ v ∈ Icc q r, φ (bp t v) ∈ c.trace) → ∃ v ∈ Icc q r, w.val v ≤ 0} := by
    refine N4_5I.measurableSet_simple.inter ((N1_1.measurable_start (measurableSet_singleton _)).inter
      ((N1_1.measurable_finish (measurableSet_singleton _)).inter
      ((N17_2Chart.isClosed_traceIn (half_cpt.image_of_continuousOn hφ).isClosed).measurableSet.inter (MeasurableSet.inter ?_ (meas_bare hφ)))))
    refine (congrArg MeasurableSet (Set.ext fun c => ?_)).mp
      ((measurable_const.prodMk measurable_id : Measurable fun c : Curve => (x, c)) N14_1.measurableSet_disjoint_openTrace)
    exact disjoint_comm
  have key : ∀ᵐ c ∂((passWord k t w).field k).map ((fun c : Curve => c.map φ) ∘ fun h => (upPass k t w h).arc), c ∈ {c : Curve | c.Simple ∧ c.start = φ (pt 0) ∧ c.finish = φ pole ∧
      c.trace ⊆ φ '' closure half ∧ Disjoint c.trace x.openTrace ∧
      ∀ q r : ℝ, 0 < q → q < r → (∀ v ∈ Icc q r, φ (bp t v) ∈ c.trace) → ∃ v ∈ Icc q r, w.val v ≤ 0} := by
    refine (ae_map_iff (mm.comp_aemeasurable ma) mE).2 ?_
    filter_upwards [hg] with h hh
    have g : (upPass k t w h).good := hh.1
    have S := N11_4Sdj.side1_of g
    obtain ⟨m1, m2, m3, -⟩ := N7_4.map_ends_and_openTrace half_cpt S.walk.sub hφ K.inj S.simple
    have tr : ((upPass k t w h).arc.map φ).trace = φ '' (upPass k t w h).arc.trace := N19_2.trace_map_eq S.walk.sub hφ
    refine ⟨m1, m2.trans (congrArg φ S.walk.start), m3.trans (congrArg φ S.fin), ?_, ?_, fun q r hq hr hm => ?_⟩
    · show ((upPass k t w h).arc.map φ).trace ⊆ _
      rw [tr]; exact image_mono S.walk.sub
    · show Disjoint ((upPass k t w h).arc.map φ).trace _
      rw [tr, ← K.bank_mid]
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨p', ⟨v, hv, rfl⟩, e⟩
      have h1 : realPt v = p := K.inj (realPt_mem _) (S.walk.sub hp) e
      exact disjoint_left.1 S.walk.off hp ⟨v, hv, h1⟩
    · refine N11_4Sdj.up_wall g hq hr fun v hv => ?_
      have h1 : φ (bp t v) ∈ ((upPass k t w h).arc.map φ).trace := hm v hv
      rw [tr] at h1
      obtain ⟨p, hp, e⟩ := h1
      have h2 : p = bp t v := K.inj (S.walk.sub hp) (realPt_mem _) e
      show bp t v ∈ _
      rw [← h2]; exact hp
  filter_upwards [key] with c hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  exact ⟨h1, h2, h3, h4.trans (image_subset_iff.2 (maps K)), h4, h5, h6⟩

end

/-! ### Near a boxed end -/

/-- **Near a boxed end the flank lies on the wall, and the wall of the pass is positive.** -/
theorem bank_box (hp : Φ.p.valid) {e : End} (hd : Φ.p.clearEnds (Φ.h e - 40 * Φ.L)) (hx : Middle x) (hy : Before Φ y) (B : BedOf Φ x y w φ) (hb : Boxed Φ.i e Φ.u) {r : ℝ}
    (hr : 0 < r) (hn : φ (bp (sd Φ) r) ∈ e.near (Φ.h e - 40 * Φ.L)) : φ (bp (sd Φ) r) ∈ Rim Φ.s ∧ 0 < w.val r := by
  cases hi : Φ.i
  · obtain ⟨a, v, Be, rfl, rfl⟩ := B.down hi
    have es : sd Φ = Φ.s.opp := by unfold sd; rw [hi]; rfl
    have h' : e.wallValue (Φ.p.wall Φ.s) < 0 := by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact hb
    rw [es] at hn ⊢
    refine N11_4Sgs.near_down hp hd hx h' Be ?_ hr hn
    have := ((hy hi).2.2.1 e h'.le).1
    rwa [N11_4Rdn.trace_outward] at this
  · obtain ⟨rfl, rfl⟩ := B.up hi
    have es : sd Φ = Φ.s := by unfold sd; rw [hi]; rfl
    have h' : 0 < e.wallValue (Φ.p.wall Φ.s) := by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact hb
    rw [es] at hn ⊢
    exact ⟨N11_4Sgs.disk_rim hx hr.le, N11_4Sgs.near_up hp hd hx h' hr hn⟩

/-- The points of a fair walk on the real axis are on the flank. -/
theorem fair_rim (K : Lane a s η x t φ V) (F : Fair x t w φ c) {z : ℝ} (hz : realPt z ∈ c.trace) : realPt z ∈ φ '' Rim t := by
  obtain ⟨q, hq, e⟩ := F.im hz
  refine ⟨q, ?_, e⟩
  rcases N11_1FinSta.closed_cases hq with h | h | ⟨v, h⟩
  · have h1 : φ q ∈ V := K.chart.1.2.2.1.mapsTo h
    exact absurd (e ▸ K.sub h1) (realPt_not_half z)
  · exact Or.inr (Or.inl h)
  · rw [h]
    refine N9_3Fin.rim_real (not_lt.1 fun h5 => disjoint_left.1 F.off hz ?_)
    rw [← e, h, ← K.bank_mid]
    exact mem_image_of_mem φ (N7_3Fin.mem_opp.2 h5)

/-- **A fair walk contains no interval of the wall near a boxed end.** -/
theorem fair_thin (hp : Φ.p.valid) {e : End} (hd : Φ.p.clearEnds (Φ.h e - 40 * Φ.L)) (hx : Middle x) (hy : Before Φ y) (B : BedOf Φ x y w φ) (hb : Boxed Φ.i e Φ.u)
    (F : Fair x (sd Φ) w φ c) : ThinAt e (Φ.h e - 40 * Φ.L) c := by
  have K := lane hy hx B
  by_contra hn
  unfold ThinAt at hn
  push Not at hn
  obtain ⟨p, q, hpq, h1, h2⟩ := hn
  -- an interval without the point 0
  obtain ⟨p', q', hpq', hs, h0⟩ : ∃ p' q', p' < q' ∧ Icc p' q' ⊆ Icc p q ∧ (0 : ℝ) ∉ Icc p' q' := by
    rcases le_or_gt q 0 with h | h
    · exact ⟨p, (p + q) / 2, by linarith, Icc_subset_Icc le_rfl (by linarith), fun h' => by linarith [h'.2]⟩
    · exact ⟨max p (q / 2), q, max_lt hpq (by linarith), Icc_subset_Icc (le_max_left _ _) le_rfl, fun h' => by linarith [h'.1, le_max_right p (q / 2)]⟩
  have er : ∀ z : ℝ, bp .right z = realPt z := fun z => by simp [bp, Side.sign]
  have hc : N9_3Fin.Cht φ := by
    rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
    · obtain ⟨-, rfl⟩ := B.up hi
      obtain ⟨T, hT, -⟩ := N10_7Fin.exists_disk hx Φ.s
      exact hT.cht
    · obtain ⟨a, v, Be, -, rfl⟩ := B.down hi
      obtain ⟨T, hT, -⟩ := N10_7Fin.exists_disk hx Φ.s
      have hS := (N7_3Fin.side1_incident ⟨Be.chord.1, Be.chord.2.2, Be.off⟩ Be.simple Be.chord.2.1).2
      exact hT.cht.comp (hS.emb.cht.comp N9_3Fin.cht_exchange)
  obtain ⟨a, b, ha, hab, h3⟩ := N11_4Sdj.pull hc (s := .right) (s' := sd Φ) hpq' (fun z hz => by rw [er]; exact fair_rim K F (h2 z (hs hz)))
    (fun z hz he => by
      rw [er, K.goal] at he
      cases h : Φ.a
      · rw [h] at he; exact OnePoint.coe_ne_infty _ he.symm
      · rw [h, show End.top.turn pole = pt 0 from N6_3.exchange_pole, ← realPt_zero] at he
        exact h0 ((realPt_inj he) ▸ hz))
  have h4 : ∀ v ∈ Icc a b, φ (bp (sd Φ) v) ∈ e.near (Φ.h e - 40 * Φ.L) ∧ φ (bp (sd Φ) v) ∈ c.trace := fun v hv => by
    obtain ⟨z, hz, e'⟩ := h3 v hv
    rw [e', er]
    exact ⟨h1 (mem_image_of_mem _ (hs hz)), h2 z (hs hz)⟩
  obtain ⟨v, hv, h5⟩ := F.bare ((a + b) / 2) b (by linarith) (by linarith) fun v hv => (h4 v ⟨by linarith [hv.1], hv.2⟩).2
  have hv0 : 0 < v := by linarith [hv.1]
  have h6 := (bank_box hp hd hx hy B hb hv0 (h4 v ⟨by linarith [hv.1], hv.2⟩).1).2
  linarith

end IGBlueprint.Lib.N11_4Shm

end
