import IGBlueprint.Lib.N5_3RandomPocketGraph
import IGBlueprint.Lib.N5_3FixedHolderGraph
import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N14_1RecordRead

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib N3_2 N6_6Region
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
local notation "I" => unitInterval
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

private def rats : ℕ → ℚ := (exists_surjective_nat ℚ).choose
private theorem rats_surj : Function.Surjective rats := (exists_surjective_nat ℚ).choose_spec

private def clockAt (side : Side) (x : ℝ) (c : Curve) : ℝ × ℝ :=
  (c.firstTime {wallChartAt side x c (wallPt 0)},
    c.firstTime {wallChartAt side x c ⟨pole,N17_2Chart.pole_mem⟩})

private theorem measurable_chart_clock (side : Side) (x : ℝ) (y : BankDomain) :
    Measurable (fun c : Curve => c.firstTime {wallChartAt side x c y}) := by
  let R : Curve × Sph → ℝ := fun z => z.1.firstTime {z.2}
  let G : Curve → Curve × Sph := fun c => (c,wallChartAt side x c y)
  have hR : Measurable R := N14_1.measurable_firstTime_point
  have he : Measurable (fun f : BankMap => f y) := ContinuousMap.measurable_eval y
  have hG : Measurable G := measurable_id.prodMk (he.comp (measurable_wallChartAt side x))
  change Measurable (R ∘ G)
  exact hR.comp hG

private theorem measurable_clockAt (side : Side) (x : ℝ) : Measurable (clockAt side x) :=
  (measurable_chart_clock side x (wallPt 0)).prodMk
    (measurable_chart_clock side x ⟨pole,N17_2Chart.pole_mem⟩)

private theorem clockAt_eq {c : Curve} (hc : c.Simple) {side : Side} {x : ℝ} (hx : x ∈ side.ray)
    {p : Pocket} (hp : N9_8.ispec c x p) :
    clockAt side x c = (p.first,p.last) := by
  have hchart := wallChartAt_spec hx hp
  have h0 : wallChartAt side x c (wallPt 0) = c.run p.first := by
    rw [←fill_at _ (wallPt 0).2,hchart (wallPt 0).2]
    exact hp.1.2.2.2.2.1.1.2.1
  have h1 : wallChartAt side x c ⟨pole,N17_2Chart.pole_mem⟩ = c.run p.last := by
    rw [←fill_at _ N17_2Chart.pole_mem,hchart N17_2Chart.pole_mem]
    exact hp.1.2.2.2.2.1.1.2.2
  unfold clockAt
  rw [h0,h1]
  have hi {t : ℝ} (ht : t ∈ unitInterval) : c.firstTime {c.run t} = t := by
    obtain ⟨hu,he⟩ := N17_2Step.firstTime_spec (N9_8.run_mem_trace c t)
    exact hc hu ht he
  rw [hi ⟨hp.1.1,hp.1.2.1.le.trans hp.1.2.2.1⟩,hi ⟨hp.1.1.trans hp.1.2.1.le,hp.1.2.2.1⟩]

private theorem measurable_run_joint : Measurable (fun p : Curve × ℝ => p.1.run p.2) := by
  let t (r : ℝ) : I := if hr : r ∈ I then ⟨r,hr⟩ else if r < 0 then 0 else 1
  have ht : Measurable t := by
    have he : (fun r => (t r : ℝ)) = fun r => if r ∈ I then r else if r < 0 then 0 else 1 := by
      funext r
      by_cases hr : r ∈ I
      · unfold t
        rw [dif_pos hr,if_pos hr]
      · unfold t
        rw [dif_neg hr,if_neg hr]
        by_cases hn : r < 0 <;> simp [hn]
    have h : Measurable (fun r => (t r : ℝ)) := by
      rw [he]
      exact Measurable.ite measurableSet_Icc measurable_id (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    exact h.subtype_mk
  have he : (fun p : Curve × ℝ => p.1.run p.2) = fun p => p.1.rep (t p.2) := by
    funext p
    unfold Curve.run t
    by_cases h : p.2 ∈ I
    · rw [dif_pos h,dif_pos h]
    · rw [dif_neg h,dif_neg h]
      split_ifs <;> rfl
  rw [he]
  exact continuous_eval.measurable.comp ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk (ht.comp measurable_snd))

private theorem same_dom_of_base {c : Curve} {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c)
    {x : ℝ} (hxp : realPt x ∈ p.base) (hxq : realPt x ∈ q.base) : p.dom = q.dom := by
  have hmiss : realPt x ∉ c.trace := disjoint_left.1 hp.2.2.2.2.2.2.1 hxp
  have he := region_at (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq)
    (dom_closed hp) (dom_closed hq) hmiss (base_closure hp hxp) (base_closure hq hxq)
  exact SetLike.coe_injective (Set.image_injective.mpr OnePoint.coe_injective he)

/-- Each physical pocket base contains an interior rational mark. -/
private theorem rational_in_base {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    ∃ x : ℚ, realPt x ∈ p.base := by
  have hs : p.side.sign ∈ p.side.ray := by
    change 0 < p.side.sign*p.side.sign
    rw [N6_6.sign_mul_self]; norm_num
  have h : p.chart (realPt p.side.sign) ∈ p.base := ⟨_,⟨_,hs,rfl⟩,rfl⟩
  obtain ⟨x,hx,he⟩ := hp.2.2.2.2.2.1 h
  have hb : realPt x ∈ p.base := he.symm ▸ h
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.1 (N6_6.base_nhds hp hb)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x-δ < x+δ by linarith)
  refine ⟨q,hd ?_⟩
  rw [mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

private theorem first_gap_exists {c : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    {t : ℝ} (ht : t ∈ I) (hn : t ∉ sideContacts side c) :
    ∃ n : ℕ, ((rats n : ℚ) : ℝ) ∈ side.ray ∧
      t ∈ Ioo (clockAt side (rats n) c).1 (clockAt side (rats n) c).2 := by
  obtain ⟨p,hp,hs,hgap⟩ := interval_exists hc ht hn
  obtain ⟨x,hx⟩ := rational_in_base hp
  obtain ⟨n,rfl⟩ := rats_surj x
  have hside : ((rats n : ℚ) : ℝ) ∈ side.ray := by
    rw [←hs]
    exact N9_8.mem_physicalRay.mp (hp.2.2.2.2.2.1 hx)
  have hmiss : realPt (rats n) ∉ c.trace := disjoint_left.1 hp.2.2.2.2.2.2.1 hx
  let q := incident c (rats n)
  have hq := N9_8.incident_spec (N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hmiss)
  have hd := same_dom_of_base hp hq.1 hx hq.2.1
  obtain ⟨hf,hl⟩ := times_of_dom hc hp hq.1 hd
  refine ⟨n,hside,?_⟩
  rw [clockAt_eq hc.1 hside hq,←hf,←hl]
  exact hgap

/-- A jointly Borel sampler of the actual second path, valid in every
fixed simple holder conditional field law. -/
theorem exists_random_holder_graph_explicit (k d b : ℝ) (w : Word) (side : Side) :
    ∃ F : Curve × HField → Curve, Measurable F ∧
      ∀ {v : Word} {c : Curve} {P : Measure HField} [IsProbabilityMeasure P],
        ordinary k → w.legal → v.legal → DiffBy k d w v →
        (c.Simple ∧ halfChord c) → SideThin side c → -2 < b →
        side.sign*lam k-d = -side.sign*lam k*(1+b) → PocketFields k w c P →
        ReadsSecond k side v b c (P.map fun H => (F (c,H),shift H (-d))) ∧
        (∀ p : Pocket, p.ofChord c → p.side = side →
          secondPocketPath k d b w p =ᵐ[P] fun H => p.branch (F (c,H))) := by
  obtain ⟨A,hAm,hAe⟩ := exists_random_pocket_graph k d b w side
  let gap (t : I) (n : ℕ) (c : Curve) :=
    ((rats n : ℚ) : ℝ) ∈ side.ray ∧ (t : ℝ) ∈ Ioo (clockAt side (rats n) c).1 (clockAt side (rats n) c).2
  have hgap (t : I) (n : ℕ) : MeasurableSet {c | gap t n c} := by
    exact (MeasurableSet.const _).inter
      ((measurableSet_lt ((measurable_clockAt side (rats n)).fst) measurable_const).inter
        (measurableSet_lt measurable_const ((measurable_clockAt side (rats n)).snd)))
  have ex (t : I) (c : Curve) : ∃ n, gap t n c ∨ ¬ ∃ j, gap t j c := by
    by_cases h : ∃ n, gap t n c
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr h⟩
  let J (t : I) (c : Curve) := Nat.find (ex t c)
  let R₀ (t : I) (p : Curve × HField) :=
    if (p.1.run t) ∈ sideShore side then p.1.run t
    else if gap t (J t p.1) p.1 then
      (A (rats (J t p.1)) p).run (((t : ℝ)-(clockAt side (rats (J t p.1)) p.1).1)/
        ((clockAt side (rats (J t p.1)) p.1).2-(clockAt side (rats (J t p.1)) p.1).1))
    else p.1.run t
  have hR (t : I) : Measurable (R₀ t) := by
    let f (n : ℕ) (p : Curve × HField) := if gap t n p.1 then
      (A (rats n) p).run (((t : ℝ)-(clockAt side (rats n) p.1).1)/
        ((clockAt side (rats n) p.1).2-(clockAt side (rats n) p.1).1)) else p.1.run t
    have hf (n : ℕ) : Measurable (f n) := by
      have hT := (measurable_clockAt side (rats n)).comp (measurable_fst : Measurable fun p : Curve × HField => p.1)
      exact Measurable.ite (measurable_fst (hgap t n))
        (measurable_run_joint.comp ((hAm _).prodMk ((measurable_const.sub hT.fst).div (hT.snd.sub hT.fst))))
        ((N1_1.measurable_run t).comp measurable_fst)
    have hE : MeasurableSet {c | ∃ n, gap t n c} := by rw [setOf_exists]; exact MeasurableSet.iUnion (hgap t)
    have hfind : Measurable (fun p : Curve × HField => f (J t p.1) p) :=
      Measurable.find hf (fun n => measurable_fst ((hgap t n).union hE.compl)) (fun p => ex t p.1)
    exact Measurable.ite (((N1_1.measurable_run t).comp measurable_fst) isClosed_closure.measurableSet)
      ((N1_1.measurable_run t).comp measurable_fst) hfind
  obtain ⟨R,hRm,hRe⟩ := N4_6ChartCode.exists_continuous_code (X := I) (Y := Sph) hR
  let F := fun p : Curve × HField => Curve.ofRaw (R p)
  have hFm := CurveBorel.continuous_ofRaw.measurable.comp hRm
  refine ⟨F,hFm,?_⟩
  intro v c P _ hk hw hv hd hc hm hb hsep hP
  obtain ⟨C,hCm,hC,hCa,hCb⟩ := fixed_holder_graph_explicit_reads hk hw hv hd hc hm hb hsep hP
  let Y := fun H (i : SideDisks side c) =>
    (secondPocketPath k d b w (sideRepresentative i) H).map (sideRepresentative i).chart
  let q (n : ℕ) := incident c (rats n)
  have hq (n : ℕ) (hn : ((rats n : ℚ) : ℝ) ∈ side.ray) : N9_8.ispec c (rats n) (q n) :=
    N9_8.incident_spec (N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 (hm _ hn))
  have hside (n : ℕ) (hn : ((rats n : ℚ) : ℝ) ∈ side.ray) : (q n).side = side :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign (hq n hn)) hn
  have hA (n : ℕ) : ∀ᵐ H ∂P, ∀ hn : ((rats n : ℚ) : ℝ) ∈ side.ray,
      A (rats n) (c,H) = Y H (sideDiskOf (hq n hn).1 (hside n hn)) := by
    by_cases hn : ((rats n : ℚ) : ℝ) ∈ side.ray
    · let i := sideDiskOf (hq n hn).1 (hside n hn)
      obtain ⟨hr,hs,hdom⟩ := side_rep_info i
      have hsep' : (q n).side.sign*lam k-d = -(q n).side.sign*lam k*(1+b) := by rw [hside n hn]; exact hsep
      have he := actual_pocket_graph_chart hk.1 hw hv hd hc (hq n hn).1 hr hdom.symm ((hside n hn).trans hs.symm) hb hsep' hP
      filter_upwards [hAe (v := v) (c := c) (p := q n) (P := P) hk hw hv hd hn (hq n hn) hb hsep hP,he] with H h1 h2 h'
      exact h1.trans h2
    · exact ae_of_all _ fun _ h => (hn h).elim
  have hEq : (fun H => F (c,H)) =ᵐ[P] C := by
    filter_upwards [hCa,ae_all_iff.2 hA] with H hC hA
    obtain ⟨hY,heC⟩ := hC
    let Z := pasteRaw hc hY
    have hr : ∀ t : I, R₀ t (c,H) = Z t := by
      intro t
      change R₀ t (c,H) = pasteRun hc (Y H) t
      by_cases ht : c.run t ∈ sideShore side
      · rw [show R₀ t (c,H) = c.run t by simp [R₀,ht]]
        exact (paste_contact hc ⟨t.2,ht⟩).symm
      · have hnc : (t : ℝ) ∉ sideContacts side c := fun h => ht h.2
        obtain ⟨n,hn⟩ := first_gap_exists hc t.2 hnc
        have hex : ∃ n, gap t n c := ⟨n,hn⟩
        rcases Nat.find_spec (ex t c) with hJ | hbad
        · have hp := hq (J t c) hJ.1
          have hs := hside (J t c) hJ.1
          have htime := clockAt_eq hc.1 hJ.1 hp
          have hgap' := hJ.2
          rw [htime] at hgap'
          have hrun : R₀ t (c,H) = (A (rats (J t c)) (c,H)).run (localTime (q (J t c)) t) := by
            unfold R₀
            rw [if_neg ht,if_pos hJ]
            rw [htime]
            rfl
          rw [hrun,paste_open hc hp.1 hs hgap',hA _ hJ.1]
        · exact (hbad hex).elim
    have hcont : Continuous (fun t => R₀ t (c,H)) := Z.continuous.congr fun t => (hr t).symm
    have hr' := hRe (c,H) hcont
    change Curve.ofRaw (R (c,H)) = C H
    rw [heC]
    exact congrArg Curve.ofRaw (ContinuousMap.ext fun t => (hr' t).trans (hr t))
  have heq : (fun H => (F (c,H),shift H (-d))) =ᵐ[P] (fun H => (C H,shift H (-d))) :=
    hEq.mono fun _ h => Prod.ext h rfl
  refine ⟨by rw [Measure.map_congr heq]; exact hC,?_⟩
  intro p hp hs
  exact (hCb p hp hs).trans (hEq.symm.mono fun H he => congrArg p.branch he)

theorem exists_random_holder_graph (k d b : ℝ) (w : Word) (side : Side) :
    ∃ F : Curve × HField → Curve, Measurable F ∧
      ∀ {v : Word} {c : Curve} {P : Measure HField} [IsProbabilityMeasure P],
        ordinary k → w.legal → v.legal → DiffBy k d w v →
        (c.Simple ∧ halfChord c) → SideThin side c → -2 < b →
        side.sign*lam k-d = -side.sign*lam k*(1+b) → PocketFields k w c P →
        ReadsSecond k side v b c (P.map fun H => (F (c,H),shift H (-d))) := by
  obtain ⟨F,hFm,hF⟩ := exists_random_holder_graph_explicit k d b w side
  exact ⟨F,hFm,fun hk hw hv hd hc hm hb hs hP => (hF hk hw hv hd hc hm hb hs hP).1⟩

end IGBlueprint.Lib.N5_3
