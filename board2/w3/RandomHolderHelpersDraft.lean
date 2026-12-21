import IGBlueprint.Lib.N5_3RandomPocketGraph
import IGBlueprint.Lib.N5_3FixedHolderGraph
import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N14_1RecordRead

set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib N3_2 N6_6Region
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local notation "I" => unitInterval
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

private def rats : ℕ → ℚ := (exists_surjective_nat ℚ).choose
private theorem rats_surj : Function.Surjective rats := (exists_surjective_nat ℚ).choose_spec

private def clockAt (side : Side) (x : ℝ) (c : Curve) : ℝ × ℝ :=
  (c.firstTime {wallChartAt side x c (wallPt 0)},
    c.firstTime {wallChartAt side x c ⟨pole,N17_2Chart.pole_mem⟩})

private theorem measurable_clockAt (side : Side) (x : ℝ) : Measurable (clockAt side x) := by
  unfold clockAt
  have h0 : Measurable (fun c : Curve => wallChartAt side x c (wallPt 0)) :=
    (ContinuousMap.measurable_eval (wallPt 0)).comp (measurable_wallChartAt side x)
  have h1 : Measurable (fun c : Curve => wallChartAt side x c ⟨pole,N17_2Chart.pole_mem⟩) :=
    (ContinuousMap.measurable_eval (⟨pole,N17_2Chart.pole_mem⟩ : BankDomain)).comp (measurable_wallChartAt side x)
  exact (N14_1.measurable_firstTime_point.comp (measurable_id.prodMk h0)).prodMk
    (N14_1.measurable_firstTime_point.comp (measurable_id.prodMk h1))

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

end IGBlueprint.Lib.N5_3
