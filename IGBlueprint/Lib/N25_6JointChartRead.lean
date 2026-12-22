import IGBlueprint.Lib.N25_6CompactReader
import IGBlueprint.Lib.N25_5BankChartInverse
import IGBlueprint.Lib.N29_2ExteriorCorrection
import IGBlueprint.Lib.N25_6AbsoluteChartLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_3 N29_2 N25_5BankChartInverse

/-- Joint evaluation of a pointwise Borel family, on a fixed open
domain where the family is continuous almost surely. Approximate the
argument by a deterministic countable dense sample. -/
theorem exists_joint_continuous_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Window} (hV : (points V).Nonempty) {f : Ω→ℂ→ℝ}
    (hf : ∀ w,Measurable (fun ω=>f ω w))
    (hc : ∀ᵐ ω∂P,ContinuousOn (f ω) (points V)) :
    ∃ F : Ω × ℂ→ℝ,Measurable F ∧ ∀ᵐ ω∂P,∀ w∈points V,F (ω,w)=f ω w := by
  classical
  letI : Nonempty (points V) := hV.to_subtype
  let q := TopologicalSpace.denseSeq (points V)
  let near (w : ℂ) (n j : ℕ) := dist (q j:ℂ) w < 1/(n+1:ℝ)
  let pick (n : ℕ) (w : ℂ) := Nat.find (show ∃ j,near w n j ∨ ¬∃ i,near w n i from by
    by_cases h : ∃ i,near w n i
    · obtain ⟨i,hi⟩:=h;exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr h⟩)
  have hnear (n j:ℕ) : MeasurableSet {w | near w n j} :=
    measurableSet_lt (measurable_const.dist measurable_id) measurable_const
  have hpick (n:ℕ) : Measurable (pick n) := by
    apply measurable_find
    intro j
    have hs : MeasurableSet {w | ∃ i,near w n i} := by
      simp only [setOf_exists]
      exact MeasurableSet.iUnion (hnear n)
    exact (hnear n j).union hs.compl
  let F (ωw : Ω × ℂ) := limUnder atTop fun n=>f ωw.1 (q (pick n ωw.2))
  have hm (n:ℕ) : Measurable (fun ωw : Ω × ℂ=>f ωw.1 (q (pick n ωw.2))) :=
    (show Measurable (fun p : ℕ × Ω=>f p.2 (q p.1)) from
      measurable_from_prod_countable_right (fun j=>hf (q j))).comp
        (((hpick n).comp measurable_snd).prodMk measurable_fst)
  refine ⟨F,(StronglyMeasurable.limUnder fun n=>(hm n).stronglyMeasurable).measurable,?_⟩
  filter_upwards [hc] with ω hω
  intro w hw
  have hex (n:ℕ) : ∃ j,near w n j := by
    have h := TopologicalSpace.denseRange_denseSeq (points V) ⟨w,hw⟩
    obtain ⟨a,⟨j,rfl⟩,ha⟩ := Metric.mem_closure_iff.1 h _ (by positivity : 0<1/(n+1:ℝ))
    exact ⟨j,by simpa [near,dist_comm,Subtype.dist_eq] using ha⟩
  have hspec (n:ℕ) : near w n (pick n w) := by
    rcases Nat.find_spec (show ∃ j,near w n j ∨ ¬∃ i,near w n i from ⟨(hex n).choose,Or.inl (hex n).choose_spec⟩) with h|h
    · exact h
    · exact (h (hex n)).elim
  have hlim : Tendsto (fun n=> (q (pick n w):ℂ)) atTop (𝓝[points V] w) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,Eventually.of_forall fun _=>(q _).2⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually_lt_const hε] with n hn
    exact (hspec n).trans hn
  exact ((hω w hw).tendsto.comp hlim).limUnder_eq

/-- The exterior reciprocal coordinate and its absolute phase have
joint Borel versions, for arbitrary continuous compact records whose
fixed old cut has the genuine exterior disk. -/
theorem exists_compact_terminal_chart_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {e : Ω→PlaneRay} (he : Measurable e) (s : ℝ) {k : ℝ} (hk : 0<k)
    (hχ : chi k≠0)
    (hgeo : ∀ᵐ ω∂P,GoodRay (e ω) ∧ reciprocalDisk ((e ω).trace s) s ((e ω).inv s)) :
    ∃ J : Ω × ℂ→ℂ,∃ C : Ω × ℂ→ℝ,Measurable J∧Measurable C∧
      ∀ᵐ ω∂P,∀ z∈(e ω).exterior s,
        J (ω,z)=(e ω).jCoord s z ∧ C (ω,z)=exteriorPhase (e ω) s z := by
  obtain ⟨F,G,hF,hG,_,hFG⟩:=exists_measurable_exteriorCorrection_from_compact_trace (Seed.flow k 0 0) s
  let f (ω:Ω):=F (e ω).η
  let g (ω:Ω):=G (e ω).η
  have hfm : Measurable f := hF.comp (N20_0.measurable_planeη.comp he)
  have hgm : Measurable g := hG.comp (N20_0.measurable_planeη.comp he)
  have hrec : Recorded P (inferInstance : MeasurableSpace Ω) f :=
    ⟨hfm.aemeasurable,fun B hB=>⟨_,hfm hB,ae_of_all _ fun _=>Iff.rfl⟩⟩
  have hc : ∀ᵐ ω∂P,ContinuousOn (f ω) (points punctured) ∧ InjOn (f ω) (points punctured) := by
    filter_upwards [hgeo] with ω hω
    have h := isConformalBijection_chart hω.2
    have hEq := (hFG (e ω) hω.1 hω.2).1
    rw [PlaneTurn.points_punctured] at hEq ⊢
    have hEq' : EqOn (f ω) (chart ((e ω).inv s)) N21_3.puncDisc := hEq
    exact ⟨h.1.continuousOn.congr hEq',h.2.injOn.congr hEq'.symm⟩
  obtain ⟨S,hS,J,hJ,hJe⟩:=exists_recorded_chart_inverse (V:=punctured) hrec hc
  have hgc : ∀ᵐ ω∂P,ContinuousOn (g ω) (points punctured) := by
    filter_upwards [hgeo] with ω hω
    have hEq := (hFG (e ω) hω.1 hω.2).2
    have hphase := continuousOn_exteriorPhase hω.2
    have hchart := isConformalBijection_chart hω.2
    rw [PlaneTurn.points_punctured] at hEq ⊢
    apply ((hphase.comp hchart.1.continuousOn hchart.2.mapsTo).const_mul (-chi k)).congr
    intro w hw
    show G (e ω).η w= -chi k*exteriorPhase (e ω) s (chart ((e ω).inv s) w)
    rw [hEq hw]
    dsimp only
    rw [flow_chartTerm_eq k hk]
    simp only [neg_mul]
    rfl
  obtain ⟨B,hB,hBe⟩:=exists_joint_continuous_read (V:=punctured)
    (by exact ⟨(1/2:ℂ),by rw [PlaneTurn.points_punctured];norm_num [N21_3.puncDisc,D]⟩)
    (fun w=>(measurable_pi_apply w).comp hgm) hgc
  refine ⟨J,fun p=> -(B (p.1,J p))/chi k,hJ,
    ((hB.comp (measurable_fst.prodMk hJ)).neg.div_const _),?_⟩
  filter_upwards [hgeo,hJe,hBe] with ω hω hj hb
  intro z hz
  have hchart := isConformalBijection_chart hω.2
  obtain ⟨w,hw,heq⟩:=hchart.2.surjOn hz
  have hwp : w∈points punctured:=by rw [PlaneTurn.points_punctured];exact hw
  have hEq := hFG (e ω) hω.1 hω.2
  have hfz : f ω w=z := (hEq.1 hwp).trans heq
  have hJz : J (ω,z)=w := hfz ▸ hj.2 w hwp
  have hjc : (e ω).jCoord s z=w := by rw [←heq,jCoord_chart hω.2 hw]
  refine ⟨hJz.trans hjc.symm,?_⟩
  rw [hJz,hb w hwp]
  show -(G (e ω).η w)/chi k=_
  rw [hEq.2 hwp]
  dsimp only
  rw [neg_neg,flow_chartTerm_eq k hk,show localCoord ((e ω).inv s) w=z from heq]
  field_simp [hχ]

end IGBlueprint.Lib.N25_6
