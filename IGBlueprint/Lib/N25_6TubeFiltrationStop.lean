import IGBlueprint.Lib.N25_6TubeClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec2.Assembly (dyad)

/-- The actual terminal chordal capacity is a stopping time for the
marked chordal-time filtration. The first edge hit is visible from
every retained stopped history, with an explicit dyadic certificate. -/
theorem tube_capacity_isStoppingTime {q b C : ℝ} (hq : 0<q) {o : Opening} {N : Nest} (hu : o.usable N)
    {J Q : Measure DiskPair} (hJ : DiskSurvival q b C o.a J) (hEquiv : Equivalent Q J) (Bnd : ℝ) :
    let cfg : TubeClockConfig o := ⟨Bnd,edgeClockM o N,measurable_edgeClockM o N⟩
    IsStoppingTime (tubeFiltration cfg hq hu.1 hJ hEquiv) (fun x : DiskPair=>(tubeStopCap cfg x.1:WithTop ℝ≥0)) := by
  intro cfg s
  let H := fun x : DiskPair=>x.1.record o.a (tubeTauCh cfg s x.1)
  let B := o.f '' (pt ⁻¹' N.inner.edge.trace)
  let A : Set DiskPair := {x | ∃ n : ℕ,∀ m k,dyad m k≤(H x).1→
    (1:ℝ≥0∞)/(n+1)≤ infEDist (N20_1T.tipM (dyad m k) (H x).2.1.1) B}
  have hA : MeasurableSet[observed H] A := by
    have hT : Measurable[observed H] (fun x : DiskPair=>(H x).1) := measurable_fst.comp (comap_measurable _)
    have hW : Measurable[observed H] (fun x : DiskPair=>(H x).2.1.1) :=
      (measurable_fst.comp (measurable_fst.comp measurable_snd)).comp (comap_measurable _)
    have e : A = ⋃ n : ℕ,⋂ m,⋂ k,{x : DiskPair | dyad m k≤(H x).1}ᶜ ∪
        {x : DiskPair | (1:ℝ≥0∞)/(n+1)≤ infEDist (N20_1T.tipM (dyad m k) (H x).2.1.1) B} := by
      ext x; simp only [A,mem_setOf_eq,mem_iUnion,mem_iInter,mem_union,mem_compl_iff,imp_iff_not_or]
    rw [e]
    refine MeasurableSet.iUnion fun n=>MeasurableSet.iInter fun m=>MeasurableSet.iInter fun k=>?_
    exact (measurableSet_le measurable_const hT).compl.union (measurableSet_le measurable_const
      (continuous_infEDist.measurable.comp ((N20_1T.measurable_tipM _).comp hW)))
  have hmCap : MeasurableSet {x : DiskPair | (tubeStopCap cfg x.1:WithTop ℝ≥0)≤ s} :=
    measurableSet_le (WithTop.measurable_coe.comp ((measurable_tubeStopCap cfg (by linarith [hu.1.2.1,hu.1.2.2.1])).comp measurable_fst)) measurable_const
  refine MeasurableSpace.measurableSet_generateFrom ⟨hmCap,Aᶜ,hA.compl,?_⟩
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  obtain ⟨hB,hread⟩ := opening_edge_image o N hu.2.1 hz
  have hPaths := ae_of_ae_map measurable_fst.aemeasurable
    ((survivor_path_data hq hu.1 hJ).and (survivor_tube_paths hq hu hJ))
  filter_upwards [hEquiv.1.ae_le hPaths] with x hx
  obtain ⟨⟨hLife,hVal,hWc,-,-⟩,hc,hr,hD,h0,hEsc⟩ := hx
  let t := tubeTauCh cfg s x.1
  have hAeq : x∈A↔avoidsCert B t x.1 := by
    change (∃ n : ℕ,∀ m k,dyad m k≤t→(1:ℝ≥0∞)/(n+1)≤ infEDist
      (N20_1T.tipM (dyad m k) (x.1.past t).1) B)↔_
    unfold avoidsCert
    exact exists_congr fun n=>forall_congr' fun m=>forall_congr' fun k=>imp_congr_right fun ht=>by
      rw [tipM_past_eq hVal hLife hWc ht,hr]
  obtain ⟨_,hHit,hPrev,-⟩ := opening_first_hit_of_escape o N hu.2.1 hz hu.2.2 x.1 hc hD h0 hEsc
  have hTime : cfg.time x.1=o.exitClock N x.1 := edgeClockM_eq_of_escape o N hu hc hr hD h0 hEsc
  have hAvoid : avoidsCert B t x.1↔t<cfg.time x.1 := by
    rw [hTime,avoidsCert_iff hB.isClosed t hc hr]
    constructor
    · intro hh
      by_contra! hle
      exact hh _ hle ((hread _ (hD _)).2 hHit)
    · intro ht u hu'
      exact fun he=>hPrev u (hu'.trans_lt ht) ((hread _ (hD _)).1 he)
  change (tubeStopCap cfg x.1:WithTop ℝ≥0)≤ s↔x∉A
  rw [WithTop.coe_le_coe,hAeq,hAvoid,not_lt,←tubeTauCh_eq_time_iff cfg hz]
  exact ⟨fun he=>he.ge,fun he=>le_antisymm (tubeTauCh_le_time cfg s x.1) he⟩

end IGBlueprint.Lib.N25_6
