import IGBlueprint.Lib.N25_6SurvivorPath
import IGBlueprint.Lib.N30_1PastRadial

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec2.Assembly (dyad)

/-- The countable tip version agrees with the actual generated tip
when read solely from the retained past. -/
theorem tipM_past_eq {r : Radial} (hv : r.valid) (hl : r.life=⊤)
    (hc : Continuous r.W) {u t : ℝ≥0} (hut : u≤t) :
    N20_1T.tipM u (r.past t).1=r.tip u := by
  have hW : EqOn (r.past t).1 r.W (Icc 0 u) := by
    intro s hs
    change r.W (min t s)=r.W s
    rw [min_eq_right (hs.2.trans hut)]
  have hgen := hv.2 u (by simp [hl])
  have hgen' := (N30_1PastRadial.diskGenerated_congr_past hW).2 hgen
  show N20_1T.tipM u (fun s=>r.W (min t s))=r.tip u
  have hc' : Continuous fun s=>r.W (min t s) := hc.comp (continuous_const.min continuous_id)
  exact (N20_1T.tipM_eq hc' hgen').trans (N30_1PastRadial.radial_congr_past hW).2.2.2

/-- The actual arbitrary opening's first inner-edge hit is a finite
RecordStop under every genuine survivor. This holds in the completed
radial natural filtration, with an explicit dyadic avoidance witness. -/
theorem recordStop_edgeClockM {q b C : ℝ} (hq : 0<q) {o : Opening} {N : Nest} (hu : o.usable N)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C o.a J) :
    RecordStop (J.map Prod.fst) Radial.past (edgeClockM o N) := by
  refine ⟨(measurable_edgeClockM o N).aemeasurable,fun t=>?_⟩
  let B := o.f '' (pt ⁻¹' N.inner.edge.trace)
  let S : Set Radial := {r | ∃ n : ℕ,∀ m k,dyad m k≤t→
    (1:ℝ≥0∞)/(n+1)≤ infEDist (N20_1T.tipM (dyad m k) (r.past t).1) B}
  have hS : MeasurableSet[observed fun r : Radial=>r.past t] S := by
    have hp : Measurable[observed fun r : Radial=>r.past t] (fun r : Radial=>(r.past t).1) :=
      measurable_fst.comp (comap_measurable _)
    simp only [S,setOf_exists,setOf_forall]
    refine MeasurableSet.iUnion fun n=>MeasurableSet.iInter fun m=>MeasurableSet.iInter fun k=>
      MeasurableSet.iInter fun _=>?_
    exact measurableSet_le measurable_const (continuous_infEDist.measurable.comp
      ((N20_1T.measurable_tipM _).comp hp))
  refine ⟨Sᶜ,hS.compl,?_⟩
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  obtain ⟨hB,hread⟩ := opening_edge_image o N hu.2.1 hz
  filter_upwards [survivor_path_data hq hu.1 hJ,survivor_tube_paths hq hu hJ] with r hv hp
  obtain ⟨hLife,hVal,hWc,-,-⟩ := hv
  obtain ⟨hc,hr,hD,h0,hEsc⟩ := hp
  have hS_eq : r∈S ↔ avoidsCert B t r := by
    change (∃ n : ℕ,∀ m k,dyad m k≤t→
      (1:ℝ≥0∞)/(n+1)≤ infEDist (N20_1T.tipM (dyad m k) (r.past t).1) B) ↔ _
    unfold avoidsCert
    exact exists_congr fun n=>forall_congr' fun m=>forall_congr' fun k=>imp_congr_right fun ht=>by
      rw [tipM_past_eq hVal hLife hWc ht,hr]
  obtain ⟨_,hHit,hPrev,-⟩ := opening_first_hit_of_escape o N hu.2.1 hz hu.2.2 r hc hD h0 hEsc
  have hTime := edgeClockM_eq_of_escape o N hu hc hr hD h0 hEsc
  have hAvoid : avoidsCert B t r ↔ t<o.exitClock N r := by
    rw [avoidsCert_iff hB.isClosed t hc hr]
    constructor
    · intro h
      by_contra! hle
      exact h _ hle ((hread _ (hD _)).2 hHit)
    · intro ht u hu'
      exact fun he=>hPrev u (hu'.trans_lt ht) ((hread _ (hD _)).1 he)
  change edgeClockM o N r≤t ↔ r∉S
  rw [hTime,hS_eq,hAvoid,not_lt]

end IGBlueprint.Lib.N25_6
