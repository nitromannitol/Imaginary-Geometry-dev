import IGBlueprint.Lib.N23_1ObserverChartBase
import IGBlueprint.Lib.N23_1Postcompose
import IGBlueprint.Lib.N23_1PrefixCharts

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric
  CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Read any compact past from its real-capacity parametrization,
including paths transformed by a fixed Möbius coordinate. -/
def traceHullRead (s : ℝ) (η : ℝ → ℂ) : NonemptyCompacts ℂ :=
  limUnder atTop fun n : ℕ => N21_3.finNC fun i : Fin (n+1) => η (N21_3.tq s i)

theorem measurable_traceHullRead (s : ℝ) : Measurable (traceHullRead s) := by
  have hgrid (n : ℕ) : Measurable fun η : ℝ → ℂ =>
      N21_3.finNC fun i : Fin (n+1) => η (N21_3.tq s i) :=
    (N21_3.continuous_finNC _).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply (N21_3.tq s i))
  exact (StronglyMeasurable.limUnder fun n => (hgrid n).stronglyMeasurable).measurable

theorem traceHullRead_eq {e : PlaneRay} (he : N21_3.GoodRay e) (s : ℝ) :
    (traceHullRead s e.η : Set ℂ) = e.trace s := by
  rw [show traceHullRead s e.η = N21_3.hullNC e s from (N21_3.tendsto_gridNC he s).limUnder_eq,
    N21_3.coe_hullNC he s,(N21_3.isClosed_trace e s he.2 he.1.continuousOn).closure_eq]

def recordTrace (H : CutRecord) (t : ℝ) : ℂ := (H.2.1 t).2.2

theorem measurable_recordTrace : Measurable recordTrace := by
  have hp : Measurable fun H : CutRecord => H.2.1 := measurable_fst.comp measurable_snd
  exact Measurable.of_eval fun t => by
    have he : Measurable fun H : CutRecord => H.2.1 t := (measurable_pi_apply t).comp hp
    exact measurable_snd.comp (measurable_snd.comp he)

theorem traceHullRead_record_eq {e : PlaneRay} (hg : e.generated) (ρ s : ℝ) :
    (traceHullRead s (recordTrace (e.record ρ s)) : Set ℂ) = e.trace s := by
  have hgrid : (fun n : ℕ => N21_3.finNC fun i : Fin (n+1) =>
      recordTrace (e.record ρ s) (N21_3.tq s i)) = N21_3.gridNC e s := by
    funext n
    apply congrArg N21_3.finNC
    funext i
    change e.η (min (N21_3.tq s i) s) = e.η (N21_3.tq s i)
    rw [min_eq_left (N21_3.tq_le s i)]
  have he : traceHullRead s (recordTrace (e.record ρ s)) = traceHullRead s e.η :=
    congrArg (fun g => limUnder atTop g) hgrid
  rw [he,traceHullRead_eq ⟨N24_5.continuous_η_of_generated hg,(hg s).1⟩]

/-- Whether the finite observer is off the past is a Borel test of
the record. -/
def offPast (o : ℂ) (s : ℝ) : Set CutRecord :=
  {H | 0 < infDist o (traceHullRead s (recordTrace H) : Set ℂ)}

theorem measurableSet_offPast (o : ℂ) (s : ℝ) : MeasurableSet (offPast o s) :=
  measurableSet_lt measurable_const ((NonemptyCompacts.lipschitz_infDist_const
    (x := o)).continuous.measurable.comp ((measurable_traceHullRead s).comp measurable_recordTrace))

theorem mem_offPast_iff {e : PlaneRay} (hg : e.generated) (o : ℂ) (ρ s : ℝ) :
    e.record ρ s ∈ offPast o s ↔ o ∉ e.trace s := by
  change 0 < infDist o (traceHullRead s (recordTrace (e.record ρ s)) : Set ℂ) ↔ _
  rw [traceHullRead_record_eq hg ρ s]
  exact ((N21_3.isClosed_trace e s (hg s).1 (hg s).2.2.1).notMem_iff_infDist_pos
    ⟨0,mem_insert _ _⟩).symm

/-- The fixed observer Möbius transform of the stopped past is still
a continuous ray from zero, with the entire transformed spherical
trace finite. -/
theorem observer_goodRay {e : PlaneRay} (hg : e.generated) {o : ℂ} {s : ℝ} (ho : o ∉ e.trace s) :
    let M := observerMob o
    let b : PlaneRay := ⟨fun _ => 0,fun _ => 0,fun t => value (M (pt (e.η (min t s))))⟩
    N21_3.GoodRay b ∧ pt '' b.trace s = M '' (pt '' e.trace s) := by
  let M := observerMob o
  let b : PlaneRay := ⟨fun _ => 0,fun _ => 0,fun t => value (M (pt (e.η (min t s))))⟩
  have ho0 : o ≠ 0 := fun h => ho (h.symm ▸ mem_insert _ _)
  have hMfin (z : ℂ) (hz : z ∈ e.trace s) : M (pt z) ≠ pole := by
    intro h
    have he : pt z = pt o := M.injective (h.trans (observerMob_pole o).symm)
    exact ho ((OnePoint.coe_injective he) ▸ hz)
  have hpt (z : ℂ) (hz : z ∈ e.trace s) : pt (value (M (pt z))) = M (pt z) :=
    SectorSeparation.pt_value_of_ne (hMfin z hz)
  have hc : Continuous fun t : ℝ => M (pt (e.η (min t s))) :=
    M.continuous.comp (OnePoint.continuous_coe.comp ((N24_5.continuous_η_of_generated hg).comp
      (continuous_id.min continuous_const)))
  have hv {z : ℂ} (hz : z ∈ e.trace s) : ContinuousAt value (M (pt z)) := by
    rw [← hpt z hz]
    exact continuousAt_value _
  have hη : Continuous b.η := by
    rw [continuous_iff_continuousAt]
    intro t
    have ht : e.η (min t s) ∈ e.trace s := mem_insert_of_mem _ ⟨_,mem_Iic.2 (min_le_right _ _),rfl⟩
    change ContinuousAt (value ∘ (fun t : ℝ => M (pt (e.η (min t s))))) t
    exact ContinuousAt.comp (g := value) (f := fun t : ℝ => M (pt (e.η (min t s)))) (hv ht) hc.continuousAt
  have hlim : Tendsto b.η atBot (𝓝 0) := by
    have hmin : Tendsto (fun t : ℝ => e.η (min t s)) atBot (𝓝 0) :=
      ((hg s).1).congr' (eventually_le_atBot s |>.mono fun t ht => by change e.η t = e.η (min t s); rw [min_eq_left ht])
    have hT := (M.continuous.tendsto (pt 0)).comp ((OnePoint.continuous_coe.tendsto 0).comp hmin)
    have hT' := (hv (mem_insert _ _ : (0 : ℂ) ∈ e.trace s)).tendsto.comp hT
    rw [show M (pt 0) = pt 0 from observerMob_zero ho0] at hT'
    exact hT'
  refine ⟨⟨hη,hlim⟩,?_⟩
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases hz with rfl | ⟨t,ht,rfl⟩
    · exact ⟨pt 0,mem_image_of_mem pt (mem_insert _ _),(observerMob_zero ho0)⟩
    · have htm : min t s = t := min_eq_left ht
      have het : e.η t ∈ e.trace s := mem_insert_of_mem _ ⟨t,ht,rfl⟩
      refine ⟨pt (e.η t),mem_image_of_mem pt het,?_⟩
      change M (pt (e.η t)) = pt (value (M (pt (e.η (min t s)))))
      rw [htm,hpt _ het]
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rcases hz with rfl | ⟨t,ht,rfl⟩
    · rw [observerMob_zero ho0]
      exact mem_image_of_mem pt (mem_insert _ _)
    · refine ⟨b.η t,mem_insert_of_mem _ ⟨t,ht,rfl⟩,?_⟩
      change pt (value (M (pt (e.η (min t s))))) = M (pt (e.η t))
      rw [min_eq_left ht,hpt _ (mem_insert_of_mem _ ⟨t,ht,rfl⟩)]

/-- A jointly measurable chart for the component of the past seen from
a fixed off-past finite observer. Its value outside that event may
be arbitrary. -/
theorem exists_observer_chart (o : ℂ) (s : ℝ) :
    ∃ G : CutRecord × ℂ → Sph, Measurable G ∧
      ∀ (e : PlaneRay), e.generated → e.η s ≠ 0 → o ∉ e.trace s → ∀ ρ : ℝ,
      ∃ f : SphereMap, Extended f disc (connectedComponentIn (pt '' e.trace s)ᶜ (pt o)) ∧
        ∀ z ∈ closure D, G (e.record ρ s,z) = f (pt z) := by
  obtain ⟨F,hF,hFread⟩ := exists_compact_chart
  let M := observerMob o
  let T : ℂ → ℂ := value ∘ M ∘ pt
  have hT : Measurable T := N1_1.measurable_value.comp
    (M.continuous.measurable.comp OnePoint.continuous_coe.measurable)
  let η : CutRecord → (ℝ → ℂ) := fun H t => T (recordTrace H t)
  have hη : Measurable η := Measurable.of_eval fun t =>
    hT.comp ((measurable_pi_apply t).comp measurable_recordTrace)
  let H : CutRecord → NonemptyCompacts ℂ := traceHullRead s ∘ η
  have hH : Measurable H := (measurable_traceHullRead s).comp hη
  let G : CutRecord × ℂ → Sph := fun b => M.symm (F (H b.1,b.2))
  have hG : Measurable G := M.symm.continuous.measurable.comp
    (hF.comp ((hH.comp measurable_fst).prodMk measurable_snd))
  refine ⟨G,hG,fun e hg hn ho ρ => ?_⟩
  let b : PlaneRay := ⟨fun _ => 0,fun _ => 0,fun t => T (e.η (min t s))⟩
  have hgood : N21_3.GoodRay b ∧ pt '' b.trace s = M '' (pt '' e.trace s) := observer_goodRay hg ho
  obtain ⟨hb,htrace⟩ := hgood
  have he : η (e.record ρ s) = b.η := rfl
  let K := H (e.record ρ s)
  have hK : (K : Set ℂ) = b.trace s := by
    change (traceHullRead s (η (e.record ρ s)) : Set ℂ) = _
    rw [he,traceHullRead_eq hb]
  have hMtrace : pt '' (K : Set ℂ) = M '' (pt '' e.trace s) := by rw [hK]; exact htrace
  obtain ⟨hC,hconn,hnt,hLC⟩ := prefix_continuum hg s hn
  have hconn' : IsConnected (pt '' (K : Set ℂ)) := by
    rw [hMtrace]
    exact hconn.image M M.continuous.continuousOn
  have hnt' : (pt '' (K : Set ℂ)).Nontrivial := by
    rw [hMtrace]
    exact hnt.image M.injective
  have hLC' : LocallyConnectedSpace (pt '' (K : Set ℂ)) := by
    rw [hMtrace]
    exact locallyConnectedSpace_of_locConn ((locConn_of_locallyConnectedSpace _).image_homeomorph M)
  have h0K : (0 : ℂ) ∈ (K : Set ℂ) := by rw [hK]; exact mem_insert _ _
  have hExt := mem_exteriorHull_of_continuum h0K hconn' hnt' hLC'
  let V := connectedComponentIn (pt '' e.trace s)ᶜ (pt o)
  have ho' : pt o ∈ (pt '' e.trace s)ᶜ := by
    rintro ⟨z,hz,he⟩
    exact ho (OnePoint.coe_injective he ▸ hz)
  have hV : M '' V = unboundedComp (K : Set ℂ) := by
    unfold V unboundedComp
    rw [M.image_connectedComponentIn ho',M.image_compl,← hMtrace,observerMob_pole]
  let f : SphereMap := M.symm ∘ hullChart K
  have hf := extended_postcompose (reciprocal_hullChart hExt).1 (observerMob_symm_holo o)
  have hU : M.symm '' unboundedComp (K : Set ℂ) = V := by rw [← hV]; exact M.symm_image_image V
  have hf' : Extended f disc V := by
    rw [← hU]
    exact hf
  refine ⟨f,hf',fun z hz => ?_⟩
  change M.symm (F (K,z)) = M.symm (hullChart K (pt z))
  rw [hFread K hExt z hz]

end IGBlueprint.Lib.N23_1
