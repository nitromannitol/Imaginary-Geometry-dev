import IGBlueprint.Lib.N22_1CapacityUpper
import IGBlueprint.Lib.N22_1StopPull

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- The geometric first exit and the frozen compact-exit code exist
whenever the continuous ray has a boundary hit and starts at the seed. -/
theorem exitRay_stopped_of_hit {e : PlaneRay} {V : Window} (hV : 0∈points V)
    (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hHit : ∃ t,e.η t∉points V) :
    (e.exitRay V).exitTime V=e.exitTime V ∧ (e.exitRay V).stoppedAt V := by
  let K := {t|e.η t∉points V}
  have hn : K.Nonempty := hHit
  have hb : BddBelow K := by
    obtain ⟨a,ha⟩ := eventually_atBot.1 (h0.eventually (V.isOpen.mem_nhds hV))
    exact ⟨a,fun t ht=>le_of_not_ge fun h=>ht (ha t h)⟩
  have hclosed : IsClosed K := V.isOpen.isClosed_compl.preimage hc
  have hhit : e.η (e.exitTime V)∉points V := hclosed.csInf_mem hn hb
  have hprev (t : ℝ) (ht : t<e.exitTime V) : e.η t∈points V := by
    by_contra hn
    exact ht.not_ge (csInf_le hb hn)
  have hT : (e.exitRay V).exitTime V=e.exitTime V :=
    exitTime_absolute_of_first le_rfl hhit hprev
  refine ⟨hT,?_⟩
  unfold PlaneRay.stoppedAt
  rw [hT]
  refine ⟨?_,?_,?_⟩
  · simpa [PlaneRay.exitRay,PlaneRay.absolute] using hhit
  · intro t ht
    simpa [PlaneRay.exitRay,PlaneRay.absolute,min_eq_right ht.le] using hprev t ht
  · change (e.exitRay V).absolute ((e.exitRay V).exitTime V)=e.exitRay V
    rw [hT]
    simp only [PlaneRay.exitRay,absolute_absolute,min_self]

/-- The capacity bound forces every all-time generated ray to leave a
bounded exit window, with no landing assumption. -/
theorem generated_has_exit {e : PlaneRay} {V : Window} (he : e.generated)
    (hV : 0∈points V) (hb : Bornology.IsBounded (points V)) :
    ∃ t,e.η t∉points V := by
  by_contra! h
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:ℂ)
  let r := max R 1
  have hr : 0<r := lt_of_lt_of_le one_pos (le_max_right _ _)
  let t := Real.log r+1
  have hK : e.trace t⊆closedBall (0:ℂ) r := by
    intro z hz
    rcases hz with rfl|⟨s,hs,rfl⟩
    · exact mem_closedBall_self hr.le
    · exact (closedBall_subset_closedBall (le_max_left _ _)) (hR (h s))
  have hf := ((he t).2.2.2 t le_rfl).2.1.1
  have hcap := capacity_le_log_radius hr hK hf
  dsimp [t] at hcap
  linarith

/-- A stop on the compact-exit code of an unbounded entrance ray pulls
back to an absolute stop on the full entrance ray. Only the genuine
first exit is used. -/
theorem recordStop_comp_exit_of_hit {P : Measure PlaneRay} {V : Window}
    (hV : 0∈points V)
    (hP : ∀ᵐ e∂P,e∈planeCont ∧ Tendsto e.η atBot (𝓝 0) ∧ ∃ t,e.η t∉points V)
    {τ : PlaneRay→ℝ} (hτ : RecordStop (P.map (fun e=>e.exitRay V)) PlaneRay.absolute τ)
    (hbound : ∀ᵐ e∂P.map (fun e=>e.exitRay V),τ e ≤ e.exitTime V) :
    RecordStop P PlaneRay.absolute (fun e=>τ (e.exitRay V)) := by
  have hR := aemeasurable_exitRay measurable_id (hP.mono fun _ h=>h.1) V
  refine ⟨hτ.1.comp_aemeasurable hR,?_⟩
  intro s
  obtain ⟨B,hB,hBE⟩ := hτ.2 s
  obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
  refine ⟨(fun e=>e.absolute s) ⁻¹' (C∪hitPast V),MeasurableSpace.measurableSet_comap.2
    ⟨_,hC.union (measurableSet_hitPast V),rfl⟩,?_⟩
  filter_upwards [hP,ae_of_ae_map hR hBE,ae_of_ae_map hR hbound] with e he hE hb
  obtain ⟨hT,hstop⟩ := exitRay_stopped_of_hit hV he.1.1.2 he.2.1 he.2.2
  simp only [id_eq] at hb hE
  rw [hT] at hb
  have hhit : e.η (e.exitTime V)∉points V := by
    have hh := hstop.1
    change (e.exitRay V).η ((e.exitRay V).exitTime V)∉points V at hh
    rw [hT] at hh
    simpa [PlaneRay.exitRay,PlaneRay.absolute] using hh
  have hprev (u : ℝ) (hu : u<e.exitTime V) : e.η u∈points V := by
    have hh := hstop.2.1 u (by rwa [hT])
    simpa [PlaneRay.exitRay,PlaneRay.absolute,min_eq_right hu.le] using hh
  change τ (e.exitRay V) ≤ s ↔ e.absolute s∈C∪hitPast V
  rw [mem_union,hitPast_absolute_iff he.1 hhit hprev]
  by_cases hs : e.exitTime V ≤ s
  · simp [hs,hb.trans hs]
  · have hh : (e.exitRay V).absolute s=e.absolute s := by
      simp only [PlaneRay.exitRay,absolute_absolute,min_eq_right (le_of_not_ge hs)]
    simpa [hs,hh] using hE

end IGBlueprint.Lib.N22_1
