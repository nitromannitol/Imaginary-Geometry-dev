import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N24_3StrictAnchoredStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N22_1 N20_0 N21_2

theorem strictRecordStop_comp_exit_of_hit {P : Measure PlaneRay} {V : Window}
    (hV : 0∈points V)
    (hP : ∀ᵐ e∂P,e∈planeCont ∧ Tendsto e.η atBot (𝓝 0) ∧ ∃ t,e.η t∉points V)
    {τ : PlaneRay→ℝ} (hτ : StrictPlaneRecordStop (P.map (fun e=>e.exitRay V)) PlaneRay.absolute τ)
    (hbound : ∀ᵐ e∂P.map (fun e=>e.exitRay V),τ e ≤ e.exitTime V) :
    StrictPlaneRecordStop P PlaneRay.absolute (fun e=>τ (e.exitRay V)) := by
  have hR := aemeasurable_exitRay measurable_id (hP.mono fun _ h=>h.1) V
  refine ⟨hτ.1.comp_aemeasurable hR,?_⟩
  intro s
  obtain ⟨B,hB,hBE⟩ := hτ.2 s
  obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
  let D := ⋃ q : {q : ℚ // (q:ℝ)<s}, (strictAbsoluteRead ((q:ℚ):ℝ)) ⁻¹' hitPast V
  have hD : MeasurableSet D := MeasurableSet.iUnion fun q=>
    (measurable_strictAbsoluteRead _ ) (measurableSet_hitPast V)
  refine ⟨(fun e=>e.absolute s) ⁻¹' (C∪D),MeasurableSpace.measurableSet_comap.2
    ⟨_,hC.union hD,rfl⟩,?_⟩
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
  have hDe : e.absolute s∈D↔e.exitTime V<s := by
    change (e.absolute s∈⋃ q : {q : ℚ // (q:ℝ)<s}, _)↔_
    simp only [mem_iUnion,mem_preimage]
    constructor
    · rintro ⟨q,hq⟩
      rw [strictAbsoluteRead_eq he.1 q.2.le,hitPast_absolute_iff he.1 hhit hprev] at hq
      exact hq.trans_lt q.2
    · intro h
      obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn h
      refine ⟨⟨q,hq2⟩,?_⟩
      rw [strictAbsoluteRead_eq he.1 hq2.le,hitPast_absolute_iff he.1 hhit hprev]
      exact hq1.le
  change τ (e.exitRay V) < s ↔ e.absolute s∈C∪D
  rw [mem_union,hDe]
  by_cases hs : e.exitTime V < s
  · simp [hs,hb.trans_lt hs]
  · have hh : (e.exitRay V).absolute s=e.absolute s := by
      simp only [PlaneRay.exitRay,absolute_absolute,min_eq_right (le_of_not_gt hs)]
    simpa [hs,hh] using hE

end IGBlueprint.Lib.N24_3
