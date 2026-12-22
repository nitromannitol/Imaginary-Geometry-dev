import IGBlueprint.Lib.N24_3RightGerm
import IGBlueprint.Lib.N24_3InverseStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib
open QuantumZipper.GermZeroOne

/-- Completed right continuity at deterministic source capacities
converts the strict inverse-clock events to the exact original
RecordStop, including equality at the random image capacity. -/
theorem recordStop_of_strict_right_germ {P : Measure PlaneRay}
    (hc : ∀ᵐ e∂P,e∈N20_0.planeCont)
    (hRC : ∀ s : ℝ,∀ A : Set PlaneRay,
      (∀ n,Known P (observed (fun e=>e.absolute (s+epsSeq n))) A)→
      Known P (observed (fun e=>e.absolute s)) A)
    {σ : PlaneRay→ℝ} (hσ : StrictPlaneRecordStop P PlaneRay.absolute σ) :
    RecordStop P PlaneRay.absolute σ := by
  refine ⟨hσ.1,fun s=>hRC s _ ?_⟩
  intro n
  have hD (j : ℕ) : ∃ D : Set PlaneRay,MeasurableSet D ∧
      ∀ᵐ e∂P,σ e<s+epsSeq (max j n)↔
        strictAbsoluteRead (s+epsSeq (max j n)) (e.absolute (s+epsSeq n))∈D := by
    obtain ⟨C,hC,hCe⟩ := hσ.2 (s+epsSeq (max j n))
    obtain ⟨D,hD,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hC
    have hle : s+(epsSeq (max j n):ℝ)≤ s+epsSeq n :=
      add_le_add_right (by exact_mod_cast epsSeq_antitone (le_max_right j n)) s
    refine ⟨D,hD,?_⟩
    filter_upwards [hCe,hc] with e he hce
    rwa [strictAbsoluteRead_eq hce hle]
  choose D hDm hDe using hD
  let C : Set PlaneRay := ⋂ j : ℕ,(strictAbsoluteRead (s+epsSeq (max j n))) ⁻¹' D j
  have hCm : MeasurableSet C := MeasurableSet.iInter fun j=>
    measurable_strictAbsoluteRead _ (hDm j)
  refine ⟨(fun e=>e.absolute (s+epsSeq n)) ⁻¹' C,MeasurableSpace.measurableSet_comap.2
    ⟨_,hCm,rfl⟩,?_⟩
  filter_upwards [ae_all_iff.2 hDe] with e he
  change σ e≤ s↔e.absolute (s+epsSeq n)∈C
  simp only [C,mem_iInter,mem_preimage,←he]
  constructor
  · intro h j
    exact h.trans_lt (lt_add_of_pos_right _ (NNReal.coe_pos.2 (epsSeq_pos _)))
  · intro h
    by_contra hn
    have hpos : 0<σ e-s := sub_pos.2 (lt_of_not_ge hn)
    have hlim : Tendsto (fun j : ℕ=>(epsSeq j:ℝ)) atTop (𝓝 0) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp tendsto_epsSeq
    obtain ⟨j,hj⟩ := (hlim.eventually (Iio_mem_nhds hpos)).exists
    have hh : (epsSeq (max j n):ℝ)≤epsSeq j := by exact_mod_cast epsSeq_antitone (le_max_left j n)
    linarith [h j]

end IGBlueprint.Lib.N24_3
