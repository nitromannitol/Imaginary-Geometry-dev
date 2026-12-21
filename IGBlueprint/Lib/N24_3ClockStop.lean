import IGBlueprint.Lib.N24_4Conjugate
import IGBlueprint.Lib.N22_1StopPull

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

variable {P : Measure PlaneRay} {T : PlaneRay→PlaneRay}

/-- A strict comparison with a random image clock is read from the
source prefix using only countably many deterministic target cuts.
This is valid for the completed RecordStop of the frozen specification. -/
theorem strict_clock_stop_known (hT : Measurable T) {τ : PlaneRay→ℝ}
    (hτ : RecordStop (P.map T) PlaneRay.absolute τ)
    {s : ℝ} {θ : PlaneRay→ℝ} {C : PlaneRay→ℝ} (hC : Measurable C)
    (hθ : ∀ᵐ e∂P,θ e=C (e.absolute s))
    (hread : ∀ q : ℚ,∃ D : PlaneRay→PlaneRay,Measurable D ∧
      ∀ᵐ e∂P,(q:ℝ)≤θ e→(T e).absolute q=D (e.absolute s)) :
    Known P (observed (fun e : PlaneRay=>e.absolute s)) {e|τ (T e)<θ e} := by
  have hB (q : ℚ) : ∃ B : Set PlaneRay,MeasurableSet B ∧
      ∀ᵐ e∂P,τ (T e)≤q↔(T e).absolute q∈B := by
    obtain ⟨B,hB,hE⟩ := hτ.2 (q:ℝ)
    obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    exact ⟨A,hA,ae_of_ae_map hT.aemeasurable hE⟩
  choose B hBm hBe using hB
  choose D hDm hDe using hread
  let E : Set PlaneRay := ⋃ q : ℚ,{x|(q:ℝ)<C x}∩D q ⁻¹' B q
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun q=>
    (measurableSet_lt measurable_const hC).inter (hDm q (hBm q))
  refine ⟨(fun e=>e.absolute s) ⁻¹' E,MeasurableSpace.measurableSet_comap.2 ⟨_,hEm,rfl⟩,?_⟩
  filter_upwards [hθ,ae_all_iff.2 hBe,ae_all_iff.2 hDe] with e hθe hBe' hDe'
  change τ (T e)<θ e↔e.absolute s∈E
  simp only [E,mem_iUnion,mem_inter_iff,mem_setOf_eq,mem_preimage,←hθe]
  constructor
  · intro h
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn h
    refine ⟨q,hq2,?_⟩
    rw [←hDe' q hq2.le]
    exact (hBe' q).1 hq1.le
  · rintro ⟨q,hq,hBq⟩
    apply lt_of_le_of_lt ((hBe' q).2 ?_) hq
    rwa [hDe' q hq.le]

/-- A countable-valued target stop pulls back through the exact
clock without invoking right-continuity of the source history.
The equality case is handled by the corresponding deterministic
target record. -/
theorem countable_clock_stop_known (hT : Measurable T) {τ : PlaneRay→ℝ}
    (hτ : RecordStop (P.map T) PlaneRay.absolute τ)
    (hRat : ∀ᵐ e∂P,∃ q : ℚ,τ (T e)=q)
    {s : ℝ} {θ : PlaneRay→ℝ} {C : PlaneRay→ℝ} (hC : Measurable C)
    (hθ : ∀ᵐ e∂P,θ e=C (e.absolute s))
    (hread : ∀ q : ℚ,∃ D : PlaneRay→PlaneRay,Measurable D ∧
      ∀ᵐ e∂P,(q:ℝ)≤θ e→(T e).absolute q=D (e.absolute s)) :
    Known P (observed (fun e : PlaneRay=>e.absolute s)) {e|τ (T e)≤θ e} := by
  have hB (q : ℚ) : ∃ B : Set PlaneRay,MeasurableSet B ∧
      ∀ᵐ e∂P,τ (T e)≤q↔(T e).absolute q∈B := by
    obtain ⟨B,hB,hE⟩ := hτ.2 (q:ℝ)
    obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    exact ⟨A,hA,ae_of_ae_map hT.aemeasurable hE⟩
  choose B hBm hBe using hB
  choose D hDm hDe using hread
  let E : Set PlaneRay := ⋃ q : ℚ,{x|(q:ℝ)≤C x}∩D q ⁻¹' B q
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun q=>
    (measurableSet_le measurable_const hC).inter (hDm q (hBm q))
  refine ⟨(fun e=>e.absolute s) ⁻¹' E,MeasurableSpace.measurableSet_comap.2 ⟨_,hEm,rfl⟩,?_⟩
  filter_upwards [hθ,hRat,ae_all_iff.2 hBe,ae_all_iff.2 hDe] with e hθe hRat' hBe' hDe'
  change τ (T e)≤θ e↔e.absolute s∈E
  simp only [E,mem_iUnion,mem_inter_iff,mem_setOf_eq,mem_preimage,←hθe]
  constructor
  · intro h
    obtain ⟨q,hq⟩ := hRat'
    have hq' : (q:ℝ)≤θ e := hq ▸ h
    refine ⟨q,hq',?_⟩
    rw [←hDe' q hq']
    exact (hBe' q).1 hq.le
  · rintro ⟨q,hq,hBq⟩
    apply le_trans ((hBe' q).2 ?_) hq
    rwa [hDe' q hq]

end IGBlueprint.Lib.N24_3
