import IGBlueprint.Lib.N24_3StrictPlaneStopFiber
import IGBlueprint.Lib.N22_1AnchoredLift
import IGBlueprint.Lib.N22_1ReindexLaw
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1AbsoluteRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N22_1 N20_0 N21_2

/-- Strict record stops pass to absolutely continuous anchored
components by the same completed-event argument as RecordStop. -/
theorem strictPlaneRecordStop_mono_ac {P Q : Measure PlaneRay} {H : Type} [MeasurableSpace H]
    (hPQ : P≪Q) {past : PlaneRay→ℝ→H} {τ : PlaneRay→ℝ}
    (hτ : StrictPlaneRecordStop Q past τ) :
    StrictPlaneRecordStop P past τ := by
  refine ⟨hτ.1.mono_ac hPQ,?_⟩
  intro s
  obtain ⟨B,hB,hEq⟩ := hτ.2 s
  exact ⟨B,hB,hPQ.ae_le hEq⟩

/-- Ordinary quotient record stops are in particular strict
record stops. The strict event is the union over earlier
rational deterministic cuts, all read from the retained prefix. -/
theorem strictPlaneRecordStop_of_recordStop {P : Measure PlaneRay} {τ : PlaneRay→ℝ}
    (hτ : RecordStop P PlaneRay.past τ) :
    StrictPlaneRecordStop P PlaneRay.past τ := by
  refine ⟨hτ.1,?_⟩
  intro s
  have hread (q : {q : ℚ// (q:ℝ)<s}) : ∃ B : Set PlaneRay,MeasurableSet[observed (fun e=>e.past s)] B ∧
      ∀ᵐ e∂P,τ e≤((q:ℚ):ℝ)↔e∈B := by
    obtain ⟨B,hB,hE⟩ := hτ.2 ((q:ℚ):ℝ)
    obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    let C (z : PlanePast) : PlanePast := fun t=>z (min ((q:ℚ):ℝ) t)
    have hCm : Measurable C := Measurable.of_eval fun t=>measurable_pi_apply _
    have he (e : PlaneRay) : C (e.past s)=e.past ((q:ℚ):ℝ) := by
      funext t
      dsimp [C,PlaneRay.past]
      rw [min_eq_left ((min_le_left _ _).trans q.2.le),min_comm ((q:ℚ):ℝ) t]
    refine ⟨(fun e=>e.past s) ⁻¹' (C ⁻¹' S),MeasurableSpace.measurableSet_comap.2
      ⟨_,hCm hS,rfl⟩,?_⟩
    filter_upwards [hE] with e he'
    simpa only [mem_preimage,he] using he'
  choose B hBm hBe using hread
  refine ⟨⋃ q,B q,MeasurableSet.iUnion hBm,?_⟩
  filter_upwards [ae_all_iff.2 hBe] with e he
  change τ e<s↔e∈⋃ q,B q
  simp only [mem_iUnion]
  constructor
  · intro h
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn h
    exact ⟨⟨q,hq2⟩,(he ⟨q,hq2⟩).1 hq1.le⟩
  · rintro ⟨q,hq⟩
    exact ((he q).2 hq).trans_lt q.2

/-- Anchoring the full real driver transfers each strict event to
the quotient retained prefix without any right-continuity claim. -/
theorem anchored_strictRecordStop {P : Measure PlaneRay} (hP : ∀ᵐ e∂P,e∈planeCont)
    (a : ℝ) (i : ℤ) {τ : PlaneRay→ℝ}
    (hτ : StrictPlaneRecordStop (P.map (anchoredRay a i)) PlaneRay.absolute τ) :
    StrictPlaneRecordStop P PlaneRay.past (fun e=>max a (τ (anchoredRay a i e))) := by
  have hR := aemeasurable_anchoredRay hP a i
  refine ⟨aemeasurable_const.max (hτ.1.comp_aemeasurable hR),?_⟩
  intro s
  by_cases ha : a<s
  · obtain ⟨D,hD,hDe⟩ := exists_anchored_history_read a s ha.le i
    obtain ⟨B,hB,hBe⟩ := hτ.2 s
    obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    refine ⟨(fun e=>e.past s) ⁻¹' (D ⁻¹' C),MeasurableSpace.measurableSet_comap.2 ⟨_,hD hC,rfl⟩,?_⟩
    filter_upwards [hP,ae_of_ae_map hR hBe] with e he hE
    change max a (τ (anchoredRay a i e))<s↔D (e.past s)∈C
    rw [hDe e he,max_lt_iff,and_iff_right ha]
    exact hE
  · refine ⟨∅,MeasurableSet.empty,ae_of_all _ fun e=>?_⟩
    simp [max_lt_iff,ha]

/-- Earlier absolute cuts are Borel functions of a later continuous absolute cut. -/
theorem strictAbsoluteRecordStop_of_recordStop {P : Measure PlaneRay} {τ : PlaneRay→ℝ}
    (hP : ∀ᵐ e∂P,e∈planeCont) (hτ : RecordStop P PlaneRay.absolute τ) :
    StrictPlaneRecordStop P PlaneRay.absolute τ := by
  refine ⟨hτ.1,?_⟩
  intro s
  have hread (q : {q : ℚ// (q:ℝ)<s}) : ∃ B : Set PlaneRay,MeasurableSet[observed (fun e=>e.absolute s)] B ∧
      ∀ᵐ e∂P,τ e≤((q:ℚ):ℝ)↔e∈B := by
    obtain ⟨B,hB,hE⟩ := hτ.2 ((q:ℚ):ℝ)
    obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    let C := strictAbsoluteRead ((q:ℚ):ℝ)
    have hCm : Measurable C := measurable_strictAbsoluteRead _
    refine ⟨(fun e=>e.absolute s) ⁻¹' (C ⁻¹' S),MeasurableSpace.measurableSet_comap.2
      ⟨_,hCm hS,rfl⟩,?_⟩
    filter_upwards [hE,hP] with e he hc
    change τ e≤((q:ℚ):ℝ)↔C (e.absolute s)∈S
    rwa [strictAbsoluteRead_eq hc q.2.le]
  choose B hBm hBe using hread
  refine ⟨⋃ q,B q,MeasurableSet.iUnion hBm,?_⟩
  filter_upwards [ae_all_iff.2 hBe] with e he
  change τ e<s↔e∈⋃ q,B q
  simp only [mem_iUnion]
  constructor
  · intro h
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn h
    exact ⟨⟨q,hq2⟩,(he ⟨q,hq2⟩).1 hq1.le⟩
  · rintro ⟨q,hq⟩
    exact ((he q).2 hq).trans_lt q.2

end IGBlueprint.Lib.N24_3
