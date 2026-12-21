import IGBlueprint.Lib.N3_2IntermediateInteriorLaw

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N21_1Pair

/-- The positive initial second gap is itself a measurable parameter
of the exact continuous path relation. -/
theorem measurableSet_gapGlobalRelationAll (k ρ : ℝ) :
    MeasurableSet {z : ℝ×GapRecord | 0<z.1 ∧ GapGlobalRelation k ρ z.1 z.2} := by
  have hB (t : ℝ≥0) : Measurable (fun z : ℝ×GapRecord=>z.2.1 t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_fst.comp measurable_snd)
  have hX (t : ℝ≥0) : Measurable (fun z : ℝ×GapRecord=>z.2.2.1 t) :=
    (ContinuousMap.measurable_eval t).comp ((measurable_fst.comp measurable_snd).comp measurable_snd)
  have hD (t : ℝ≥0) : Measurable (fun z : ℝ×GapRecord=>z.2.2.2 t) :=
    (ContinuousMap.measurable_eval t).comp ((measurable_snd.comp measurable_snd).comp measurable_snd)
  obtain ⟨hFX₀,hFD₀⟩ := measurable_gap_drifts k ρ
  have hP : Measurable (fun z : (ℝ×GapRecord)×ℝ=>(z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hFX := hFX₀.comp hP
  have hFD := hFD₀.comp hP
  have hPosX := measurableSet_positive_gap_paths.preimage ((measurable_fst.comp measurable_snd).comp measurable_snd :
    Measurable (fun z : ℝ×GapRecord=>z.2.2.1))
  have hPosD := measurableSet_positive_gap_paths.preimage ((measurable_snd.comp measurable_snd).comp measurable_snd :
    Measurable (fun z : ℝ×GapRecord=>z.2.2.2))
  have hI (n : ℕ) : MeasurableSet {z : ℝ×GapRecord | IntervalIntegrable (gapXDrift k ρ z.2) volume 0 n ∧
      IntervalIntegrable (gapDDrift z.2) volume 0 n} :=
    (measurableSet_setOfPred.2 (measurable_intervalIntegrable_at hFX (measurable_const (a:=(n:ℝ≥0))))).inter
    (measurableSet_setOfPred.2 (measurable_intervalIntegrable_at hFD (measurable_const (a:=(n:ℝ≥0)))))
  have hEqX (q : ℚ) : MeasurableSet {z : ℝ×GapRecord |
      z.2.2.1 (max 0 (q:ℝ)).toNNReal=z.2.2.1 0-Real.sqrt k*z.2.1 (max 0 (q:ℝ)).toNNReal+
        ∫ t in (0:ℝ)..max 0 (q:ℝ),gapXDrift k ρ z.2 t} := by
    have hh := measurableSet_eq_fun (hX (max 0 (q:ℝ)).toNNReal)
      (((hX 0).sub (measurable_const.mul (hB (max 0 (q:ℝ)).toNNReal))).add
        (measurable_intervalIntegral_at hFX (measurable_const (a:=(max 0 (q:ℝ)).toNNReal))))
    simpa [Real.coe_toNNReal _ (le_max_left _ _)] using hh
  have hEqD (q : ℚ) : MeasurableSet {z : ℝ×GapRecord |
      z.2.2.2 (max 0 (q:ℝ)).toNNReal=z.2.2.2 0+
        ∫ t in (0:ℝ)..max 0 (q:ℝ),gapDDrift z.2 t} := by
    have hh := measurableSet_eq_fun (hD (max 0 (q:ℝ)).toNNReal)
      ((hD 0).add (measurable_intervalIntegral_at hFD (measurable_const (a:=(max 0 (q:ℝ)).toNNReal))))
    simpa [Real.coe_toNNReal _ (le_max_left _ _)] using hh
  have hEq : {z : ℝ×GapRecord | 0<z.1 ∧ GapGlobalRelation k ρ z.1 z.2} =
      {z | 0<z.1 ∧ z.2.1 0=0 ∧ z.2.2.1 0=0 ∧ z.2.2.2 0=z.1 ∧
      (∀ t : ℝ≥0,0<t→0<z.2.2.1 t) ∧ (∀ t : ℝ≥0,0<t→0<z.2.2.2 t) ∧
      (∀ n : ℕ,IntervalIntegrable (gapXDrift k ρ z.2) volume 0 n ∧
        IntervalIntegrable (gapDDrift z.2) volume 0 n) ∧
      (∀ r : ℚ,z.2.2.1 (max 0 (r:ℝ)).toNNReal=z.2.2.1 0-Real.sqrt k*z.2.1 (max 0 (r:ℝ)).toNNReal+
        ∫ t in (0:ℝ)..max 0 (r:ℝ),gapXDrift k ρ z.2 t) ∧
      (∀ r : ℚ,z.2.2.2 (max 0 (r:ℝ)).toNNReal=z.2.2.2 0+
        ∫ t in (0:ℝ)..max 0 (r:ℝ),gapDDrift z.2 t)} := by
    ext z;by_cases hd : 0<z.1
    · simpa [hd] using gapGlobalRelation_countable hd z.2
    · simp [hd]
  rw [hEq,setOf_and,setOf_and,setOf_and,setOf_and,setOf_and,setOf_and,setOf_and,setOf_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_eq_fun (hB 0) measurable_const).inter
      ((measurableSet_eq_fun (hX 0) measurable_const).inter
        ((measurableSet_eq_fun (hD 0) measurable_fst).inter
          (hPosX.inter (hPosD.inter ((by rw [setOf_forall];exact MeasurableSet.iInter hI).inter
            ((by rw [setOf_forall];exact MeasurableSet.iInter hEqX).inter
              (by rw [setOf_forall];exact MeasurableSet.iInter hEqD))))))))


def allGapProj (k ρ : ℝ) :
    {z : ℝ×GapRecord // 0<z.1 ∧ GapGlobalRelation k ρ z.1 z.2}→ℝ×GapPath :=
  fun z=>(z.1.1,z.1.2.1)

theorem measurableEmbedding_allGapProj {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    MeasurableEmbedding (allGapProj k ρ) := by
  have := (measurableSet_gapGlobalRelationAll k ρ).standardBorel
  apply ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp measurable_subtype_coe).measurableEmbedding
  intro a b he
  have hd : a.1.1=b.1.1 := congrArg Prod.fst he
  have hB : a.1.2.1=b.1.2.1 := congrArg Prod.snd he
  apply Subtype.ext
  apply Prod.ext hd
  have hb : GapGlobalRelation k ρ a.1.1 b.1.2 := by rw [hd];exact b.2.2
  have hi := (measurableEmbedding_gapProj hk hk4 hρ a.2.1).injective
    (a:=⟨a.1.2,a.2.2⟩) (b:=⟨b.1.2,hb⟩) hB
  exact congrArg Subtype.val hi

/-- Jointly Borel law read in the frozen gap parameter and Brownian
path, with the exact per-parameter universal read on every soluble
record. -/
def allGapSolve (k ρ : ℝ) : ℝ×GapPath→GapRecord :=
  Function.extend (allGapProj k ρ) (fun z=>z.1.2) (fun _=>0)

theorem measurable_allGapSolve {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    Measurable (allGapSolve k ρ) :=
  (measurableEmbedding_allGapProj hk hk4 hρ).measurable_extend
    (measurable_snd.comp measurable_subtype_coe) measurable_const

theorem allGapSolve_of_relation {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d)
    {z : GapRecord} (hz : GapGlobalRelation k ρ d z) :
    allGapSolve k ρ (d,z.1)=z :=
  (measurableEmbedding_allGapProj hk hk4 hρ).injective.extend_apply _ _ ⟨(d,z),hd,hz⟩

theorem allGapSolve_agrees {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d)
    {b : GapPath} (hz : GapGlobalRelation k ρ d (gapSolve k ρ d b)) (hb : (gapSolve k ρ d b).1=b) :
    allGapSolve k ρ (d,b)=gapSolve k ρ d b := by
  have h := allGapSolve_of_relation hk hk4 hρ hd hz
  rwa [hb] at h

end IGBlueprint.Lib.N3_2
