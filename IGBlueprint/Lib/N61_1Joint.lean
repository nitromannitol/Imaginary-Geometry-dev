import IGBlueprint.Lib.N61_1P
import IGBlueprint.Lib.N1_1LiftMeas

/-! The section of the measurable event below is the event of a strict
record jump into the indicated section of the null envelope, before
entering a fixed closed set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N61_1
open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

variable {Ω : Type*} [MeasurableSpace Ω]

theorem strict_skip_time {A : Curve} {s : Side} {t x : ℝ} (h : skips A s t x)
    {b : Bool} {q : ℚ} {M : ℕ} {y : ℚ} (hA : A ∈ Sk b q M y)
    (hG : G b q M A = realPt x) : A.firstTime (Fz b q M) = t := by
  obtain ⟨ht,hx,-,z,hz,hmax⟩ := h
  obtain ⟨-,h0,hmem,-⟩ := hA
  have htI : t ∈ unitInterval := ⟨ht.1.le,ht.2⟩
  refine le_antisymm (csInf_le (bdd_first A _) (mem_insert_of_mem _ ⟨htI,?_⟩)) ?_
  · rwa [hx,← hG]
  · by_contra! hlt
    refine (not_le.mpr hz) (hmax x ⟨_,⟨h0.le,hlt⟩,?_⟩)
    rw [run_of_mem (show A.firstTime (Fz b q M) ∈ unitInterval from
      ⟨h0.le, firstTime_le_one _ _⟩)]
    exact hG

theorem measurable_jump_test {E : Set (Ω × ℝ)} (hE : MeasurableSet E)
    {U : Set Sph} (hU : IsClosed U) :
    MeasurableSet {p : Ω × Curve | ∃ s t x, skips p.2 s t x ∧
      t ≤ p.2.firstTime U ∧ (p.1,x) ∈ E} := by
  let S (b : Bool) (q : ℚ) (M : ℕ) (y : ℚ) : Set (Ω × Curve) :=
    (Prod.snd ⁻¹' Sk b q M y) ∩
    {p | p.2.firstTime (Fz b q M) ≤ p.2.firstTime U} ∩
    (fun p => (p.1,(value (G b q M p.2)).re)) ⁻¹' E
  have hS (b q M y) : MeasurableSet (S b q M y) :=
    ((measurable_snd (measurableSet_Sk b q M y)).inter (measurableSet_le
      ((measurable_firstTime (isClosed_Fz b q M)).comp measurable_snd)
      ((measurable_firstTime hU).comp measurable_snd))).inter
      ((measurable_fst.prodMk (Complex.continuous_re.measurable.comp
        (N1_1.measurable_value.comp ((measurable_G b q M).comp measurable_snd)))) hE)
  suffices {p : Ω × Curve | ∃ s t x, skips p.2 s t x ∧
      t ≤ p.2.firstTime U ∧ (p.1,x) ∈ E} = ⋃ b, ⋃ q, ⋃ M, ⋃ y, ⋃ (_ : y < q), S b q M y by
    rw [this]
    exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun q =>
      MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ =>
        hS b q M y
  ext p
  simp only [mem_setOf_eq,mem_iUnion,S,mem_inter_iff,mem_preimage,exists_prop]
  constructor
  · rintro ⟨s,t,x,hs,ht,hx⟩
    obtain ⟨b,q,M,y,hy,hA,hG⟩ := sk_of_skips hs
    refine ⟨b,q,M,y,hy,⟨hA,(strict_skip_time hs hA hG).trans_le ht⟩,?_⟩
    rw [hG]
    exact hx
  · rintro ⟨b,q,M,y,hy,⟨hA,ht⟩,hx⟩
    obtain ⟨t,x,hs,hG⟩ := skips_of_sk hy hA
    rw [hG] at hx
    exact ⟨sOf b,t,x,hs,(strict_skip_time hs hA hG).symm.trans_le ht,hx⟩

end IGBlueprint.Lib.N61_1
