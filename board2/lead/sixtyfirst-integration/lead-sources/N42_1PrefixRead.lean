import IGBlueprint.Lib.StageLaw
import IGBlueprint.Laws

/-! Continuous representatives of the exact stopped word history, for
reading a nonanticipating test in the driving filtration. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1PrefixRead

/-- The product of coordinate observations appearing in `Stage.readAt`. -/
abbrev PrefixData := (ℝ≥0 → ℝ) × (Side → ℕ → ℝ≥0 → ℝ) × (ℝ≥0 → ℂ) × ℝ≥0∞

/-- A Borel continuous representative of a prefix, with its observed
lifetime unchanged. -/
def stageOfPrefix (p : PrefixData) : Stage :=
  ⟨⟨StageLaw.reg p.1,fun s i => StageLaw.reg (p.2.1 s i),p.2.2.2⟩,
    StageLaw.creg p.2.2.1⟩

theorem measurable_stageOfPrefix : Measurable stageOfPrefix := by
  have hW : Measurable fun p : PrefixData => (stageOfPrefix p).W :=
    StageLaw.measurable_reg fun t => (measurable_pi_apply t).comp measurable_fst
  have hV : Measurable fun p : PrefixData => (stageOfPrefix p).V := by
    refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => ?_
    exact StageLaw.measurable_reg fun t => (measurable_pi_apply t).comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp
        (measurable_fst.comp measurable_snd)))
  have hlife : Measurable fun p : PrefixData => (stageOfPrefix p).life :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hflag : Measurable fun p : PrefixData => decide (Continuous (stageOfPrefix p).W ∧
      ∀ s i, Continuous ((stageOfPrefix p).V s i)) := by
    have e : (fun p : PrefixData => decide (Continuous (stageOfPrefix p).W ∧
        ∀ s i, Continuous ((stageOfPrefix p).V s i))) = fun _ => true :=
      funext fun p => decide_eq_true ⟨StageLaw.continuous_reg _,fun s i => StageLaw.continuous_reg _⟩
    rw [e]
    exact measurable_const
  have hD : Measurable fun p : PrefixData => (stageOfPrefix p).toDrive :=
    StageLaw.measurable_of_comap (hW.prodMk (hV.prodMk (hlife.prodMk hflag)))
  have hη : Measurable fun p : PrefixData => (stageOfPrefix p).η :=
    StageLaw.measurable_creg fun t => (measurable_pi_apply t).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hηflag : Measurable fun p : PrefixData => decide (Continuous (stageOfPrefix p).η) := by
    have e : (fun p : PrefixData => decide (Continuous (stageOfPrefix p).η)) = fun _ => true :=
      funext fun p => decide_eq_true (StageLaw.continuous_creg _)
    rw [e]
    exact measurable_const
  exact StageLaw.measurable_of_comap (hD.prodMk (hη.prodMk hηflag))

/-- On continuous readings, reconstruction preserves each observed path
exactly, including the lifetime marker. -/
theorem stageOfPrefix_eq {p : PrefixData} (hW : Continuous p.1)
    (hV : ∀ s i, Continuous (p.2.1 s i)) (hη : Continuous p.2.2.1) :
    stageOfPrefix p = ⟨⟨p.1,p.2.1,p.2.2.2⟩,p.2.2.1⟩ := by
  have he : (fun s i => StageLaw.reg (p.2.1 s i)) = p.2.1 := by
    funext s i
    exact StageLaw.reg_eq (hV s i)
  unfold stageOfPrefix
  rw [StageLaw.reg_eq hW,he,StageLaw.creg_eq hη]

/-- A Borel test whose stopping decision depends only on the observed
prefix is known by that prefix, on any law where the continuous
representative reproduces the observation. -/
theorem known_test_of_prefix {P : Measure Stage} {R : Stage → PrefixData}
    {T : Stage → ℝ≥0∞} (hT : Measurable T) (t : ℝ≥0)
    (hrec : ∀ᵐ a ∂P, R (stageOfPrefix (R a)) = R a)
    (hRule : ∀ a b, R a = R b → (T a ≤ (t:ℝ≥0∞) ↔ T b ≤ (t:ℝ≥0∞))) :
    Known P (observed R) {a | T a ≤ (t:ℝ≥0∞)} := by
  let S : Set PrefixData := {p | T (stageOfPrefix p) ≤ (t:ℝ≥0∞)}
  have hS : MeasurableSet S := measurableSet_le (hT.comp measurable_stageOfPrefix) measurable_const
  refine ⟨R ⁻¹' S, MeasurableSpace.measurableSet_comap.2 ⟨S,hS,rfl⟩, ?_⟩
  filter_upwards [hrec] with a ha
  exact (hRule (stageOfPrefix (R a)) a ha).symm

end IGBlueprint.Lib.N42_1PrefixRead

#print axioms IGBlueprint.Lib.N42_1PrefixRead.measurable_stageOfPrefix
#print axioms IGBlueprint.Lib.N42_1PrefixRead.stageOfPrefix_eq

#print axioms IGBlueprint.Lib.N42_1PrefixRead.known_test_of_prefix
