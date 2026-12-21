import IGBlueprint.Lib.N28_1BankOutcome
import IGBlueprint.Lib.N28_1InvRead
import IGBlueprint.Lib.N28_1TipCode
import IGBlueprint.Lib.N4_5CompactObservation

/-! Countable Borel tests for the original bank conclusion: access of
dense rational angles, no hit on compact subarcs, and no reversed pair
of circle contacts on compact parameter sets. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1BankTests
open N28_1TipCode N28_1InvRead N4_5CompactObservation

variable (e : Side)

def anglePt (W : Angle) (v : ℝ) := cis (W 0+e.sign*v)

theorem continuous_anglePt (W : Angle) : Continuous (anglePt e W) := by unfold anglePt cis;fun_prop

theorem measurable_anglePt (v : ℝ) : Measurable (fun W : Angle=>anglePt e W v) :=
  (show Continuous cis by unfold cis;fun_prop).measurable.comp ((measurable_pi_apply 0).add_const (e.sign*v))

def denseDisk : Set ℂ := N20_1Z.Sd∩D

theorem denseDisk_countable : denseDisk.Countable :=
  (TopologicalSpace.exists_countable_dense ℂ).choose_spec.1.mono inter_subset_left

/-- Each rational angle in the proposed bank lies in the closure of the
image of the fixed countable dense interior disk subset. -/
def AccessTest (T : ℝ≥0) (ε : ℝ) : Set Angle :=
  {W | ∀ v : ℚ,(v:ℝ)∈Ioo 0 ε→∀ n : ℕ,∃ z∈denseDisk,
    dist (invRead T (W,z)) (anglePt e W (-v:ℝ))<1/((n:ℝ)+1)}

theorem measurableSet_accessTest (T : ℝ≥0) (ε : ℝ) : MeasurableSet (AccessTest e T ε) := by
  have he : AccessTest e T ε=⋂ v : ℚ,⋂ _ : (v:ℝ)∈Ioo 0 ε,⋂ n : ℕ,⋃ z∈denseDisk,
      {W | dist (invRead T (W,z)) (anglePt e W (-v:ℝ))<1/((n:ℝ)+1)} := by
    ext W;simp [AccessTest]
  rw [he]
  exact MeasurableSet.iInter fun v=>MeasurableSet.iInter fun _=>MeasurableSet.iInter fun n=>
    MeasurableSet.biUnion denseDisk_countable fun z _=>measurableSet_lt
      (((measurable_invRead T).comp (measurable_id.prodMk measurable_const)).dist (measurable_anglePt e _)) measurable_const

def avoidCompact (T : ℝ≥0) (ε : ℝ) (n : ℕ) : Set (ℝ≥0×ℝ) :=
  Icc 0 T ×ˢ Icc (1/((n:ℝ)+1)) ε

def AvoidTest (T : ℝ≥0) (ε : ℝ) : Set Angle :=
  {W | ∀ n : ℕ,∀ p∈avoidCompact T ε n,tipCode W p.1≠anglePt e W (-p.2)}

theorem measurableSet_avoidTest (T : ℝ≥0) (ε : ℝ) : MeasurableSet (AvoidTest e T ε) := by
  have he : AvoidTest e T ε=(⋃ n : ℕ,{W | ∃ p∈avoidCompact T ε n,
    dist (tipCode W p.1) (anglePt e W (-p.2))≤0})ᶜ := by
    ext W;simp [AvoidTest,dist_le_zero]
  rw [he]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro n
  exact measurableSet_exists_le_compact (isCompact_Icc.prod isCompact_Icc)
    (f:=fun W p=>dist (tipCode W p.1) (anglePt e W (-p.2)))
    (fun W=>(((tipCode W).continuous.comp continuous_fst).dist
      ((continuous_anglePt e W).comp continuous_snd.neg)).continuousOn)
    (fun p _=>((ContinuousMap.continuous_eval_const p.1).measurable.comp measurable_tipCode).dist (measurable_anglePt e _)) measurable_const

/-- A compact exhaustion of positive, separated time pairs and two
interior angles in the reverse order. -/
def orderCompact (T : ℝ≥0) (n : ℕ) : Set ((ℝ≥0×ℝ≥0)×(ℝ×ℝ)) :=
  let d : ℝ≥0 := 1/(n+1)
  let δ := (d:ℝ)
  ((Icc d T ×ˢ Icc d T) ×ˢ (Icc δ (2*π-δ) ×ˢ Icc δ (2*π-δ))) ∩
    {p | p.1.1+d≤p.1.2 ∧ p.2.2≤p.2.1}

theorem isCompact_orderCompact (T : ℝ≥0) (n : ℕ) : IsCompact (orderCompact T n) := by
  exact ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    ((isClosed_le (continuous_fst.fst.add continuous_const) continuous_fst.snd).inter
      (isClosed_le continuous_snd.snd continuous_snd.fst))

def OrderTest (T : ℝ≥0) : Set Angle :=
  {W | ∀ n : ℕ,∀ p∈orderCompact T n,
    ¬(tipCode W p.1.1=anglePt e W p.2.1 ∧ tipCode W p.1.2=anglePt e W p.2.2)}

theorem measurableSet_orderTest (T : ℝ≥0) : MeasurableSet (OrderTest e T) := by
  let F (W : Angle) (p : (ℝ≥0×ℝ≥0)×(ℝ×ℝ)) :=
    dist (tipCode W p.1.1) (anglePt e W p.2.1)+dist (tipCode W p.1.2) (anglePt e W p.2.2)
  have hF (W : Angle) (p : (ℝ≥0×ℝ≥0)×(ℝ×ℝ)) : F W p≤0↔
      tipCode W p.1.1=anglePt e W p.2.1 ∧ tipCode W p.1.2=anglePt e W p.2.2 := by
    constructor
    · intro h
      exact ⟨dist_le_zero.1 (by dsimp [F] at h;linarith [dist_nonneg (x:=tipCode W p.1.2) (y:=anglePt e W p.2.2)]),
        dist_le_zero.1 (by dsimp [F] at h;linarith [dist_nonneg (x:=tipCode W p.1.1) (y:=anglePt e W p.2.1)])⟩
    · rintro ⟨h₁,h₂⟩;simp [F,h₁,h₂]
  have he : OrderTest e T=(⋃ n : ℕ,{W | ∃ p∈orderCompact T n,F W p≤0})ᶜ := by
    ext W;simp [OrderTest,hF]
  rw [he]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro n
  exact measurableSet_exists_le_compact (isCompact_orderCompact T n) (f:=F)
    (fun W=>((((tipCode W).continuous.comp continuous_fst.fst).dist
      ((continuous_anglePt e W).comp continuous_snd.fst)).add (((tipCode W).continuous.comp continuous_fst.snd).dist
      ((continuous_anglePt e W).comp continuous_snd.snd))).continuousOn)
    (fun p _=>(((ContinuousMap.continuous_eval_const p.1.1).measurable.comp measurable_tipCode).dist (measurable_anglePt e _)).add
      (((ContinuousMap.continuous_eval_const p.1.2).measurable.comp measurable_tipCode).dist (measurable_anglePt e _))) measurable_const

/-- A positive rational retained-bank length suffices for the Borel
outcome read. -/
def BankCode (T : ℝ≥0) : Set Angle :=
  {W | ∃ ε : ℚ,(ε:ℝ)∈Ioo 0 (2*π) ∧ W∈AccessTest e T ε ∧ W∈AvoidTest e T ε ∧ W∈OrderTest e T}

theorem measurableSet_bankCode (T : ℝ≥0) : MeasurableSet (BankCode e T) := by
  have he : BankCode e T=⋃ ε : ℚ,⋃ _ : (ε:ℝ)∈Ioo 0 (2*π),AccessTest e T ε∩AvoidTest e T ε∩OrderTest e T := by
    ext W;simp [BankCode, and_assoc]
  rw [he]
  exact MeasurableSet.iUnion fun ε=>MeasurableSet.iUnion fun _=>
    ((measurableSet_accessTest e T ε).inter (measurableSet_avoidTest e T ε)).inter (measurableSet_orderTest e T)

end IGBlueprint.Lib.N28_1BankTests

#print axioms IGBlueprint.Lib.N28_1BankTests.anglePt
#print axioms IGBlueprint.Lib.N28_1BankTests.continuous_anglePt
#print axioms IGBlueprint.Lib.N28_1BankTests.measurable_anglePt
#print axioms IGBlueprint.Lib.N28_1BankTests.denseDisk
#print axioms IGBlueprint.Lib.N28_1BankTests.denseDisk_countable
#print axioms IGBlueprint.Lib.N28_1BankTests.AccessTest
#print axioms IGBlueprint.Lib.N28_1BankTests.measurableSet_accessTest
#print axioms IGBlueprint.Lib.N28_1BankTests.avoidCompact
#print axioms IGBlueprint.Lib.N28_1BankTests.AvoidTest
#print axioms IGBlueprint.Lib.N28_1BankTests.measurableSet_avoidTest
#print axioms IGBlueprint.Lib.N28_1BankTests.orderCompact
#print axioms IGBlueprint.Lib.N28_1BankTests.isCompact_orderCompact
#print axioms IGBlueprint.Lib.N28_1BankTests.OrderTest
#print axioms IGBlueprint.Lib.N28_1BankTests.measurableSet_orderTest
#print axioms IGBlueprint.Lib.N28_1BankTests.BankCode
#print axioms IGBlueprint.Lib.N28_1BankTests.measurableSet_bankCode
