import IGBlueprint.Lib.N21_1PairCodeAt
import IGBlueprint.Lib.N21_1PairCodeKilling
import IGBlueprint.Lib.RadTransfer

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (dyad)

/-- Countable readings characterize the frozen continuous tails and the
unused-force convention. -/
def codeFrozen (a : CircleWord) (c : RadialCode) : Prop :=
  let r := decodeRadial c
  (∀ i : ℕ, a.data.length ≤ i → ∀ n k, r.V i (dyad n k)=0) ∧
  (r.life ≠ ⊤ → ∀ n k, r.W (max (dyad n k) r.life.toNNReal)=r.W r.life.toNNReal ∧
    ∀ i, r.V i (max (dyad n k) r.life.toNNReal)=r.V i r.life.toNNReal)

theorem codeFrozen_iff (a : CircleWord) (c : RadialCode) : codeFrozen a c ↔ (decodeRadial c).frozen a := by
  let r := decodeRadial c
  have hc := decodeRadial_continuous c
  constructor
  · rintro ⟨hUnused,hTail⟩
    refine ⟨hc.1,hc.2,fun i hi => ?_,fun t ht => ?_⟩
    · exact IGBlueprint.Lib.RadTransfer.eq_of_dyad (hc.2 i) continuous_const (hUnused i hi)
    · have hn : r.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
      have hle : r.life.toNNReal ≤ t := ((ENNReal.toNNReal_le_toNNReal hn ENNReal.coe_ne_top).2 ht)
      have hw : (fun s => r.W (max s r.life.toNNReal)) = fun _ => r.W r.life.toNNReal :=
        IGBlueprint.Lib.RadTransfer.eq_of_dyad (hc.1.comp (continuous_id.max continuous_const)) continuous_const
          (fun n k => (hTail hn n k).1)
      have hv (i : ℕ) : (fun s => r.V i (max s r.life.toNNReal)) = fun _ => r.V i r.life.toNNReal :=
        IGBlueprint.Lib.RadTransfer.eq_of_dyad ((hc.2 i).comp (continuous_id.max continuous_const)) continuous_const
          (fun n k => (hTail hn n k).2 i)
      exact ⟨by simpa only [max_eq_left hle] using congrFun hw t,
        fun i => by simpa only [max_eq_left hle] using congrFun (hv i) t⟩
  · intro hf
    refine ⟨fun i hi n k => congrFun (hf.2.2.1 i hi) _,fun hn n k => ?_⟩
    have hh : r.life ≤ ((max (dyad n k) r.life.toNNReal : ℝ≥0):ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hn] at ⊢
      exact ENNReal.coe_le_coe.2 (le_max_right _ _)
    exact hf.2.2.2 _ hh

theorem measurable_codeFrozen (a : CircleWord) : Measurable (fun c => codeFrozen a c) := by
  have hW {T : RadialCode → ℝ≥0} (hT : Measurable T) :=
    measurable_decodeRadial_W.comp (measurable_id.prodMk hT)
  have hV (i : ℕ) {T : RadialCode → ℝ≥0} (hT : Measurable T) :=
    (measurable_decodeRadial_V i).comp (measurable_id.prodMk hT)
  have hL : Measurable (fun c : RadialCode => c.2.2.toNNReal) := ENNReal.measurable_toNNReal.comp measurable_snd.snd
  unfold codeFrozen
  refine (Measurable.forall fun i => measurable_const.imp (Measurable.forall fun n => Measurable.forall fun k =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun (hV i (measurable_const (a := dyad n k))) measurable_const))).and ?_
  refine (measurableSet_setOfPred.1 ((measurableSet_eq_fun measurable_snd.snd measurable_const).compl)).imp ?_
  exact Measurable.forall fun n => Measurable.forall fun k =>
    ((measurableSet_setOfPred.1 (measurableSet_eq_fun (hW ((measurable_const (a := dyad n k)).max hL)) (hW hL)))).and
      (Measurable.forall fun i => measurableSet_setOfPred.1
        (measurableSet_eq_fun (hV i ((measurable_const (a := dyad n k)).max hL)) (hV i hL)))

/-- The exact frozen radial solution relation on the standard Borel
code space, including all lifetime and killing tests. -/
def codeSolves (q μ : ℝ) (a : CircleWord) (c : RadialExperimentCode) : Prop :=
  codeFrozen a c.2 ∧
  (∀ j k, (dyad j k:ℝ≥0∞) < c.2.2.2 → codeAt q μ a c (dyad j k)) ∧
  (c.2.2.2 ≠ ⊤ → codeAt q μ a c c.2.2.2.toNNReal) ∧
  (¬ ∃ t : ℝ≥0, (t:ℝ≥0∞) < c.2.2.2 ∧ ((decodeRadial c.2).atCut a t).killed) ∧
  (c.2.2.2 ≠ ⊤ → ((decodeRadial c.2).atCut a c.2.2.2.toNNReal).killed)

theorem codeSolves_iff {q μ : ℝ} {a : CircleWord} {c : RadialExperimentCode} :
    codeSolves q μ a c ↔ (decodeRadial c.2).solves q μ a (decodeAngle c.1) := by
  let r := decodeRadial c.2
  constructor
  · rintro ⟨hf,hdy,hend,hnot,hkill⟩
    refine ⟨(codeFrozen_iff a c.2).1 hf,fun t ht => ?_⟩
    obtain ⟨ho,hn,he⟩ := codeAt_all_of_dyad hdy hend t ht
    refine ⟨ho,?_,hn,he⟩
    constructor
    · intro hk
      by_contra heq
      exact hnot ⟨t,lt_of_le_of_ne ht heq,hk⟩
    · intro heq
      have hne : r.life ≠ ⊤ := heq ▸ ENNReal.coe_ne_top
      have hEq : r.life.toNNReal=t := by rw [← heq,ENNReal.toNNReal_coe]
      change c.2.2.2.toNNReal=t at hEq
      simpa only [hEq] using hkill hne
  · intro hs
    refine ⟨(codeFrozen_iff a c.2).2 hs.1,?_,?_,?_,?_⟩
    · intro j k h
      obtain ⟨ho,-,hn,he⟩ := hs.2 (dyad j k) h.le
      exact ⟨ho,hn,he⟩
    · intro hn
      obtain ⟨ho,-,hn',he⟩ := hs.2 c.2.2.2.toNNReal (ENNReal.coe_toNNReal hn).le
      exact ⟨ho,hn',he⟩
    · rintro ⟨t,ht,hk⟩
      exact ht.ne ((hs.2 t ht.le).2.1.1 hk)
    · intro hn
      exact (hs.2 _ (ENNReal.coe_toNNReal hn).le).2.1.2 (ENNReal.coe_toNNReal hn)

set_option maxHeartbeats 500000 in
theorem measurable_codeSolves (q μ : ℝ) (a : CircleWord) : Measurable (codeSolves q μ a) := by
  have hl : Measurable (fun c : RadialExperimentCode => c.2.2.2) := measurable_snd.snd.snd
  have hL : Measurable (fun c : RadialExperimentCode => c.2.2.2.toNNReal) := ENNReal.measurable_toNNReal.comp hl
  have hn : Measurable (fun c : RadialExperimentCode => c.2.2.2 ≠ ⊤) := measurableSet_setOfPred.1 ((measurableSet_eq_fun hl measurable_const).compl)
  unfold codeSolves
  exact ((measurable_codeFrozen a).comp measurable_snd).and
    ((Measurable.forall fun j => Measurable.forall fun k =>
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hl)).imp
        (measurable_codeAt q μ a (measurable_const (a := dyad j k)))).and
      ((hn.imp (measurable_codeAt q μ a hL)).and
        (((measurable_early_killed a).comp measurable_snd).not.and
          (hn.imp ((measurable_killed_at a (hT := ENNReal.measurable_toNNReal.comp (measurable_snd.snd : Measurable (fun c : RadialCode => c.2.2)))).comp measurable_snd)))))

end IGBlueprint.Lib.N21_1Pair
