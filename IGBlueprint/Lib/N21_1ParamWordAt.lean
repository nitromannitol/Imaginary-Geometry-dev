import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N21_1PairCodeRelation

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Fixed labels identify the variable finite-list indices exactly. -/
def paramLabel {N : ℕ} (u : ParamWord N) : Fin N ≃ (paramWord N u).Idx := finCongr (paramWord_length N u).symm

@[simp] theorem paramLabel_val {N : ℕ} (u : ParamWord N) (i : Fin N) : (paramLabel u i).val=i.val := rfl

@[simp] theorem paramLabel_v {N : ℕ} (u : ParamWord N) (i : Fin N) : (paramWord N u).v (paramLabel u i)=(u.2 i).1 := by
  simp [CircleWord.v,paramWord,paramLabel,List.get_eq_getElem] <;> rfl

@[simp] theorem paramLabel_ρ {N : ℕ} (u : ParamWord N) (i : Fin N) : (paramWord N u).ρ (paramLabel u i)=(u.2 i).2.1 := by
  simp [CircleWord.ρ,paramWord,paramLabel,List.get_eq_getElem] <;> rfl

@[simp] theorem paramLabel_turns {N : ℕ} (u : ParamWord N) (i : Fin N) : (paramWord N u).turns (paramLabel u i)=(u.2 i).2.2 := by
  simp [CircleWord.turns,paramWord,paramLabel,List.get_eq_getElem] <;> rfl

/-- The varying-word gap read retains the original signed turns. -/
def paramGap {N : ℕ} (i : Fin N) (p : ParamWord N × RadialCode) (t : ℝ≥0) : ℝ :=
  (decodeRadial p.2).V i.val t+2*π*((p.1.2 i).2.2:ℝ)-(decodeRadial p.2).W t

theorem paramGap_eq {N : ℕ} (i : Fin N) (u : ParamWord N) (c : RadialCode) (t : ℝ≥0) :
    (decodeRadial c).gap (paramWord N u) (paramLabel u i) t=paramGap i (u,c) t := by
  simp [Radial.gap,CircleWord.offset,paramGap]

theorem measurable_paramGap {N : ℕ} (i : Fin N) : Measurable (fun p : (ParamWord N × RadialCode) × ℝ≥0 => paramGap i p.1 p.2) := by
  have hV : Measurable (fun p : (ParamWord N × RadialCode) × ℝ≥0 => (decodeRadial p.1.2).V i.val p.2) := (measurable_decodeRadial_V i.val).comp (measurable_fst.snd.prodMk measurable_snd)
  have hW : Measurable (fun p : (ParamWord N × RadialCode) × ℝ≥0 => (decodeRadial p.1.2).W p.2) := measurable_decodeRadial_W.comp (measurable_fst.snd.prodMk measurable_snd)
  have hi : Measurable (fun p : (ParamWord N × RadialCode) × ℝ≥0 => p.1.1.2 i) := (measurable_pi_apply i).comp measurable_fst.fst.snd
  have hturn := (measurable_of_countable (f := fun k : ℤ => (k:ℝ))).comp hi.snd.snd
  exact (hV.add (measurable_const.mul hturn)).sub hW

theorem continuous_paramGap {N : ℕ} (i : Fin N) (p : ParamWord N × RadialCode) : Continuous (paramGap i p) :=
  (((decodeRadial_continuous p.2).2 i.val).add continuous_const).sub (decodeRadial_continuous p.2).1

@[simp] theorem paramWord_w {N : ℕ} (u : ParamWord N) : (paramWord N u).w=u.1 := rfl

def paramExperimentGap {N : ℕ} (i : Fin N) (p : ParamWord N × RadialExperimentCode) : ℝ≥0 → ℝ :=
  paramGap i (p.1,p.2.2)

theorem measurable_paramExperimentGap {N : ℕ} (i : Fin N) :
    Measurable fun p : (ParamWord N × RadialExperimentCode) × ℝ≥0 => paramExperimentGap i p.1 p.2 := by
  have hm : Measurable (fun p : (ParamWord N × RadialExperimentCode) × ℝ≥0 => ((p.1.1,p.1.2.2),p.2)) :=
    (measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd
  change Measurable ((fun p : (ParamWord N × RadialCode) × ℝ≥0 => paramGap i p.1 p.2) ∘ (fun p : (ParamWord N × RadialExperimentCode) × ℝ≥0 => ((p.1.1,p.1.2.2),p.2)))
  exact (measurable_paramGap i).comp hm

/-- The single-time radial equation and order test is jointly Borel in
the entire signed word and the experiment code. -/
theorem measurable_paramCodeAt {N : ℕ} (q μ : ℝ) {T : ParamWord N × RadialExperimentCode → ℝ≥0} (hT : Measurable T) :
    Measurable (fun p => codeAt q μ (paramWord N p.1) p.2 (T p)) := by
  let g := paramExperimentGap (N := N)
  have hg (i : Fin N) : Measurable (fun p : (ParamWord N × RadialExperimentCode) × ℝ≥0 => g i p.1 p.2) := measurable_paramExperimentGap i
  have hgT (i : Fin N) := (hg i).comp (measurable_id.prodMk hT)
  have hV (i : Fin N) : Measurable (fun p : ParamWord N × RadialExperimentCode => (decodeRadial p.2.2).V i.val (T p)) := (measurable_decodeRadial_V i.val).comp (measurable_snd.snd.prodMk hT)
  have hW : Measurable (fun p : ParamWord N × RadialExperimentCode => (decodeRadial p.2.2).W (T p)) := measurable_decodeRadial_W.comp (measurable_snd.snd.prodMk hT)
  have hB : Measurable (fun p : ParamWord N × RadialExperimentCode => decodeAngle p.2.1 (T p)) := measurable_decodeAngle_eval.comp (measurable_snd.fst.prodMk hT)
  have hi (i : Fin N) := measurable_cotInt_at (g := g i) (hg i) hT
  have hNo (i : Fin N) := measurable_noCollisionTime_at (g := g i) (hg i) hT
  have hPar (i : Fin N) : Measurable (fun p : ParamWord N × RadialExperimentCode => p.1.2 i) := (measurable_pi_apply i).comp measurable_fst.snd
  let Q (p : ParamWord N × RadialExperimentCode) :=
    (Monotone fun i : Fin N => g i p (T p)) ∧ (∀ i,g i p (T p)∈Icc 0 (2*π)) ∧
    (∀ i,noCollisionTime (g i p) (T p) ∧ (decodeRadial p.2.2).V i.val (T p)=(p.1.2 i).1+cotInt (g i p) (T p)) ∧
    (decodeRadial p.2.2).W (T p)=p.1.1+Real.sqrt q*decodeAngle p.2.1 (T p)+q*μ*T p-
      (∑ i : Fin N,(p.1.2 i).2.1*cotInt (g i p) (T p))/2
  have hEq (p : ParamWord N × RadialExperimentCode) : codeAt q μ (paramWord N p.1) p.2 (T p) ↔ Q p := by
    let E := paramLabel p.1
    have hgap (i : Fin N) : (decodeRadial p.2.2).gap (paramWord N p.1) (E i)=g i p := funext fun t => paramGap_eq i p.1 p.2.2 t
    have hOrd : ((decodeRadial p.2.2).atCut (paramWord N p.1) (T p)).ordered ↔
        (Monotone fun i : Fin N => g i p (T p)) ∧ ∀ i,g i p (T p)∈Icc 0 (2*π) := by
      rw [ordered_cut_iff]
      constructor
      · rintro ⟨hm,hbound⟩
        refine ⟨fun i j hij => ?_,fun i => ?_⟩
        · have hh : E i ≤ E j := hij
          simpa only [hgap] using hm hh
        · simpa only [hgap] using hbound (E i)
      · rintro ⟨hm,hbound⟩
        refine ⟨?_,?_⟩
        · intro i j hij
          obtain ⟨i',rfl⟩ := E.surjective i
          obtain ⟨j',rfl⟩ := E.surjective j
          simpa only [hgap] using hm (show i' ≤ j' from hij)
        · intro i
          obtain ⟨i',rfl⟩ := E.surjective i
          simpa only [hgap] using hbound i'
    simp only [codeAt,Q]
    rw [hOrd,← Equiv.sum_comp E]
    simp only [Function.comp_apply,hgap,paramLabel_ρ]
    constructor
    · rintro ⟨ho,heq,hw⟩
      refine ⟨ho.1,ho.2,fun i => ?_,?_⟩
      · simpa only [E,paramLabel_val,paramLabel_v,hgap] using heq (E i)
      · simpa only [E,paramLabel_ρ,hgap,paramWord_w] using hw
    · rintro ⟨ho,hb,heq,hw⟩
      refine ⟨⟨ho,hb⟩,fun i => ?_,?_⟩
      · obtain ⟨j,rfl⟩ := E.surjective i
        simpa only [E,paramLabel_val,paramLabel_v,hgap] using heq j
      · simpa only [E,paramLabel_ρ,hgap,paramWord_w] using hw
  have hmOrd : Measurable (fun p : ParamWord N × RadialExperimentCode => Monotone fun i : Fin N => g i p (T p)) :=
    Measurable.forall fun i => Measurable.forall fun j => measurable_const.imp (measurableSet_setOfPred.1 (measurableSet_le (hgT i) (hgT j)))
  have hm : Measurable Q := by
    exact hmOrd.and ((Measurable.forall fun i => measurableSet_setOfPred.1 (hgT i measurableSet_Icc)).and
      ((Measurable.forall fun i => (hNo i).and (measurableSet_setOfPred.1 (measurableSet_eq_fun (hV i) ((hPar i).fst.add (hi i))))).and
        (measurableSet_setOfPred.1 (measurableSet_eq_fun hW
          (((measurable_fst.fst.add (measurable_const.mul hB)).add (measurable_const.mul (measurable_coe_nnreal_real.comp hT))).sub
            ((Finset.measurable_sum _ fun i _ => (hPar i).snd.fst.mul (hi i)).div_const 2))))))
  have he := funext fun p => propext (hEq p)
  rw [he]
  exact hm

end IGBlueprint.Lib.N21_1Pair
