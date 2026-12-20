import IGBlueprint.Lib.N21_2Lift
import IGBlueprint.Lib.N21_1ParamWord

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real ENNReal Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

theorem reciprocal_ordered {w v ρ : ℝ} (h : w-v∈Icc 0 (2*π)) :
    (CircleWord.reciprocal w v ρ).ordered := by
  constructor
  · intro i j _
    have h : i=j := Fin.ext (by have hi:=i.isLt;have hj:=j.isLt;simp [CircleWord.reciprocal] at hi hj;omega)
    rw [h]
  · intro i
    have hi : i.val=0 := by have := i.isLt; simp [CircleWord.reciprocal] at this;omega
    have he : i=⟨0,by simp [CircleWord.reciprocal]⟩ := Fin.ext hi
    rw [he]
    simp [CircleWord.gap,CircleWord.v,CircleWord.offset,CircleWord.turns,CircleWord.reciprocal,List.get_eq_getElem]
    exact ⟨by linarith [h.2],by linarith [h.1]⟩

theorem initial_ordered {e : PlaneRay} {s : ℝ} (h : e.X s∈Icc 0 fullTurn) (ρ : ℝ) :
    (e.initial ρ s).ordered := by
  apply reciprocal_ordered
  simpa [PlaneRay.v,fullTurn] using h

theorem measurableSet_circleOrdered : MeasurableSet {a : CircleWord | a.ordered} := by
  have hm : Measurable (fun a : CircleWord=>decide a.ordered) := by
    apply measurable_word_of_fixedLength
    intro N
    let g (u : ParamWord N) (i : Fin N) : ℝ := (u.2 i).1+2*π*((u.2 i).2.2:ℝ)-u.1
    have hg (i : Fin N) : Measurable (fun u : ParamWord N=>g u i) := by
      have hm : Measurable (fun u : ParamWord N=>u.2 i) := (measurable_pi_apply i).comp measurable_snd
      exact (hm.fst.add (measurable_const.mul (measurable_from_top.comp hm.snd.snd))).sub measurable_fst
    have hset : MeasurableSet {u : ParamWord N | Monotone (g u) ∧ ∀ i,g u i∈Icc 0 (2*π)} := by
      have h1 : MeasurableSet {u : ParamWord N | Monotone (g u)} := by
        rw [show {u : ParamWord N | Monotone (g u)}=⋂ i : Fin N,⋂ j : Fin N,⋂ _ : i≤j,{u | g u i≤g u j} by ext u;simp [Monotone]]
        exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>measurableSet_le (hg i) (hg j)
      have h2 : MeasurableSet {u : ParamWord N | ∀ i,g u i∈Icc 0 (2*π)} := by
        rw [Set.setOf_forall]
        exact MeasurableSet.iInter fun i=>hg i measurableSet_Icc
      exact h1.inter h2
    have he : (fun a : CircleWord=>decide a.ordered) ∘ paramWord N =
        fun u : ParamWord N=> decide (Monotone (g u) ∧ ∀ i,g u i∈Icc 0 (2*π)) := by
      funext u
      have hc : (paramWord N u).ordered ↔ Monotone (g u) ∧ ∀ i,g u i∈Icc 0 (2*π) := by
        let e : (paramWord N u).Idx ≃o Fin N := Fin.castOrderIso (paramWord_length N u)
        have hgap (i : (paramWord N u).Idx) : (paramWord N u).gap i=g u (e i) := by
          have hh : (List.ofFn u.2).get i=u.2 (e i) := List.get_ofFn _ _
          change ((List.ofFn u.2).get i).1+2*π*((List.ofFn u.2).get i).2.2-u.1=g u (e i)
          rw [hh]
        constructor
        · intro h
          exact ⟨fun i j hij=>by simpa only [hgap,OrderIso.apply_symm_apply] using h.1 (e.symm.monotone hij),
            fun i=>by simpa only [hgap,OrderIso.apply_symm_apply] using h.2 (e.symm i)⟩
        · intro h
          exact ⟨fun i j hij=>by rw [hgap,hgap];exact h.1 (e.monotone hij),fun i=>by rw [hgap];exact h.2 _⟩
      simp only [Function.comp_apply,decide_eq_decide]
      exact hc
    rw [he]
    have H : (fun u : ParamWord N=>decide (Monotone (g u) ∧ ∀ i,g u i∈Icc 0 (2*π))) =
        fun u=>if u∈{u : ParamWord N | Monotone (g u) ∧ ∀ i,g u i∈Icc 0 (2*π)} then true else false := by
      funext u
      by_cases hu : Monotone (g u) ∧ ∀ i,g u i∈Icc 0 (2*π)
      · exact (decide_eq_true hu).trans (if_pos hu).symm
      · exact (decide_eq_false_iff_not.mpr hu).trans (if_neg hu).symm
    rw [H]
    exact Measurable.ite hset measurable_const measurable_const
  have he : {a : CircleWord | a.ordered}=(fun a : CircleWord=>decide a.ordered) ⁻¹' {true} := by ext a;simp
  rw [he]
  exact hm (measurableSet_singleton true)

/-- At a later plane cut the continuing disk word has precisely the
same lifted raw angles, up to the common normalization turn. -/
theorem inward_atCut (e : PlaneRay) (ρ s : ℝ) (T : ℝ≥0) :
    (e.inward s).atCut (e.initial ρ s) T =
      CircleWord.reciprocal ((e.inward s).W T) ((e.inward s).W T-e.X (s+T)) ρ := by
  unfold Radial.atCut PlaneRay.initial CircleWord.reciprocal
  congr

end IGBlueprint.Lib.N21_2
