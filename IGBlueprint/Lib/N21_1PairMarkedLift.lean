import IGBlueprint.Lib.N21_1PairRadialMarkedState

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Read back every raw labelled angle from the marked two-gap state.
The two endpoint groups share their respective gaps, with each label's
original turn offset retained. -/
def markedLiftAngle (a : CircleWord) (n : ℕ) (v : MarkedPairState a.Idx) : ℝ :=
  if h : n < a.data.length then
    let i : a.Idx := ⟨n,h⟩
    if a.gap i=0 then v.2.2.1+v.2.1-a.offset i
    else if a.gap i=2*π then v.2.2.1+2*π-v.1-a.offset i
    else v.2.2.2 i-a.offset i
  else 0

theorem continuous_markedLiftAngle (a : CircleWord) (n : ℕ) : Continuous (markedLiftAngle a n) := by
  unfold markedLiftAngle
  by_cases hn : n < a.data.length
  · simp only [dif_pos hn]
    by_cases h₀ : a.gap ⟨n,hn⟩=0
    · simp only [h₀,if_true]; fun_prop
    · simp only [h₀,if_false]
      by_cases h₁ : a.gap ⟨n,hn⟩=2*π
      · simp only [h₁,if_true]; fun_prop
      · simp only [h₁,if_false]; fun_prop
  · simp only [dif_neg hn]; exact continuous_const

/-- A marked solution gives a complete continuous family of angular
paths. Its local equations will be used through an observing window
before continuation or threshold killing. -/
def radialMarkedLift (a : CircleWord) (V : ℝ≥0 → MarkedPairState a.Idx) : Radial :=
  ⟨fun t => (V t).2.2.1,fun n t => markedLiftAngle a n (V t),⊤⟩

theorem radialMarkedLift_gap (a : CircleWord) (V : ℝ≥0 → MarkedPairState a.Idx) (i : a.Idx) (t : ℝ≥0) :
    (radialMarkedLift a V).gap a i t=
      if a.gap i=0 then (V t).2.1 else if a.gap i=2*π then 2*π-(V t).1 else (V t).2.2.2 i-(V t).2.2.1 := by
  unfold Radial.gap radialMarkedLift markedLiftAngle
  simp only [dif_pos i.isLt]
  by_cases h₀ : a.gap i=0
  · simp only [h₀,if_true]; ring
  · simp only [h₀,if_false]
    by_cases h₁ : a.gap i=2*π
    · simp only [h₁,if_true]; ring
    · simp only [h₁,if_false]; ring

theorem radialMarkedLift_frozen (a : CircleWord) {V : ℝ≥0 → MarkedPairState a.Idx}
    (hV : Continuous V) : (radialMarkedLift a V).frozen a := by
  refine ⟨hV.snd.snd.fst,fun n => (continuous_markedLiftAngle a n).comp hV,fun n hn => ?_,?_⟩
  · funext t; simp [radialMarkedLift,markedLiftAngle,not_lt.2 hn]
  · intro t ht
    exact (ENNReal.coe_ne_top (top_unique ht)).elim

theorem radialMarkedLift_initial (a : CircleWord) {V : ℝ≥0 → MarkedPairState a.Idx}
    (hV : V 0=markedRadialStart a) :
    (radialMarkedLift a V).W 0=a.w ∧ ∀ i : a.Idx, (radialMarkedLift a V).V i.val 0=a.v i := by
  simp only [radialMarkedLift,hV,markedRadialStart]
  refine ⟨trivial,fun i => ?_⟩
  unfold markedLiftAngle
  simp only [dif_pos i.isLt]
  by_cases h₀ : a.gap i=0
  · simp only [h₀,if_true,add_zero]
    unfold CircleWord.gap at h₀; linarith
  · simp only [h₀,if_false]
    by_cases h₁ : a.gap i=2*π
    · simp only [h₁,if_true,sub_zero]
      unfold CircleWord.gap at h₁; linarith
    · simp [h₀,h₁]

/-- The marked-state reading of the lifted angles reproduces the
original marked path whenever the redundant endpoint coordinates are
zero. -/
theorem markedRadialState_lift (a : CircleWord) {i₀ i₁ : a.Idx}
    (hi₀ : a.gap i₀=0) (hi₁ : a.gap i₁=2*π)
    (V : ℝ≥0 → MarkedPairState a.Idx) (t : ℝ≥0)
    (hz : ∀ i : a.Idx, a.gap i=0 ∨ a.gap i=2*π → (V t).2.2.2 i=0) :
    markedRadialState a i₀ i₁ (radialMarkedLift a V) t=V t := by
  have hπ : (2*π:ℝ) ≠ 0 := by positivity
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
  · simp only [markedRadialState,radialMarkedLift_gap,hi₁,hπ,if_false,if_true]
    ring
  · simp only [markedRadialState,radialMarkedLift_gap,hi₀,if_true]
  · funext i
    change (if a.gap i=0 ∨ a.gap i=2*π then 0 else
      (radialMarkedLift a V).V i.val t+a.offset i)=(V t).2.2.2 i
    by_cases hi : a.gap i=0 ∨ a.gap i=2*π
    · simp only [hi,if_true,hz i hi]
    · simp only [hi,if_false,radialMarkedLift,markedLiftAngle,dif_pos i.isLt,(not_or.1 hi).1,(not_or.1 hi).2]
      simp

/-- The lifted continuous path is measurable in the frozen ambient
radial sigma field, retaining its exact continuous-path indicator. -/
theorem measurable_radialMarkedLift {Ω : Type} [MeasurableSpace Ω] (a : CircleWord)
    {V : ℝ≥0 → Ω → MarkedPairState a.Idx}
    (hm : ∀ t, Measurable (V t)) (hc : ∀ ω, Continuous (V · ω)) :
    Measurable (fun ω => radialMarkedLift a (V · ω)) := by
  apply measurable_comap_iff.2
  have he (ω : Ω) : decide (Continuous (radialMarkedLift a (V · ω)).W ∧
      ∀ i, Continuous ((radialMarkedLift a (V · ω)).V i))=true := by
    have hh := radialMarkedLift_frozen a (hc ω)
    exact decide_eq_true ⟨hh.1,hh.2.1⟩
  change Measurable (fun ω => ((radialMarkedLift a (V · ω)).W,
    (radialMarkedLift a (V · ω)).V,(radialMarkedLift a (V · ω)).life,
    decide (Continuous (radialMarkedLift a (V · ω)).W ∧ ∀ i, Continuous ((radialMarkedLift a (V · ω)).V i))))
  simp only [he]
  exact (Measurable.of_eval fun t => (hm t).snd.snd.fst).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun t => (continuous_markedLiftAngle a i).measurable.comp (hm t)).prodMk
      (measurable_const.prodMk measurable_const))

/-- The lifted history is adapted whenever the marked-state path is. -/
theorem adapted_radialMarkedLift {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} (a : CircleWord)
    {V : ℝ≥0 → Ω → MarkedPairState a.Idx} (hV : Adapted F V) :
    Adapted F (fun t ω => (radialMarkedLift a (V · ω)).past t) := by
  intro t
  letI : MeasurableSpace Ω := F t
  have hm (s : ℝ≥0) : Measurable (V (min t s)) := (hV _).mono (F.mono (min_le_left _ _)) le_rfl
  simp only [radialMarkedLift,Radial.past,ite_self]
  exact (Measurable.of_eval fun s => (hm s).snd.snd.fst).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun s =>
      (continuous_markedLiftAngle a i).measurable.comp (hm s)).prodMk measurable_const)

end IGBlueprint.Lib.N21_1Pair
