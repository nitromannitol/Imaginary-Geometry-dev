import IGBlueprint.Lib.N3_2FreeLaw

/-! Existence and identification of the chosen right-hand draw. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace IGBlueprint.Lib.N3_2
open IGBlueprint YuWays

theorem right_holder {k a b : ℝ} (hk : ordinary k) (hb : -2 < b)
    {C : Curve} (ha : Disjoint C.realTrace Side.right.ray) (hc : C.Simple) (hc' : halfChord C)
    {p : Pocket} (hp : N9_8.ispec C 1 p) :
    HolderLaw k (tildeWord (Word.adjacent a (b+2)) b) .right b C
      (inChart p.chart (adjLaw k b 0)) := by
  have hs : p.side = .right :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by norm_num [Side.sign])
  haveI : IsProbabilityMeasure (adjLaw k b 0) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  haveI : IsProbabilityMeasure (inChart p.chart (adjLaw k b 0)) := by unfold inChart;infer_instance
  refine ⟨inferInstance,free_pasted_ae ha hc hc' hp.1 hs hk hb (by norm_num),?_,?_⟩
  · intro q hq ht
    refine ⟨Word.adjacent b 0,⟨ordered_adj _ _,?_,?_⟩,?_⟩
    · intro r hr
      rw [ht,cum_adjacent_side _ _ _ hr]
      rfl
    · intro x hx
      unfold Pocket.read
      rw [ht,cum_adjacent_side _ _ _ (abs_nonneg _),cum_add_root _ _ _ (abs_nonneg _),
        cum_adjacent_side _ _ _ (abs_nonneg _)]
      change (0 : ℝ) = -b-2+(b+2)
      ring
    · rw [free_chart_law ha hc hc' hp.1 hs hk.1 hq ht]
      exact free_branch_law ha hc hc' hq ht hk hb (by norm_num)
  · intro n q hq hi
    haveI : Subsingleton (Fin n) :=
      ⟨fun i j => hi (free_domain ha (hq i).1 (hq i).2 (hq j).1 (hq j).2)⟩
    exact iIndepFun.of_subsingleton

theorem right_holderDraw {k a b : ℝ} (hk : ordinary k) (hb : -2 < b)
    {C : Curve} (ha : Disjoint C.realTrace Side.right.ray) (hc : C.Simple) (hc' : halfChord C)
    {p : Pocket} (hp : N9_8.ispec C 1 p) :
    holderDraw k (tildeWord (Word.adjacent a (b+2)) b) .right b C =
      inChart p.chart (adjLaw k b 0) :=
  right_draw hk.1 hc hc' ha hp
    (Classical.epsilon_spec ⟨_,right_holder (a := a) hk hb ha hc hc' hp⟩)

end IGBlueprint.Lib.N3_2
