import IGBlueprint.Lib.N78_MwdTxt
import IGBlueprint.Lib.N78_MwdTal

/-!
# Node 78.1, `TwinStep`: the observation and `Base` of the path which is drawn again

`Twin`: the held paths are the same, the moving paths have the same tail from times on which are before the arrival, the new past is in the region, and the
lenses of the seeds are the same. Then the auxiliaries, the lines and the observation are the same (`Twin.obs`), and `Base` holds for the second pair
(`Twin.base`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mwd
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

theorem pr_proper {x : DirectedPair} (h1 : x.1 ∈ properCurves) (h2 : x.2 ∈ properCurves) (i : Bool) : pr x i ∈ properCurves := by
  cases i
  · exact h1
  · exact h2

theorem pr_union (x : DirectedPair) (j : Bool) : x.1.trace ∪ x.2.trace = (pr x j).trace ∪ (pr x (!j)).trace := by
  cases j
  · rfl
  · exact union_comm _ _

section Lens

variable {e : Exp} {x y : DirectedPair} {i : Bool} (h : ∀ l : Lens, lensProp e y i l ↔ lensProp e x i l)
include h

theorem lensProp_eq : lensProp e y i = lensProp e x i := funext fun l => propext (h l)

theorem lensOf_eq : lensOf e y i = lensOf e x i := by unfold lensOf; rw [lensProp_eq h]

theorem chartSeed_eq : chartSeed e y i = chartSeed e x i := by unfold chartSeed; rw [lensOf_eq h]

theorem auxLaw_eq (p : PairParameters) : auxLaw p e y i = auxLaw p e x i := by
  unfold auxLaw flowRayLaw
  rw [chartSeed_eq h, lensProp_eq h]

theorem aux_eq (γ : Ray × Ray) : aux e y γ i = aux e x γ i := by
  unfold aux auxPath
  rw [chartSeed_eq h, lensOf_eq h]

theorem landsAt_eq : landsAt e y i = landsAt e x i := by
  funext γ t
  unfold landsAt
  rw [chartSeed_eq h]

end Lens

structure Twin (e : Exp) (δ : Decor) (j : Bool) (x y : DirectedPair) (γ : Ray × Ray) (σ σ' : ℝ) : Prop where
  base : Base e x γ
  first : y.1 ∈ properCurves
  second : y.2 ∈ properCurves
  lifts : orderedLifts (liftA y) (liftB y) y
  held : pr y j = pr x j
  before : σ ∈ Ico 0 (arrive e x γ (!j))
  after : σ' ∈ I
  tail : (pr y (!j)).part σ' 1 = (pr x (!j)).part σ 1
  past : (pr y (!j)).run '' Icc 0 σ' ⊆ (obs e δ x γ).region
  lens : ∀ (i : Bool) (l : Lens), lensProp e y i l ↔ lensProp e x i l

namespace Twin

variable {e : Exp} {δ : Decor} {j : Bool} {x y : DirectedPair} {γ : Ray × Ray} {σ σ' : ℝ} (T : Twin e δ j x y γ σ σ')
include T

theorem aux (i : Bool) : aux e y γ i = E3.aux e x γ i := aux_eq (T.lens i) γ

omit T in
/-- The region of the observation has no point of the lines. -/
theorem off {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} {z : Sph} (hz : z ∈ (obs e δ x γ).region) (i : Bool) : z ∉ (line e x γ i).trace := fun h => by
  have h1 := connectedComponentIn_subset _ _ hz
  cases i
  · exact h1 (Or.inl h)
  · exact h1 (Or.inr h)

/-- Arrival of a path of `x`: the point, its time, its line. -/
theorem arr (i : Bool) : arrive e x γ i ∈ I ∧ (pr x i).run (arrive e x γ i) = (E3.aux e x γ i).finish ∧
    (line e x γ i).trace = (E3.aux e x γ i).trace ∪ (pr x i).run '' Icc (arrive e x γ i) 1 ∧ (E3.aux e x γ i).finish ≠ pole := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := T.base
  obtain ⟨-, -, ⟨t, -, ht⟩, -, -, -, -, b8, -⟩ := h7 i
  obtain ⟨h1, h2, -⟩ := firstTime_spec b8
  refine ⟨h1, h2, ?_, by rw [ht]; exact OnePoint.coe_ne_infty _⟩
  have h1' : arrive e x γ i ∈ I := h1
  unfold line
  rw [N42_1JoinGeometry.trace_join, N47_3Fin.trace_part _ h1'.1 h1'.2 le_rfl]
  rw [N1_1J.part_start]; exact h2.symm

theorem finish_line (i : Bool) : (E3.aux e x γ i).finish ∈ (line e x γ i).trace := by
  rw [(T.arr i).2.2.1]; exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem pole_line (i : Bool) : pole ∈ (line e x γ i).trace := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := T.base
  obtain ⟨-, -, -, -, -, -, -, -, -, b10, -⟩ := h7 i
  rw [← b10]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem inside (i : Bool) {t : ℝ} (ht : t ∈ Ico 0 (arrive e x γ i)) : (pr x i).run t ∈ (obs e δ x γ).region := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := T.base
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b12, -⟩ := h7 i
  exact b12 ⟨t, ht, rfl⟩

theorem fst : (E3.aux e x γ (!j)).finish ∈ (pr y (!j)).trace ∧ σ' < arrive e y γ (!j) ∧
    (pr y (!j)).part (arrive e y γ (!j)) 1 = (pr x (!j)).part (arrive e x γ (!j)) 1 ∧
      (pr y (!j)).part σ' (arrive e y γ (!j)) = (pr x (!j)).part σ (arrive e x γ (!j)) := by
  obtain ⟨h1, h2, -⟩ := T.arr (!j)
  have hy := pr_proper T.first T.second (!j)
  have hne : (pr y (!j)).start ≠ (pr y (!j)).finish := by rw [hy.1, hy.2.1]; exact OnePoint.coe_ne_infty _
  have hoff : (E3.aux e x γ (!j)).finish ∉ (obs e δ x γ).region := fun h => off h _ (T.finish_line _)
  obtain ⟨a1, -, a3, a4, a5⟩ := first_tail (M := pr x (!j)) (M' := pr y (!j)) (p := (E3.aux e x γ (!j)).finish)
    ⟨T.before.1, T.before.2.le.trans h1.2⟩ T.after T.tail hne ⟨_, h1, h2⟩
    (by rintro ⟨t, ht, et⟩; exact hoff (et ▸ T.inside _ ⟨ht.1, ht.2.trans_lt T.before.2⟩))
    (fun h => hoff (T.past h))
  have e1 : arrive e y γ (!j) = (pr y (!j)).firstTime {(E3.aux e x γ (!j)).finish} := by unfold arrive; rw [T.aux]
  rw [e1]
  exact ⟨a1, a3, a4, a5⟩

theorem arrive_held : arrive e y γ j = arrive e x γ j := by unfold arrive; rw [T.aux, T.held]

theorem line (i : Bool) : line e y γ i = E3.line e x γ i := by
  unfold E3.line
  rw [T.aux]
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · rw [T.arrive_held, T.held]
  · rw [T.fst.2.2.1]

/-- **The observation is the same.** -/
theorem obs : obs e δ y γ = E3.obs e δ x γ := by
  unfold E3.obs
  rw [T.line, T.line]

theorem arr_y : arrive e y γ (!j) ∈ I ∧ (pr y (!j)).run (arrive e y γ (!j)) = (E3.aux e x γ (!j)).finish ∧
    ∀ t ∈ I, (pr y (!j)).run t = (E3.aux e x γ (!j)).finish → arrive e y γ (!j) ≤ t := by
  have h := firstTime_spec T.fst.1
  have e1 : arrive e y γ (!j) = (pr y (!j)).firstTime {(E3.aux e x γ (!j)).finish} := by unfold arrive; rw [T.aux]
  rw [e1]; exact h

/-- The moving path of `y` is in the region before its arrival. -/
theorem inside_y {t : ℝ} (ht : t ∈ Ico 0 (arrive e y γ (!j))) : (pr y (!j)).run t ∈ (E3.obs e δ x γ).region := by
  rcases le_or_gt t σ' with h | h
  · exact T.past ⟨t, ⟨ht.1, h⟩, rfl⟩
  obtain ⟨-, h2, -, h4⟩ := T.fst
  obtain ⟨g1, g2, g3⟩ := T.arr_y
  have h5 : (pr y (!j)).run t ∈ ((pr y (!j)).part σ' (arrive e y γ (!j))).trace := by
    rw [N47_3Fin.trace_part _ T.after.1 h2.le g1.2]; exact ⟨t, ⟨h.le, ht.2.le⟩, rfl⟩
  rw [h4, N47_3Fin.trace_part _ T.before.1 T.before.2.le (T.arr _).1.2] at h5
  obtain ⟨s, hs, es⟩ := h5
  rw [← es]
  refine T.inside _ ⟨T.before.1.trans hs.1, hs.2.lt_of_ne fun e0 => ?_⟩
  rw [e0, (T.arr _).2.1] at es
  exact absurd (g3 t ⟨ht.1, ht.2.le.trans g1.2⟩ es.symm) (not_le.2 ht.2)

theorem inside_all (i : Bool) : (pr y i).run '' Ico 0 (arrive e y γ i) ⊆ (E3.obs e δ x γ).region := by
  rintro _ ⟨t, ht, rfl⟩
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · rw [T.held]; rw [T.arrive_held] at ht; exact T.inside _ ht
  · exact T.inside_y ht

/-- A point of a path of `y` off the region is on that path of `x`. -/
theorem trace_y (i : Bool) : (pr y i).trace ⊆ (E3.obs e δ x γ).region ∪ (pr x i).trace := by
  rintro _ ⟨t, ht, rfl⟩
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · rw [T.held]; exact Or.inr ⟨t, ht, rfl⟩
  rcases lt_or_ge t (arrive e y γ (!j)) with h | h
  · exact Or.inl (T.inside_y ⟨ht.1, h⟩)
  · have h5 : (pr y (!j)).run t ∈ ((pr y (!j)).part (arrive e y γ (!j)) 1).trace := by
      rw [N47_3Fin.trace_part _ T.arr_y.1.1 T.arr_y.1.2 le_rfl]; exact ⟨t, ⟨h, ht.2⟩, rfl⟩
    rw [T.fst.2.2.1, N47_3Fin.trace_part _ (T.arr _).1.1 (T.arr _).1.2 le_rfl] at h5
    obtain ⟨s, hs, es⟩ := h5
    exact Or.inr ⟨s, ⟨(T.arr _).1.1.trans hs.1, hs.2⟩, es⟩

/-- A time of a path of `y` off the region has a time of that path of `x` with the same rest. -/
theorem rest (i : Bool) {t : ℝ} (ht : t ∈ I) (h : (pr y i).run t ∉ (E3.obs e δ x γ).region) :
    ∃ s ∈ I, (pr x i).run s = (pr y i).run t ∧ (pr x i).part s 1 = (pr y i).part t 1 := by
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · exact ⟨t, ht, by rw [T.held], by rw [T.held]⟩
  have h1 : σ' ≤ t := not_lt.1 fun hlt => h (T.past ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩)
  have hσ : σ ∈ I := ⟨T.before.1, T.before.2.le.trans (T.arr _).1.2⟩
  have hn : (pr x (!j)).run σ ≠ (pr x (!j)).run 1 := fun e0 => by
    have h2 := T.inside (!j) T.before
    rw [e0, show (pr x (!j)).run 1 = pole from (pr_proper T.base.1 T.base.2.1 (!j)).2.1] at h2
    exact off h2 true (T.pole_line _)
  obtain ⟨s, hs, a1, -, a3⟩ := tail_time hσ T.after T.tail hn ⟨h1, ht.2⟩
  exact ⟨s, ⟨hσ.1.trans hs.1, hs.2⟩, a1, a3⟩

/-- **`Base` for the second pair.** -/
theorem base_y : Base e y γ := by
  obtain ⟨-, -, -, a4, a5, a6, a7, a8⟩ := T.base
  have hU : connectedComponentIn (((E3.line e x γ false).trace ∪ (E3.line e x γ true).trace)ᶜ) (pt 0) = (E3.obs e δ x γ).region := rfl
  unfold Base
  simp only [T.line, T.aux]
  refine ⟨T.first, T.second, T.lifts, a4, a5, a6, fun i => ?_, ?_⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := a7 i
    have hf : (E3.aux e x γ i).finish ∈ (pr y i).trace := by
      rcases Bool.eq_or_eq_not i j with rfl | rfl
      · rw [T.held]; exact b8
      · exact T.fst.1
    refine ⟨?_, ?_, ?_, b4, b5, b6, b7, hf, ?_, b10, b11, T.inside_all i, b13, ?_, b15⟩
    · rw [lensProp_eq (T.lens i)]; exact b1
    · rw [lensOf_eq (T.lens i)]; exact b2
    · rw [landsAt_eq (T.lens i), lensOf_eq (T.lens i)]; exact b3
    · refine disjoint_left.2 fun z hz hz' => ?_
      have hoff : z ∉ (E3.obs e δ x γ).region := fun h => off h i (by rw [(T.arr i).2.2.1]; exact Or.inl hz.1)
      refine disjoint_left.1 b9 hz ?_
      rcases hz' with h | h
      · exact Or.inl ((T.trace_y false h).resolve_left hoff)
      · exact Or.inr ((T.trace_y true h).resolve_left hoff)
    · intro τ hτ hrun i'
      have hoff : (pr y i).run τ ∉ (E3.obs e δ x γ).region := fun h => off h i (by
        obtain ⟨v, hv, ev⟩ := hrun
        rw [← ev]
        exact ⟨v, ⟨(b15.1 (Ioo_subset_Icc_self hv)).1.le, (b15.1 (Ioo_subset_Icc_self hv)).2.le⟩, rfl⟩)
      obtain ⟨s, hs, es, ps⟩ := T.rest i hτ hoff
      rw [← ps]
      exact b14 s hs (by rw [es]; exact hrun) i'
  · intro i t ht
    rw [landsAt_eq (T.lens i)] at ht
    rw [chartSeed_eq (T.lens i)]
    exact a8 i t ht

end Twin

end IGBlueprint.Lib.N78_Mwd
