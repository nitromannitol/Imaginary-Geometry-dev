import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N8_1_WallCoords
import IGBlueprint.Lib.N8_1_WordMarks

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem PassWallMoving (k : ℝ) (s : Side) {u : Wall} {v : ℕ → Wall} (h : WallMoving u v) :
    PassMoving (passWord k s u) (fun n => passWord k s (v n)) := by
  have hv : ∀ n, (v n).valid := fun n => (h.2.1 n).1
  obtain ⟨hc, -⟩ := WallCoords h
  have hl : ∀ n, (v n).steps.length = u.steps.length := fun n => (hc n).1
  have hs0 : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
  have hmap : ∀ (l : Marks) (j : ℕ),
      ((l.map (fun x => (s.sign*x.1,x.2))).getD j (0,0)).1 = s.sign * (l.getD j (0,0)).1 := by
    intro l j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[j]? <;> simp
  have hpos : ∀ w : Wall, w.valid → ∀ (t : Side) (i : ℕ), pos (passWord k s w) t i =
      if t = s then (if i = 0 then 0 else s.sign * (w.steps.getD (i-1) (0,0)).1) else 0 := by
    intro w hw t i
    unfold pos
    rw [WordMarks k s hw]
    split_ifs with ht hi
    · subst hi; rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [List.getD_cons_succ, Nat.succ_sub_one, hmap]
    · cases i <;> simp
  have hz : ∀ n j, (u.steps.getD j (0,0)).1 = 0 ↔ ((v n).steps.getD j (0,0)).1 = 0 := by
    intro n j
    by_cases hj : j < u.steps.length
    · have hj' : j < (v n).steps.length := by rw [hl]; exact hj
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
      exact iff_of_false (h.1.2 ⟨j,hj⟩).ne' ((hv n).2 ⟨j,hj'⟩).ne'
    · rw [List.getD_eq_default _ _ (not_lt.1 hj),
        List.getD_eq_default _ _ (by rw [hl]; exact not_lt.1 hj)]
  refine ⟨fun n t => ?_, fun n t i => ?_, fun t i => ?_, fun t i j hne heq n => ?_⟩
  · rw [WordMarks k s (hv n), WordMarks k s h.1]
    split_ifs
    · simp only [List.map_cons, List.map_map, Function.comp_def]
      rw [(h.2.1 n).2.1]
      exact congrArg _ (h.2.1 n).2.2
    · rfl
  · rw [hpos u h.1, hpos (v n) (hv n)]
    split_ifs
    · exact Iff.rfl
    · rw [mul_eq_zero, mul_eq_zero, or_iff_right hs0, or_iff_right hs0]
      exact hz n _
    · exact Iff.rfl
  · simp only [fun n => hpos (v n) (hv n) t i, hpos u h.1]
    split_ifs
    · exact tendsto_const_nhds
    · exact (h.2.2 (i-1)).const_mul _
    · exact tendsto_const_nhds
  · rw [hpos u h.1] at hne
    rw [hpos u h.1, hpos u h.1] at heq
    rw [hpos (v n) (hv n), hpos (v n) (hv n)]
    by_cases ht : t = s
    swap
    · exact absurd (if_neg ht) hne
    simp only [if_pos ht] at hne heq ⊢
    by_cases hi : i = 0
    · exact absurd (if_pos hi) hne
    rw [if_neg hi] at hne heq
    by_cases hj : j = 0
    · rw [if_pos hj] at heq; exact absurd heq hne
    rw [if_neg hj] at heq
    have e := mul_left_cancel₀ hs0 heq
    have ha0 : (u.steps.getD (i-1) (0,0)).1 ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have hb0 : (u.steps.getD (j-1) (0,0)).1 ≠ 0 := by rw [← e]; exact ha0
    have hin : ∀ m : ℕ, (u.steps.getD m (0,0)).1 ≠ 0 → m < u.steps.length := by
      intro m hm
      by_contra hc'
      exact hm (by rw [List.getD_eq_default _ _ (not_lt.1 hc')])
    have hi' := hin _ ha0
    have hj' := hin _ hb0
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at e
    have hidx : (⟨i-1,hi'⟩ : u.Idx) = ⟨j-1,hj'⟩ := h.1.1.injective e
    have hij : i = j := by
      have := congrArg Fin.val hidx
      simp only at this
      omega
    rw [hij]

end IGBlueprint.Lib.N8_1StageAlign
