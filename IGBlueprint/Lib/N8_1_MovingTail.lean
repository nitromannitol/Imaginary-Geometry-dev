import IGBlueprint.Lib.N8_1_ConnectSite
import IGBlueprint.Lib.N8_1_PassCases
import IGBlueprint.Lib.N42_1RootCode

/-!
# A tail of words moved by one convergent map moves without splitting (8.1, card 12).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N8_2PassPrem N7_3Base
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData N42_1RootCode

theorem moving_tail {w : Word} {v : ℕ → Word} {f : ℕ → ℝ → ℝ}
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 x))
    (h0 : ∀ᶠ n in atTop, f n 0 = 0)
    (he : ∀ᶠ n in atTop, ∀ d, (v n).atSide d =
      (w.atSide d).map (fun p => (f n p.1,p.2))) :
    ∃ N : ℕ, PassMoving w (fun n => v (n+N)) := by
  have hz : ∀ᶠ n in atTop, ∀ a ∈ w.breaks, (f n a = 0 ↔ a = 0) := by
    rw [Finset.eventually_all]
    intro a _
    by_cases ha : a = 0
    · filter_upwards [h0] with n hn
      rw [ha]; simp [hn]
    · filter_upwards [(ht a).eventually_ne ha] with n hn
      exact iff_of_false hn ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hz.and (h0.and he))
  have h := fun n => hN (n+N) (Nat.le_add_left N n)
  have hbr : ∀ d i, pos w d i ∈ w.breaks := by
    intro d i
    unfold pos
    by_cases hi : i < (w.atSide d).length
    · rw [List.getD_eq_getElem _ _ hi, Word.breaks, Finset.mem_insert, List.mem_toFinset,
        List.mem_map]
      refine Or.inr ⟨_, ?_, rfl⟩
      rw [List.mem_append]
      cases d
      · exact Or.inl (List.getElem_mem hi)
      · exact Or.inr (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
      exact Finset.mem_insert_self _ _
  have hpos : ∀ n d i, pos (v (n+N)) d i = f (n+N) (pos w d i) := by
    intro n d i
    unfold pos
    rw [(h n).2.2 d]
    by_cases hi : i < (w.atSide d).length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
      simp
    · rw [List.getD_eq_default _ _ (by simpa using not_lt.mp hi),
        List.getD_eq_default _ _ (not_lt.mp hi)]
      exact (h n).2.1.symm
  refine ⟨N, fun n d => ?_, fun n d i => ?_, fun d i => ?_, fun d i j _ hij n => ?_⟩
  · rw [(h n).2.2 d, List.map_map]
    rfl
  · rw [hpos]
    exact ((h n).1 _ (hbr d i)).symm
  · simp only [hpos]
    exact (ht (pos w d i)).comp (tendsto_add_atTop_nat N)
  · rw [hpos, hpos, hij]

end IGBlueprint.Lib.N8_1StageAlign
