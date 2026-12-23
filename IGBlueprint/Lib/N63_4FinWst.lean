import IGBlueprint.Lib.N63_4FinWrd
import IGBlueprint.Lib.N42_1FinTerm
import IGBlueprint.Lib.N7_3FinPiece
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.DefectA06Cut

/-!
# Node 63.4: the western attempt

`result_walk`: an illegal launch without a mark ahead runs along the whole ray. `westStep : WestStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_7Fin (Slit)

/-- A turn by the angle zero does not change the cumulatives. -/
theorem turn_cum {k : ℝ} (w : Word) (s : Side) (r : ℝ) : (turnW k w 0).cum s r = w.cum s r := by
  cases s
  · show (∑ i : Fin (w.left.length + 1), if |(((0, -((0:ℝ) * chi k/lam k)) :: w.left).get i).1| ≤ r then
        (((0, -((0:ℝ) * chi k/lam k)) :: w.left).get i).2 else 0) = ∑ i : Fin w.left.length, _
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, zero_mul, zero_div, neg_zero, ite_self, zero_add]
    rfl
  · show (∑ i : Fin (w.right.length + 1), if |(((0, ((0:ℝ) * chi k/lam k)) :: w.right).get i).1| ≤ r then
        (((0, ((0:ℝ) * chi k/lam k)) :: w.right).get i).2 else 0) = ∑ i : Fin w.right.length, _
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, zero_mul, zero_div, ite_self, zero_add]
    rfl

theorem turn_sites {k : ℝ} {w : Word} {s : Side} (h : w.sites s ∩ s.ray = ∅) (δ : ℝ) : (turnW k w δ).sites s ∩ s.ray = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨⟨b, hb⟩, hx⟩
  have h0 : x ≠ 0 := by
    rintro rfl
    have : (0:ℝ) < s.sign * 0 := hx
    simp at this
  have h1 : (x, b) ∈ w.atSide s := by
    cases s
    · rcases List.mem_cons.1 hb with h2 | h2
      · exact absurd (congrArg Prod.fst h2) h0
      · exact h2
    · rcases List.mem_cons.1 hb with h2 | h2
      · exact absurd (congrArg Prod.fst h2) h0
      · exact h2
  exact (h ▸ (⟨⟨b, h1⟩, hx⟩ : x ∈ w.sites s ∩ s.ray) : x ∈ (∅ : Set ℝ))

/-- **An illegal launch without a mark ahead runs along the whole ray.** -/
theorem result_walk {k : ℝ} {b : Steps} {h : HField} (h1 : (b.word k 0 0).cum .right 0 ≤ -2)
    (h2 : (b.word k 0 0).sites .right ∩ Side.right.ray = ∅) :
    (Outward.result k b [foreverTurn 0 .right] h).state.past.trace = insert pole (realPt '' Ici 0) := by
  set u : BoundaryPlan := [foreverTurn 0 .right] with hu
  set c := Outward.initial k b h with hc
  set i := foreverTurn 0 .right with hi
  have ht : c.state.turn k i.θ = turnW k (b.word k 0 0) 0 := by
    rw [turn_eq]; show turnW k _ ((0:ℝ) - 0) = _; rw [sub_zero]; rfl
  have hne : ¬ c.ended u := by
    rintro (h3 | h3)
    · exact Bool.noConfusion (show false = true from h3)
    · exact absurd (show 1 ≤ 0 from h3) (by norm_num)
  have hcum : (turnW k (b.word k 0 0) 0).cum .right 0 ≤ -2 := by rw [turn_cum]; exact h1
  have hr : ¬ c.state.runs k i.θ := fun h3 => by
    have h4 := (ready_iff.1 h3.2).2 .right
    rw [ht] at h4; linarith
  have hs : wside c k i = .right := by
    unfold wside Outward.forward
    rw [ht]; exact ite_eq_left hcum
  have hw : wtime c k i = ⊤ := by
    unfold wtime
    rw [hs, ht]
    unfold Outward.lengthToVertex
    rw [turn_sites h2, image_empty, sInf_empty]
    exact min_self _
  have h0 : ∀ h, Outward.atStage k b u h 0 = Outward.initial k b h := fun _ => rfl
  have hone : Outward.atStage k b u h 1 = c.goAlong k i := by
    rw [show (1:ℕ) = 0 + 1 from rfl, atStage_succ, h0]
    exact step_walk hne rfl hr
  rw [walk_top hw, hs] at hone
  have hend : (Outward.atStage k b u h 1).ended u := .inl (by rw [hone])
  have hcount : Outward.count k b u h = 1 := by
    refine le_antisymm (Nat.sInf_le hend) (Nat.one_le_iff_ne_zero.2 fun h3 => ?_)
    have h4 := Nat.sInf_mem (s := {n | (Outward.atStage k b u h n).ended u}) ⟨1, hend⟩
    rw [show sInf {n | (Outward.atStage k b u h n).ended u} = 0 from h3] at h4
    exact hne h4
  unfold Outward.result
  rw [hcount, hone]
  show ((Curve.const (realPt 0)).join ((alongRay .right).map (translate ((0:ℝ) : ℂ)))).trace = _
  have htr : translate ((0:ℝ):ℂ) = id := by
    funext q
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + ((0:ℝ):ℂ)) = pt z; rw [Complex.ofReal_zero, add_zero]
  rw [htr, N1_1.map_id, N7_3Fin.trace_join (by rw [N42_1Fin.finish_const, N14_1.alongRay_start]; rfl), N7_3Fin.alongRay_trace]
  have e : {x : ℝ | 0 ≤ Side.right.sign * x} = Ici 0 := by ext x; show 0 ≤ (1:ℝ) * x ↔ 0 ≤ x; rw [one_mul]
  rw [e, DefectA06.trace_const]
  refine union_eq_self_of_subset_left (singleton_subset_iff.2 (.inr ⟨0, mem_Ici.2 le_rfl, rfl⟩))

/-- **The western attempt runs along the western ray.** -/
theorem westStep : WestStep := by
  intro θ hθ g a hh S y hy
  obtain ⟨w1, w2, w3⟩ := west_word hθ hh S
  have hleg : ¬ ((arr θ g).singleWord .left).legal := fun h => absurd (h.2 .right 0 le_rfl) (not_lt.2 w2)
  set c := attempt N43_3Fin.flip N47_2Fin.jointGraph (arr θ g) .left with hc
  have htr : c.trace = insert pole (realPt '' Ici 0) := by
    rw [hc]; unfold attempt
    simp only [hleg, ↓reduceIte]
    exact result_walk w2 w3
  have hsub : c.trace ⊆ closure half := by
    rw [htr]
    rintro _ (rfl | ⟨x, -, rfl⟩)
    · exact N1_1.pole_mem_closure_half
    · exact N62_7Fin.Slit.realPt_closure x
  have hcont : ContinuousOn ((arr θ g).place .left) (closure half) :=
    S.contF.comp ((N30_2Trace.continuous_translate _).comp N3_2.continuous_mirror).continuousOn fun q hq =>
      N5_2L.translate_closure (Complex.ofReal_im _) (N3_2.mapsTo_mirror hq)
  show realPt y ∈ (c.map ((arr θ g).place .left)).trace
  rw [N19_2.trace_map_eq hsub hcont, htr]
  obtain ⟨v, hv, he⟩ := S.outL.surjOn hy
  have hv : v < (arr θ g).port .left := hv
  have hv' : v ∉ Icc ((arr θ g).port .left) ((arr θ g).port .right) := fun h => absurd h.1 (not_le.2 hv)
  refine ⟨realPt ((arr θ g).port .left - v), .inr ⟨_, mem_Ici.2 (by linarith), rfl⟩, ?_⟩
  show (arr θ g).stem.hydroChart (translate ((arr θ g).port .left : ℂ) (mirror (realPt ((arr θ g).port .left - v)))) = realPt y
  have e1 : translate ((arr θ g).port .left : ℂ) (mirror (realPt ((arr θ g).port .left - v))) = realPt v := by
    rw [N19_1Rep.mirror_pt]
    show pt (((-((arr θ g).port .left - v) : ℝ) : ℂ) + ((arr θ g).port .left : ℂ)) = pt (v : ℂ)
    congr 1; push_cast; ring
  have he : (value ((arr θ g).stem.hydroChart (realPt v))).re = y := he
  rw [e1, S.f_real, (S.out_real hv').2]
  rw [S.f_real] at he
  rw [show (N59_2Fin.hf (arr θ g).stem v).re = y from he]; rfl

end IGBlueprint.Lib.N63_4Fin
