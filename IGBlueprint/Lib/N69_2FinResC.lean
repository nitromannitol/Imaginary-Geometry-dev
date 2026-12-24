import IGBlueprint.Lib.N69_2FinResB
import IGBlueprint.Lib.N59_1FinTrkSpl
import IGBlueprint.Lib.N62_3FinWlk

/-!
# Node 69.2: the first step of the walk with the angle `0`

`step_ready`: if the word is ready, the first step is the path of the strand. `step_line`: if it is not ready because of the right side, the first step runs along
the positive ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Tested path_seg wtime_pos)

variable {k : ℝ} {b : Steps} {f : HField} {C : Set Sample}

/-- The letter of the test. -/
abbrev lt0 : BoundaryTurn := foreverTurn 0 .right

theorem ini_turn : (Outward.initial k b f).state.turn k lt0.θ = turnW k (b.word k 0 0) 0 := by
  rw [turn_eq]; show turnW k _ ((0:ℝ) - 0) = _; rw [sub_zero]; rfl

theorem ini_not : ¬ (Outward.initial k b f).ended [lt0] := by
  rintro (h3 | h3)
  · exact Bool.noConfusion (show false = true from h3)
  · exact absurd (show 1 ≤ 0 from h3) (by norm_num)

theorem trans_id : translate ((0:ℝ):ℂ) = id := by
  funext q
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + ((0:ℝ):ℂ)) = pt z; rw [Complex.ofReal_zero, add_zero]

theorem ini_strand : (Outward.initial k b f).state.strand k lt0.θ = sampleStage (k, turnW k (b.word k 0 0) 0, f) := by
  unfold SwitchState.strand
  rw [ini_turn]
  congr 3
  show shift (pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) f) (0 * chi k) = f
  rw [pullAdd_zero, zero_mul]
  exact N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring

/-- **The first step of a ready word.** -/
theorem step_ready (hr : (turnW k (b.word k 0 0) 0).ready)
    (hT : Tested k C (turnW k (b.word k 0 0) 0) (sampleStage (k, turnW k (b.word k 0 0) 0, f)) f) :
    (Outward.step k [lt0] (Outward.initial k b f)).state.past = (sampleStage (k, turnW k (b.word k 0 0) 0, f)).path := by
  set X := sampleStage (k, turnW k (b.word k 0 0) 0, f) with hX
  have h1 : (Outward.initial k b f).state.runs k lt0.θ := ⟨rfl, by rw [ini_turn]; exact hr⟩
  rw [step_flow ini_not rfl h1]
  have h2 : X.path.start = realPt 0 := by
    rw [N4_3Start.path_start hT.reg.gen]
  have key : (Curve.const (realPt 0)).join (X.path.map (translate ((0:ℝ):ℂ))) = X.path := by
    rw [trans_id, N1_1.map_id, ← h2]; exact N7_4Fin.const_join_all _
  have h3 : ftime (Outward.initial k b f) k lt0 = X.life := by
    unfold ftime; rw [ini_strand]; exact min_eq_right le_top
  rcases lt_or_eq_of_le (le_top : ftime (Outward.initial k b f) k lt0 ≤ ⊤) with ht | ht
  · rw [flow_fin ht]
    show (Curve.const (realPt 0)).join ((((Outward.initial k b f).state.strand k lt0.θ).segment (ftime (Outward.initial k b f) k lt0).toNNReal).map (translate ((0:ℝ):ℂ))) = _
    rw [ini_strand, h3, ← hX, ← path_seg hT.reg hT.life (h3 ▸ ht)]; exact key
  · rw [flow_top ht]
    show (Curve.const (realPt 0)).join ((((Outward.initial k b f).state.strand k lt0.θ).path).map (translate ((0:ℝ):ℂ))) = _
    rw [ini_strand]; exact key

/-- **The first step along the ray.** -/
theorem step_line (ho : (b.word k 0 0).ordered) (hl : -2 < (turnW k (b.word k 0 0) 0).cum .left 0) (hr : ¬ (turnW k (b.word k 0 0) 0).ready) :
    (turnW k (b.word k 0 0) 0).cum .right 0 ≤ -2 ∧ ((Outward.step k [lt0] (Outward.initial k b f)).state.past = alongRay .right ∨
      ∃ e : ℝ, 0 < e ∧ (Outward.step k [lt0] (Outward.initial k b f)).state.past = linePiece 0 e) := by
  have ho' := turnW_ordered (k := k) ho 0
  have h1 : (turnW k (b.word k 0 0) 0).cum .right 0 ≤ -2 := by
    by_contra h
    exact hr (ready_iff.2 ⟨ho', fun s => by cases s; exacts [hl, not_le.1 h]⟩)
  refine ⟨h1, ?_⟩
  have h2 : ¬ (Outward.initial k b f).state.runs k lt0.θ := fun h => hr (by have := h.2; rwa [ini_turn] at this)
  rw [step_walk ini_not rfl h2]
  have hs : wside (Outward.initial k b f) k lt0 = .right := by
    unfold wside Outward.forward
    rw [ini_turn]; exact ite_eq_left h1
  have key : ∀ D : Curve, D.start = realPt 0 → (Curve.const (realPt 0)).join (D.map (translate ((0:ℝ):ℂ))) = D := fun D hD => by
    rw [trans_id, N1_1.map_id, ← hD]; exact N7_4Fin.const_join_all _
  rcases lt_or_eq_of_le (le_top : wtime (Outward.initial k b f) k lt0 ≤ ⊤) with ht | ht
  · have h4 : 0 < wend (Outward.initial k b f) k lt0 := by
      unfold wend
      rw [hs]
      show 0 < (1:ℝ) * _
      rw [one_mul]
      exact ENNReal.toReal_pos (wtime_pos (c := Outward.initial k b f) (k := k) (θ := 0) (s := .right)).ne' ht.ne
    refine Or.inr ⟨wend (Outward.initial k b f) k lt0, h4, ?_⟩
    rw [walk_fin ht]
    exact key _ (N59_1Fin.line_simple h4.ne).2
  · refine Or.inl ?_
    rw [walk_top ht, hs]
    exact key _ ((N14_1.alongRay_start _).trans (by show pt 0 = pt ((0:ℝ):ℂ); rw [Complex.ofReal_zero]))

end IGBlueprint.Lib.N69_2Fin
