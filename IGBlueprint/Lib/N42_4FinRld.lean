import IGBlueprint.Lib.N42_4FinRlc
import IGBlueprint.Lib.N42_4FinChd

/-!
# Node 42.4: the run in a gap and the run from the wall of the chord

`gap_rb`: for a field with the heights of a gap, the run of a plan and the run of the lowered plan in the field raised by `π χ`,
with the outward data of the critical pair, almost surely have the same states.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW)

variable {k K : ℝ} {u : BoundaryPlan}

theorem word_two {b : Steps} {A B : ℝ} (hA : ∀ x < 0, b.value x = A) (hB : ∀ x > 0, b.value x = B) :
    b.word k 0 0 = Word.adjacent (-A / lam k - 1) (B / lam k - 1) := by
  have h1 := N16_1Fin.flowWord_two (κ := k) (θ := 0) (J := b.changes) hA hB
  rw [zero_mul, add_zero, add_zero] at h1
  exact h1

/-- The turned words of a single wall. -/
theorem two_turn (A B θ : ℝ) :
    TieW (turnW k (Word.adjacent (-A / lam k - 1) (B / lam k - 1)) θ) ∧
      turnW k (Word.adjacent (-(A + π * chi k) / lam k - 1) ((B + π * chi k) / lam k - 1)) (θ - π) =
        Gw (cw k) (turnW k (Word.adjacent (-A / lam k - 1) (B / lam k - 1)) θ) := by
  refine ⟨⟨⟨[], 0, _, _, rfl⟩, ⟨[], 0, _, _, rfl⟩⟩, ?_⟩
  have e : ∀ c α β : ℝ, Gm c [((0 : ℝ), α), (0, β)] = [(0, α + c), (0, β - c)] := fun c α β => gm_tie [] 0 α β
  show Word.mk _ _ = Word.mk (Gm _ [_, _]) (Gm _ [_, _])
  rw [e, e]
  unfold cw
  congr 1
  · refine congrArg₂ (fun x y : ℝ => [((0 : ℝ), x), (0, y)]) ?_ ?_ <;> ring
  · refine congrArg₂ (fun x y : ℝ => [((0 : ℝ), x), (0, y)]) ?_ ?_ <;> ring

theorem gap_zero (hK : 4 < K) (g : HField) : Rb (dual K) (Outward.atStage (dual K) (gapHeights (dual K)) u g 0)
    (Outward.atStage (dual K) ((criticalPair K).outerSteps K) (lower u) (shift g (π * chi (dual K))) 0) := by
  set k := dual K
  have h1 : ∀ x < 0, (gapHeights k).value x = lp k - π * chi k := fun x hx => by
    show (if x < 0 then lp k else -lp k) - π * chi k = _
    rw [ite_eq_left hx]
  have h2 : ∀ x > 0, (gapHeights k).value x = -lp k - π * chi k := fun x hx => by
    show (if x < 0 then lp k else -lp k) - π * chi k = _
    rw [ite_eq_right (not_lt.2 (le_of_lt hx))]
  have w1 := word_two (k := k) h1 h2
  have w2 := word_two (k := k) (b := (criticalPair K).outerSteps K) (fun x hx => by rw [outer_crit hK hx.ne, h1 x hx])
    (fun x hx => by rw [outer_crit hK (ne_of_gt hx), h2 x hx])
  have h3 := fun θ => two_turn (k := k) (lp k - π * chi k) (-lp k - π * chi k) θ
  refine ⟨rfl, rfl, rfl, fun _ => ?_, fun θ => ?_, fun θ => ?_, rfl, rfl⟩
  · show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) (shift g (π * chi k)) =
      shift (pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) g) (π * chi k)
    rw [N42_1Fin.pullAdd_zero, N42_1Fin.pullAdd_zero]
  · show TieW (turnW k ((gapHeights k).word k 0 0) (θ - 0))
    rw [w1, sub_zero]; exact (h3 θ).1
  · show turnW k (((criticalPair K).outerSteps K).word k 0 0) (θ - π - 0) = Gw (cw k) (turnW k ((gapHeights k).word k 0 0) (θ - 0))
    rw [w1, w2, sub_zero, sub_zero]; exact (h3 θ).2

/-- **The two runs have the same states.** -/
theorem gap_rb (hK : 4 < K) (hu : u.valid) (ha : (gapHeights (dual K)).permits (dual K) u) :
    ∀ᵐ g ∂(gapHeights (dual K)).law, ∀ n, (∀ m < n, Goes (dual K) u (Outward.atStage (dual K) (gapHeights (dual K)) u g m)) →
      Rb (dual K) (Outward.atStage (dual K) (gapHeights (dual K)) u g n)
        (Outward.atStage (dual K) ((criticalPair K).outerSteps K) (lower u) (shift g (π * chi (dual K))) n) :=
  ae_rb (N42_3Fin.hK_dual hK) (N40_4Fin.heights_valid _) hu ha fun g => gap_zero hK g

end IGBlueprint.Lib.N42_4Fin
