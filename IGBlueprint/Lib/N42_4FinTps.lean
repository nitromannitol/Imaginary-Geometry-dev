import IGBlueprint.Lib.N42_4FinCst
import IGBlueprint.Lib.N42_4FinAsm
import IGBlueprint.Lib.N42_3Fin
import IGBlueprint.Lib.N40_4FinWrd

/-!
# Node 42.4: the chord of a gap is exhausted by tips after constant times

`tips_dense`: node 42.3 in the field of a gap. The points of the chord are limits of tips of programs of constant times with first
angle `3` and rational strict angles.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_1Fin (Al tip cs)
open IGBlueprint.Lib.N42_3Fin (chord st Tips₁ ratT ratT_countable slit_step smallStep trace_sub countable_lists hK_dual)

variable {K : ℝ}

/-- The lowered rational strict angles. -/
def lowA : Set ℝ := (fun θ => θ - π) '' rationalAngles

theorem lowA_countable : lowA.Countable := countable_rational.image _

theorem lowA_sub : lowA ⊆ ordinaryAngles := by
  rintro _ ⟨θ, ⟨⟨h1, h2⟩, -⟩, rfl⟩
  show -(π / 2) < θ - π ∧ θ - π < π / 2
  constructor <;> linarith

theorem lowA_dense : ordinaryAngles ⊆ closure lowA := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨h1, h2⟩ : -(π / 2) < x ∧ x < π / 2 := hx
  have h3 : x + π < min (x + π + ε) (3 * π / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h3
  refine ⟨q - π, ⟨q, ⟨⟨by linarith, hq2.trans_le (min_le_right _ _)⟩, q, rfl⟩, rfl⟩, ?_⟩
  have h4 := hq2.trans_le (min_le_left _ _)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- The word of the wall of the chord at a lowered angle is the word of the gap. -/
theorem outer_word (hK : 4 < K) (θ : ℝ) :
    ((criticalPair K).outerSteps K).word (dual K) 0 (θ - π) = (gapHeights (dual K)).word (dual K) 0 θ := by
  set k := dual K
  have h1 : ∀ x < 0, (gapHeights k).value x = lp k - π * chi k := fun x hx => by
    show (if x < 0 then lp k else -lp k) - π * chi k = _
    rw [ite_eq_left hx]
  have h2 : ∀ x > 0, (gapHeights k).value x = -lp k - π * chi k := fun x hx => by
    show (if x < 0 then lp k else -lp k) - π * chi k = _
    rw [ite_eq_right (not_lt.2 (le_of_lt hx))]
  have w1 := N16_1Fin.flowWord_two (κ := k) (θ := θ) (J := (gapHeights k).changes) h1 h2
  have w2 := N16_1Fin.flowWord_two (κ := k) (θ := θ - π) (J := ((criticalPair K).outerSteps K).changes)
    (g := ((criticalPair K).outerSteps K).value) (fun x hx => by rw [outer_crit hK hx.ne, h1 x hx])
    (fun x hx => by rw [outer_crit hK (ne_of_gt hx), h2 x hx])
  refine w2.trans (Eq.trans ?_ w1.symm)
  have e1 : ∀ x : ℝ, x - π * chi k + π * chi k + (θ - π) * chi k = x - π * chi k + θ * chi k := fun x => by ring
  exact congrArg₂ Word.adjacent (congrArg (fun x : ℝ => -x / lam k - 1) (e1 _)) (congrArg (fun x : ℝ => x / lam k - 1) (e1 _))

/-- **The tips are dense on the chord.** -/
theorem tips_dense (hK : 4 < K) : ∀ᵐ g ∂(gapHeights (dual K)).law, (gchord K g).trace ⊆
    closure {z | ∃ m : List (ℝ × ℝ≥0), (∀ i ∈ m, i.1 ∈ rationalAngles ∧ i.2 ∈ ratT) ∧ (∀ i ∈ m.head?, i.1 = 3) ∧
      Al (dual K) (SwitchState.start (dual K) (gapHeights (dual K)) 0 g) (cs m) ∧
      z = tip ((SwitchState.start (dual K) (gapHeights (dual K)) 0 g).run (dual K) (cs m))} := by
  have hk := hK_dual hK
  have h3 : (3 : ℝ) ∈ rationalAngles := (offers_three (fun _ _ _ _ => none)).1
  have hφ : (3 : ℝ) - π ∈ lowA := ⟨3, h3, rfl⟩
  have hr : (((criticalPair K).outerSteps K).word (dual K) 0 (3 - π)).ready := by
    rw [outer_word hK]
    exact N5_2.ready_of_legal (N40_4Fin.gap_legal hk h3.1)
  have a1 : ∀ᵐ h ∂((criticalPair K).outerSteps K).law, ∀ s ∈ ratT, Al (dual K) (st K (criticalPair K) h) (cs [((3 : ℝ) - π, s)]) →
      ∀ u ∈ Ico (0 : ℝ) 1, Disjoint ((chord K (criticalPair K) h).run '' Icc 0 u)
        ((st K (criticalPair K) h).run (dual K) (cs [((3 : ℝ) - π, s)])).past.trace →
          (chord K (criticalPair K) h).run u ∈ closure (Tips₁ (dual K) lowA ratT (3 - π) (st K (criticalPair K) h)) :=
    (ae_ball_iff ratT_countable).2 fun s hs => slit_step K _ lowA _ s hK (crit_legal hK) lowA_countable lowA_sub lowA_dense hφ hs
  have a2 : ∀ᵐ h ∂((criticalPair K).outerSteps K).law, (chord K (criticalPair K) h).trace ⊆
      closure (Tips₁ (dual K) lowA ratT (3 - π) (st K (criticalPair K) h)) := by
    filter_upwards [a1, smallStep K _ _ hK (crit_legal hK) (lowA_sub hφ) hr] with h b1 b2
    refine trace_sub isClosed_closure fun u hu => ?_
    obtain ⟨s, hs, d1, d2⟩ := b2 u hu
    exact b1 s hs d1 u hu d2
  rw [← gap_law hK] at a2
  have a3 := ae_of_ae_map (meas_shift (π * chi (dual K))).aemeasurable a2
  have a4 : ∀ᵐ g ∂(gapHeights (dual K)).law, ∀ m ∈ {m : List (ℝ × ℝ≥0) | ∀ i ∈ m, i.1 ∈ rationalAngles ∧ i.2 ∈ ratT}, m ≠ [] →
      Al (dual K) (SwitchState.start (dual K) ((criticalPair K).outerSteps K) 0 (shift g (π * chi (dual K)))) (cs (lo m)) →
        Al (dual K) (SwitchState.start (dual K) (gapHeights (dual K)) 0 g) (cs m) ∧
        tip ((SwitchState.start (dual K) (gapHeights (dual K)) 0 g).run (dual K) (cs m)) =
          tip ((SwitchState.start (dual K) ((criticalPair K).outerSteps K) 0 (shift g (π * chi (dual K)))).run (dual K) (cs (lo m))) := by
    refine (ae_ball_iff (countable_lists countable_rational ratT_countable)).2 fun m hm => ?_
    by_cases hne : m = []
    · exact ae_of_all _ fun _ h => absurd hne h
    · exact (cst hK m hne fun i hi => (hm i hi).1.1).mono fun _ h _ => h
  filter_upwards [a3, a4] with g b1 b2
  refine b1.trans (closure_mono ?_)
  rintro z ⟨s, m, c1, c2, rfl⟩
  -- raise the angles
  let m' : List (ℝ × ℝ≥0) := ((3 : ℝ), s) :: m.map fun i => (i.1 + π, i.2)
  have e : lo m' = ((3 : ℝ) - π, s) :: m := by
    show (_, _) :: (m.map _).map _ = _
    rw [List.map_map]
    refine congrArg (List.cons _) ?_
    conv_rhs => rw [← List.map_id m]
    refine List.map_congr_left fun i _ => ?_
    show (i.1 + π - π, i.2) = i
    rw [add_sub_cancel_right]
  have hm' : ∀ i ∈ m', i.1 ∈ rationalAngles ∧ i.2 ∈ ratT := by
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨h3, (c1 _ (List.mem_cons_self ..)).2⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      obtain ⟨⟨θ, hθ, hθj⟩, h5⟩ := c1 j (List.mem_cons_of_mem _ hj)
      refine ⟨?_, h5⟩
      show j.1 + π ∈ _
      rw [← hθj]; show θ - π + π ∈ _; rw [sub_add_cancel]; exact hθ
  have h6 := b2 m' hm' (List.cons_ne_nil _ _)
  rw [e] at h6
  obtain ⟨h7, h8⟩ := h6 c2
  exact ⟨m', hm', fun i hi => by rw [← Option.some.inj hi], h7, h8.symm⟩

end IGBlueprint.Lib.N42_4Fin
