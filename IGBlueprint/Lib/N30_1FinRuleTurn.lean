import IGBlueprint.Lib.N30_1FinRule

/-!
# Node 30.1: at most one crossing (`GoalTurn`)

Off the point of the only crossing a switch in the flattening of `y` would be another crossing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

/-- Without a crossing at `(t, s)` the path `x` does not switch in a flattening of `y`. -/
theorem noSwitch_of_not_xp {x y : ℝ → ℂ} {s t : ℝ} (hst : x s = y t) {f : Flattening}
    (hf : f.straight (pass y) t) (h : ¬ XP y x t s) : NoSwitch (fun u => (f.F (x u)).im) s := by
  have key : ∀ e : Side, ¬ f.switched e (pass x) s := fun e hs => h ⟨hst.symm, e, f, hf, hs⟩
  have hh : ∀ e u, f.height e (pass x) u = -e.sign * (f.F (x u)).im := fun _ _ => rfl
  have hl := key .left
  have hr := key .right
  simp only [Flattening.switched, hh, Side.sign, Side.opp, neg_neg, one_mul, neg_mul,
    Left.neg_pos_iff] at hl hr
  exact ⟨hl, hr⟩

theorem goalTurn : GoalTurn := by
  intro x y hy hX
  refine ⟨(fun q : ℝ × ℝ => x q.2) '' {q : ℝ × ℝ | XP y x q.1 q.2}, hX.finite.image _,
    fun s t hst hs => ?_⟩
  obtain ⟨f, hf⟩ := exists_flat (hy t)
  refine ⟨f.F, ⟨hf.2.1, ?_⟩, noSwitch_of_not_xp hst hf fun h => hs ⟨(t, s), h, rfl⟩⟩
  obtain ⟨N, hN, -, h0⟩ := hf.2.2
  filter_upwards [hN] with u hu using h0 u hu

end IGBlueprint.Lib.N30_1Fin
