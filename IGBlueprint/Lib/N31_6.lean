import IGBlueprint.Lib.ArcTurn
import IGBlueprint.S28GraphData

/-!
# Node 31.6: the winding of a walk from the lifts of its four arms

The deterministic half of the printed proof ("the lifted `L` join ends at the chosen `b` plus
that displacement; the `R` join adds none"). For a tree join `[a,b] = a|[0,t₁] * (b|[0,t₂])⁻¹`
through the first permanent merger `(t₁, t₂)`, an argument lift `α` of `a` on `[0,t₁]` and `β` of
`b` on `[0,t₂]` give the turning `(α t₁ - α 0) - (β t₂ - β 0)` (`joinPath_turns`). Two such joins
with the same seeds close into the walk, and the walk winds `n` times when the two merger
displacements add up to `n` full turns (`winds_walk`). The conclusion `WindsP` is the body of
`Curve.winds`, so that this file does not import `S31Winding`; the walk of 31.6 is
`((branches z L i).joinPath (branches z L j)).join ((branches z R j).joinPath (branches z R i))`
by definition.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N31_6

open IGBlueprint IGBlueprint.Lib.WindSwap IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.ArcTurn

/-- A continuous argument lift of the run of `c` about `w` on `[0,t]`, away from the pole. -/
def LiftTo (c : Curve) (w : ℂ) (α : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ u ∈ Icc 0 t, c.run u ≠ pole) ∧ ContinuousOn α (Icc 0 t) ∧
    ∀ u ∈ Icc 0 t, ArgOf (α u) (value (c.run u) - w)

theorem start_part (c : Curve) (s t : ℝ) : (c.part s t).start = c.run s := by
  rw [part_eq_partOf, N4_3Rep.start_ofRaw, N17_2Window.run_eq]
  show c.rep (projIcc 0 1 zero_le_one (s + (t - s) * 0)) = _
  rw [mul_zero, add_zero]

theorem finish_part (c : Curve) (s t : ℝ) : (c.part s t).finish = c.run t := by
  rw [part_eq_partOf, N4_3Rep.finish_ofRaw, N17_2Window.run_eq]
  show c.rep (projIcc 0 1 zero_le_one (s + (t - s) * 1)) = _
  rw [mul_one, add_sub_cancel]

theorem start_rev (c : Curve) : c.rev.start = c.finish := start_part c 1 0

theorem finish_rev (c : Curve) : c.rev.finish = c.start := finish_part c 1 0

theorem start_join {a b : Curve} (hab : a.finish = b.start) : (a.join b).start = a.start := by
  rw [join_eq hab, N4_3Rep.start_ofRaw]
  show gj a b 0 = a.run 0
  rw [gj_low (by norm_num), mul_zero]

theorem finish_join {a b : Curve} (hab : a.finish = b.start) : (a.join b).finish = b.finish := by
  rw [join_eq hab, N4_3Rep.finish_ofRaw]
  show gj a b 1 = b.run 1
  rw [gj_high hab (by norm_num)]
  norm_num

theorem merger_mem {a b : Curve} (hm : IsLeast (a.tailPairs b) (a.merger b)) :
    (a.merger b).1 ∈ Ioo 0 1 ∧ (a.merger b).2 ∈ Ioo 0 1 ∧
      a.run (a.merger b).1 = b.run (a.merger b).2 := by
  obtain ⟨h1, h2, h3⟩ := hm.1
  refine ⟨h1, h2, ?_⟩
  have := congrArg Curve.start h3
  rwa [start_part, start_part] at this

theorem cturns_part0 {c : Curve} {w : ℂ} {α : ℝ → ℝ} {t : ℝ} (ht : t ∈ unitInterval)
    (h : LiftTo c w α t) : CTurns (c.part 0 t) w (α t - α 0) := by
  have e : uIcc 0 t = Icc 0 t := uIcc_of_le ht.1
  exact cturns_part unitInterval.zero_mem ht (e ▸ h.1) (e ▸ h.2.1) (e ▸ h.2.2)

/-- **The turning of a tree join** through its first permanent merger. -/
theorem joinPath_turns {a b : Curve} {w : ℂ} {α β : ℝ → ℝ} (hne : a.start ≠ b.start)
    (hm : IsLeast (a.tailPairs b) (a.merger b)) (hα : LiftTo a w α (a.merger b).1)
    (hβ : LiftTo b w β (a.merger b).2) :
    CTurns (a.joinPath b) w ((α (a.merger b).1 - α 0) - (β (a.merger b).2 - β 0)) ∧
      (a.joinPath b).start = a.start ∧ (a.joinPath b).finish = b.start := by
  obtain ⟨h1, h2, h3⟩ := merger_mem hm
  have hjoin : (a.part 0 (a.merger b).1).finish = (b.part 0 (a.merger b).2).rev.start := by
    rw [start_rev, finish_part, finish_part, h3]
  have e : a.joinPath b = (a.part 0 (a.merger b).1).join (b.part 0 (a.merger b).2).rev := by
    unfold Curve.joinPath
    rw [if_neg hne]
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact cturns_join hjoin (cturns_part0 ⟨h1.1.le, h1.2.le⟩ hα)
      (cturns_rev (cturns_part0 ⟨h2.1.le, h2.2.le⟩ hβ))
  · rw [start_join hjoin, start_part]; rfl
  · rw [finish_join hjoin, finish_rev, start_part]; rfl

/-- **The winding of the walk** `[a,b]_L * [b,a]_R`: the lifts of the four arms start at common
values on the two seeds, and the displacements at the two mergers add up to `n` full turns. -/
theorem winds_walk {cA cB dA dB : Curve} {w : ℂ} {α β γ δ : ℝ → ℝ} {n : ℤ}
    (hL : cA.start ≠ cB.start) (hR : dB.start ≠ dA.start)
    (hmL : IsLeast (cA.tailPairs cB) (cA.merger cB))
    (hmR : IsLeast (dB.tailPairs dA) (dB.merger dA))
    (hsA : cA.start = dA.start) (hsB : cB.start = dB.start)
    (hα : LiftTo cA w α (cA.merger cB).1) (hβ : LiftTo cB w β (cA.merger cB).2)
    (hγ : LiftTo dA w γ (dB.merger dA).2) (hδ : LiftTo dB w δ (dB.merger dA).1)
    (h0A : α 0 = γ 0) (h0B : β 0 = δ 0)
    (hn : α (cA.merger cB).1 - β (cA.merger cB).2 +
      (δ (dB.merger dA).1 - γ (dB.merger dA).2) = n * fullTurn) :
    WindsP ((cA.joinPath cB).join (dB.joinPath dA)) w n := by
  obtain ⟨tA, sA, fA⟩ := joinPath_turns hL hmL hα hβ
  obtain ⟨tB, sB, fB⟩ := joinPath_turns hR hmR hδ hγ
  have hjoin : (cA.joinPath cB).finish = (dB.joinPath dA).start := by rw [fA, sB, hsB]
  refine winds_of_cturns ?_ ?_
  · rw [start_join hjoin, finish_join hjoin, sA, fB, hsA]
  · have := cturns_join hjoin tA tB
    convert this using 1
    rw [← hn, h0A, h0B]
    ring

end IGBlueprint.Lib.N31_6
