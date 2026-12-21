import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N30_1PrefixParts

/-! # 27.1 board draft (igc-c2): the prefix state of the cap chain

The cap chain's state is the decoded prefix curve. `HullRead.exists_prefix_chart_read` reads the
stop chart from any curve `c` with `c.trace = pt '' e.trace s` and `c.run 0 = pt 0`. This file
proves the chain keeps that invariant, plus `c.finish = pt (e.η s)` for joining:

* base case: `e.prefixTo s` (`trace_prefixTo`, `start_prefixTo`, `finish_prefixTo`);
* step: `joinC (c, e.portion s t)` (`state_step`), from `trace_joinC`, `start_joinC`,
  `finish_joinC` and the portion facts.

`MapBack.mapped_toEdge` identifies the appended decoded segment with `e.portion s (s + T)` (up to
`ofFun_congr_I`). Only S27-free Lib modules are imported: the Lib join-trace lemma
`N42_1JoinGeometry.trace_join` is not S27-free, so its proof is adapted here. Board only, not
compiled before the ticket after b65. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace PrefixState

/-- **The trace of an incident join** (`N42_1JoinGeometry.trace_join`, for `joinC`). -/
theorem trace_joinC {a b : Curve} (h : a.finish = b.start) :
    (N1_1J.joinC (a, b)).trace = a.trace ∪ b.trace := by
  rw [N1_1J.joinC_eq_join h, N1_1J.join_eq, N5_2.trace_ofFun (N1_1J.continuous_joinF h).continuousOn]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hhalf : t ≤ 1 / 2
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, (if_pos hhalf).symm⟩
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith [not_le.1 hhalf], by linarith [ht.2]⟩, (if_neg hhalf).symm⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      change (if u / 2 ≤ 1 / 2 then a.run (2 * (u / 2)) else b.run (2 * (u / 2) - 1)) = _
      rw [if_pos (by linarith [hu.2])]
      congr 1
      ring
    · refine ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      by_cases hz : u = 0
      · subst hz
        change (if ((0 : ℝ) + 1) / 2 ≤ 1 / 2 then a.run (2 * ((0 + 1) / 2))
          else b.run (2 * ((0 + 1) / 2) - 1)) = b.run 0
        have e1 : ((0 : ℝ) + 1) / 2 ≤ 1 / 2 := by norm_num
        have e2 : (2 : ℝ) * ((0 + 1) / 2) = 1 := by norm_num
        rw [if_pos e1, e2]
        exact h
      · change (if (u + 1) / 2 ≤ 1 / 2 then a.run (2 * ((u + 1) / 2))
          else b.run (2 * ((u + 1) / 2) - 1)) = _
        have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hz)
        rw [if_neg (by linarith)]
        congr 1
        ring

theorem start_joinC {a b : Curve} (h : a.finish = b.start) :
    (N1_1J.joinC (a, b)).start = a.start := by
  have h1 : (N1_1J.joinC (a, b)).start = N1_1J.joinF a b 0 := by
    rw [N1_1J.joinC_eq_join h, N1_1J.join_eq]
    exact N4_3Rep.start_ofFun (N1_1J.continuous_joinF h).continuousOn
  rw [h1]
  show (if (0 : ℝ) ≤ 1 / 2 then a.run (2 * 0) else b.run (2 * 0 - 1)) = a.run 0
  have e1 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [if_pos e1, mul_zero]

theorem finish_joinC {a b : Curve} (h : a.finish = b.start) :
    (N1_1J.joinC (a, b)).finish = b.finish := by
  rw [N1_1J.joinC_eq_join h]
  exact N1_1.join_finish a b h

/-! ### Portions -/

theorem continuousOn_portionFun {e : PlaneRay} {s t : ℝ} (hst : s ≤ t)
    (hη : ContinuousOn e.η (Icc s t)) :
    ContinuousOn (fun u : ℝ => pt (e.η (s + (t - s) * u))) unitInterval := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have haff : Continuous fun u : ℝ => s + (t - s) * u := continuous_const.add (continuous_const.mul continuous_id)
  have hmaps : MapsTo (fun u : ℝ => s + (t - s) * u) unitInterval (Icc s t) := fun u hu =>
    ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hst) hu.1],
      by nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hu.2)]⟩
  exact hpt.comp_continuousOn (hη.comp haff.continuousOn hmaps)

theorem trace_portion {e : PlaneRay} {s t : ℝ} (hst : s ≤ t) (hη : ContinuousOn e.η (Icc s t)) :
    (e.portion s t).trace = pt '' (e.η '' Icc s t) := by
  show (Curve.ofFun fun u => pt (e.η (s + (t - s) * u))).trace = _
  rw [N5_2.trace_ofFun (continuousOn_portionFun hst hη)]
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e.η (s + (t - s) * u), ⟨s + (t - s) * u,
      ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hst) hu.1],
        by nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hu.2)]⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rcases hst.eq_or_lt with h | h
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hxs : x = s := le_antisymm (by rw [h]; exact hx.2) hx.1
      show pt (e.η (s + (t - s) * 0)) = pt (e.η x)
      rw [mul_zero, add_zero, hxs]
    · have hne : t - s ≠ 0 := by linarith
      refine ⟨(x - s) / (t - s), ⟨div_nonneg (by linarith [hx.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hx.2])⟩, ?_⟩
      have e1 : s + (t - s) * ((x - s) / (t - s)) = x := by
        field_simp
        try ring
      show pt (e.η (s + (t - s) * ((x - s) / (t - s)))) = pt (e.η x)
      rw [e1]

theorem start_portion {e : PlaneRay} {s t : ℝ} (hst : s ≤ t) (hη : ContinuousOn e.η (Icc s t)) :
    (e.portion s t).start = pt (e.η s) := by
  have h1 : (e.portion s t).start = (fun u : ℝ => pt (e.η (s + (t - s) * u))) 0 :=
    N4_3Rep.start_ofFun (continuousOn_portionFun hst hη)
  rw [h1]
  show pt (e.η (s + (t - s) * 0)) = pt (e.η s)
  rw [mul_zero, add_zero]

theorem finish_portion {e : PlaneRay} {s t : ℝ} (hst : s ≤ t) (hη : ContinuousOn e.η (Icc s t)) :
    (e.portion s t).finish = pt (e.η t) := by
  have h1 : (e.portion s t).finish =
      (fun u : ℝ => pt (e.η (s + (t - s) * u))) ((1 : unitInterval) : ℝ) := by
    show (Curve.ofRaw _).finish = _
    rw [N4_3Rep.finish_ofRaw]
    exact N1_2.ofFun_spec (continuousOn_portionFun hst hη) 1
  have hone : ((1 : unitInterval) : ℝ) = 1 := by first | rfl | simp
  rw [h1, hone]
  have e1 : s + (t - s) * 1 = t := by ring
  show pt (e.η (s + (t - s) * 1)) = pt (e.η t)
  rw [e1]

/-! ### Base case: the ray prefix -/

theorem continuousOn_prefixFun {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) unitInterval := by
  have h := OnePoint.continuous_coe.comp_continuousOn
    (N30_1PrefixParts.continuousOn_prefixParam (hg s).2.2.1 (hg s).1)
  refine h.congr fun t _ => ?_
  show (if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) =
    pt (N30_1PrefixParts.prefixParam e.η 0 s t)
  unfold N30_1PrefixParts.prefixParam
  split_ifs <;> rfl

theorem trace_prefixTo {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    (e.prefixTo s).trace = pt '' e.trace s :=
  N23_1.prefix_trace_eq hg s

theorem start_prefixTo {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    (e.prefixTo s).start = pt 0 := by
  have h1 : (e.prefixTo s).start =
      (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) 0 :=
    N4_3Rep.start_ofFun (continuousOn_prefixFun hg s)
  rw [h1]
  show (if (0 : ℝ) ≤ 0 then pt 0 else pt (e.η (s + Real.log 0))) = pt 0
  rw [if_pos le_rfl]

theorem finish_prefixTo {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    (e.prefixTo s).finish = pt (e.η s) := by
  have h1 : (e.prefixTo s).finish =
      (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) ((1 : unitInterval) : ℝ) := by
    show (Curve.ofRaw _).finish = _
    rw [N4_3Rep.finish_ofRaw]
    exact N1_2.ofFun_spec (continuousOn_prefixFun hg s) 1
  have hone : ((1 : unitInterval) : ℝ) = 1 := by first | rfl | simp
  rw [h1, hone]
  show (if (1 : ℝ) ≤ 0 then pt 0 else pt (e.η (s + Real.log 1))) = pt (e.η s)
  have e1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
  rw [if_neg e1, Real.log_one, add_zero]

/-! ### The step -/

/-- The prefix-state invariant. -/
def Inv (e : PlaneRay) (s : ℝ) (c : Curve) : Prop :=
  c.trace = pt '' e.trace s ∧ c.start = pt 0 ∧ c.finish = pt (e.η s)

theorem inv_prefixTo {e : PlaneRay} (hg : e.generated) (s : ℝ) : Inv e s (e.prefixTo s) :=
  ⟨trace_prefixTo hg s, start_prefixTo hg s, finish_prefixTo hg s⟩

/-- **The chain step keeps the invariant.** Appending the portion of the ray between two stops
`s ≤ t` to a state for `s` gives a state for `t`. -/
theorem state_step {e : PlaneRay} (hg : e.generated) {s t : ℝ} (hst : s ≤ t) {c : Curve}
    (hc : Inv e s c) : Inv e t (N1_1J.joinC (c, e.portion s t)) := by
  have hη : ContinuousOn e.η (Icc s t) := (hg t).2.2.1.mono Icc_subset_Iic_self
  have hm : c.finish = (e.portion s t).start := hc.2.2.trans (start_portion hst hη).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_joinC hm, hc.1, trace_portion hst hη, ← image_union]
    congr 1
    show insert 0 (e.η '' Iic s) ∪ e.η '' Icc s t = insert 0 (e.η '' Iic t)
    rw [insert_union, ← image_union, Iic_union_Icc_eq_Iic hst]
  · rw [start_joinC hm]
    exact hc.2.1
  · rw [finish_joinC hm]
    exact finish_portion hst hη

/-- The invariant gives the stop chart read (`HullRead.exists_prefix_chart_read`'s hypotheses). -/
theorem inv_read {e : PlaneRay} {s : ℝ} {c : Curve} (hc : Inv e s c) :
    c.trace = pt '' e.trace s ∧ c.run 0 = pt 0 :=
  ⟨hc.1, hc.2.1⟩

end PrefixState

end IGBlueprint.Lib.N27_1
