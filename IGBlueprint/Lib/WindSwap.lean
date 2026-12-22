import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.S31WindingData

/-!
# Winding of a loop: invariance under matching, and swapping the halves of a join

The winding `Curve.winds` reads the constant-speed representative of a curve. The facts without
`Curve.winds` are in `WindSwapBase`. Here:

* `RW f w n`: the winding of a map `f` of the unit interval, with a lift of the argument on the
  unit interval; `winds_iff`: `c.winds w n ↔ RW c.rep w n`;
* `rw_comp`: invariance under order isomorphisms of the unit interval;
* `rw_of_close`: invariance under small uniform perturbations of a closed loop;
* `rw_of_matchCost`: invariance between raw curves at matching cost zero;
* `winds_join_swap`: if `a.finish = b.start` and `b.finish = a.start`, the loops `a.join b` and
  `b.join a` wind equally about every point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.WindSwap

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric

theorem winds_iff (c : Curve) (w : ℂ) (n : ℤ) : c.winds w n ↔ RW c.rep w n := by
  have hr : ∀ u : unitInterval, c.run u = c.rep u := N1_2.run_eq_rep c
  constructor
  · rintro ⟨h01, hpole, a, ha, hA, he⟩
    refine ⟨?_, fun u hu => hpole ⟨u, u.2, by rw [hr u]; exact hu⟩, fun u => a u,
      ha.restrict, fun u => ?_, he⟩
    · have h0 := hr 0; have h1 := hr 1
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at h0 h1
      rw [← h0, ← h1]; exact h01
    · rw [← hr u]; exact hA u u.2
  · rintro ⟨h01, hpole, a, ha, hA, he⟩
    refine ⟨?_, ?_, fun t => a (projIcc 0 1 zero_le_one t),
      (ha.comp continuous_projIcc).continuousOn, fun t ht => ?_, ?_⟩
    · have h0 := hr 0; have h1 := hr 1
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at h0 h1
      show c.run 0 = c.run 1
      rw [h0, h1]; exact h01
    · rintro ⟨t, ht, hpt⟩
      exact hpole ⟨t, ht⟩ (by rw [← hr ⟨t, ht⟩]; exact hpt)
    · have hp : projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := projIcc_of_mem _ ht
      show ArgOf (a (projIcc 0 1 zero_le_one t)) _
      rw [hp]
      have := hA ⟨t, ht⟩
      rw [← hr ⟨t, ht⟩] at this
      exact this
    · show a (projIcc 0 1 zero_le_one 1) - a (projIcc 0 1 zero_le_one 0) = _
      rw [projIcc_right, projIcc_left]
      exact he

theorem winds_iff_pj {a b : Curve} (hab : a.finish = b.start) (w : ℂ) (n : ℤ) :
    (a.join b).winds w n ↔ RW (pj hab) w n := by
  rw [winds_iff, join_eq hab]
  have h := N17_2Rev.matchCost_rep_ofRaw (pj hab)
  exact ⟨rw_of_matchCost h, rw_of_matchCost (by rw [matchCost_comm]; exact h)⟩

/-- **Swapping the two halves of a closed join keeps the winding.** -/
theorem winds_join_swap {a b : Curve} (hab : a.finish = b.start) (hba : b.finish = a.start)
    {w : ℂ} {n : ℤ} (h : (a.join b).winds w n) : (b.join a).winds w n :=
  (winds_iff_pj hba w n).2 (rw_pj_swap hab hba ((winds_iff_pj hab w n).1 h))

end IGBlueprint.Lib.WindSwap
