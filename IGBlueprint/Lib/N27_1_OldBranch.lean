import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N27_1_PositiveTurn
import IGBlueprint.Lib.N27_1_OldLiftInterval
import IGBlueprint.Lib.N4_2

/-! 27.1: the old angle is one whole number of turns to the right. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem OldBranch {a : Passage} {s : ℝ} {f : Flattening}
    (ha : a.localArc s) (hf : f.straight a s) :
    ∃ m : ℤ, ∀ᶠ u in 𝓝[>] s, (f.F (a.pos u)).im = 0 ∧
      0 < (f.F (a.pos u)).re ∧ f.angle a s u = fullTurn*m := by

  obtain ⟨d, hd, hc, h⟩ := OldLiftInterval ha hf
  have hint : ∀ u ∈ Ioo s d, ∃ m : ℤ, f.angle a s u = fullTurn*m := by
    intro u hu
    obtain ⟨him, hre, harg⟩ := h u hu
    refine PositiveTurn hre ?_
    have e : f.F (a.pos u) = ((f.F (a.pos u)).re : ℂ) := Complex.ext (by simp) (by simp [him])
    rwa [e] at harg
  obtain ⟨u0, hu0⟩ : (Ioo s d).Nonempty := nonempty_Ioo.2 hd
  obtain ⟨m, hm⟩ := hint u0 hu0
  have hconst : ∀ u ∈ Ioo s d, f.angle a s u = fullTurn*m := by
    intro u hu
    let w : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * u0 + (t : ℝ) * u
    have hw : ∀ t, w t ∈ Ioo s d := fun t => by
      have := convex_Ioo s d hu0 hu (sub_nonneg.2 t.2.2) t.2.1 (by ring)
      simpa only [smul_eq_mul] using this
    have hwc : Continuous w := by fun_prop
    have hφ : Continuous fun t => f.angle a s (w t) := hc.comp_continuous hwc hw
    have hexp : ∀ t, Circle.exp (f.angle a s (w t)) = Circle.exp 0 := fun t => by
      obtain ⟨n, hn⟩ := hint _ (hw t)
      rw [hn]
      exact Circle.exp_eq_exp.2 ⟨n, by rw [fullTurn]; ring⟩
    have h2 := N4_2.increment_eq (ψ := fun _ => (0 : ℝ)) hφ continuous_const hexp
    have e0 : w 0 = u0 := by simp [w]
    have e1 : w 1 = u := by simp [w]
    simp only [e0, e1, sub_self] at h2
    linarith
  refine ⟨m, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd] with u hu
  exact ⟨(h u hu).1, (h u hu).2.1, hconst u hu⟩

end IGBlueprint.Lib.N27_1
