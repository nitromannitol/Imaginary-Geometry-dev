import IGBlueprint.Lib.N27_1CoverStop

/-! Node 27.1 (board draft, igc-c2): **angle nondegeneracy from the force point at the base.**

`CoverStop` reduces cover-event membership along a ray to `AngleInterior`: `X ∈ (0, 2π)` at the
pre-exit stops. This file reduces that further to one geometric statement:

* `ForceAtBase e s`: the exterior inverse sends the force direction `cpt (v s)` to the base
  `pt 0`.

For a fresh (injective) ray the passive force point stays at the base. Downstream, the banks
description of 29.x has the force point at the last double point, or at the start of the prefix
when there is none. Since `v = w − X` and `cis` is `2π`-periodic, `X ∈ {0, 2π}` would give
`cpt v = cpt w`. The tip identity `inv s (cpt w) = pt (η s)` (`atTip`) would then force
`η s = 0`, which a fresh ray excludes (`SimpleLink`: `η t ≠ 0` up to the stop).

* `angle_interior_of_base`: one time;
* `angleInterior_of_base`: all pre-exit stops of a stop sequence. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace AngleBase

/-- The force direction is sent to the base. -/
def ForceAtBase (e : PlaneRay) (s : ℝ) : Prop := e.inv s (cpt (e.v s)) = pt 0

theorem cis_sub_two_pi (u : ℝ) : cis (u - 2 * π) = cis u := by
  simp only [cis]
  rw [show ((u - 2 * π : ℝ) : ℂ) * Complex.I = (u : ℂ) * Complex.I - 2 * π * Complex.I by
    push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- **Angle nondegeneracy at one time.** -/
theorem angle_interior_of_base {e : PlaneRay} {s : ℝ} (hat : e.atTip s)
    (hX : e.X s ∈ Icc 0 fullTurn) (hbase : ForceAtBase e s) (hη : e.η s ≠ 0) :
    e.X s ∈ Ioo 0 (2 * π) := by
  have hcpt : cpt (e.v s) ≠ cpt (e.w s) := by
    intro h
    have h1 : e.inv s (cpt (e.w s)) = pt 0 := by rw [← h]; exact hbase
    rw [hat.2] at h1
    exact hη (OnePoint.coe_injective h1)
  have hX' : e.X s ∈ Icc 0 (2 * π) := hX
  refine ⟨lt_of_le_of_ne hX'.1 fun h0 => hcpt ?_, lt_of_le_of_ne hX'.2 fun h1 => hcpt ?_⟩
  · show pt (cis (e.w s - e.X s)) = pt (cis (e.w s))
    rw [← h0, sub_zero]
  · show pt (cis (e.w s - e.X s)) = pt (cis (e.w s))
    rw [h1, cis_sub_two_pi]

/-- **AngleInterior from the force point at the base** at every pre-exit stop. -/
theorem angleInterior_of_base {V : Window} {σ : ℕ → PlaneRay → ℝ} {a : PlaneRay}
    (hat : ∀ n, σ n a < a.exitTime V → a.atTip (σ n a))
    (hX : ∀ n, σ n a < a.exitTime V → a.X (σ n a) ∈ Icc 0 fullTurn)
    (hbase : ∀ n, σ n a < a.exitTime V → ForceAtBase a (σ n a))
    (hη : ∀ n, σ n a < a.exitTime V → a.η (σ n a) ≠ 0) : CoverStop.AngleInterior V σ a :=
  fun n hn => angle_interior_of_base (hat n hn) (hX n hn) (hbase n hn) (hη n hn)

/-- **ForceAtBase propagates along a step** when the inverse radial map of the step carries the
separator direction back (`(inward s).inv t (cis v(s+t)) = cis (v s)`), i.e. the separator follows
its image. -/
theorem forceAtBase_step {e : PlaneRay} {s : ℝ} {t : NNReal} (hstep : e.step s t)
    (htr : (e.inward s).inv t (cis (e.v (s + t))) = cis (e.v s)) (hb : ForceAtBase e s) :
    ForceAtBase e (s + t) := by
  have h := hstep.2.2 (cis (e.v (s + t)))
    (CapSelect.mem_closure_D (CoverGeom.norm_cis _).le)
  show e.inv (s + t) (pt (cis (e.v (s + t)))) = pt 0
  rw [h, htr]
  exact hb

end AngleBase

end IGBlueprint.Lib.N27_1
