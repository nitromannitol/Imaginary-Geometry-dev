import IGBlueprint.S29Off
import IGBlueprint.Lib.N46_1ArmSimple

/-!
# A plane flow line started away from the singularity escapes, `κ ≤ 2`, `α ≥ 0`

`PlaneLineEscapeStmt` is a named premise in this file. Its proof is `planeLineEscapeLow` in `PrintedEscapeAll`,
a case of `planeLineEscapeAll` for `κ < 4` and `α > -χ`. The two theorems below show what it gives.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N46_1 (ArmEscapes)

/-- Almost surely the line from `exp u ≠ 0` has no limit point in the plane other than `0`: in the
logarithmic plane, the absolute value of its real part tends to infinity. -/
def PlaneLineEscapeStmt : Prop :=
  ∀ (p : Seed) (u : ℂ) (v : ℝ), p.good → p.q ≤ 2 → 0 ≤ p.A →
    ∀ᵐ h ∂(Background.plane p.r).law,
      Tendsto (fun t => |((offGraph (.plane p.r) p u v h).u t).re|) atTop atTop

/-- A path whose real part is unbounded in absolute value escapes every one of its compact arcs. -/
theorem armEscapes_of_tendsto {z : ℝ → ℂ} (hz : Continuous z)
    (h : Tendsto (fun t => |(z t).re|) atTop atTop) : ArmEscapes z := by
  intro s t _ _
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuous_abs.comp (Complex.continuous_re.comp hz)).continuousOn :
      ContinuousOn (fun x => |(z x).re|) (Icc s t))).bddAbove
  obtain ⟨r, hr, hr'⟩ := ((h.eventually_gt_atTop M).and (eventually_ge_atTop t)).exists
  refine ⟨r, hr', ?_⟩
  rintro ⟨x, hx, hxr⟩
  have : |(z x).re| ≤ M := hM ⟨x, hx, rfl⟩
  rw [hxr] at this
  exact absurd hr (not_lt.2 this)

/-- With the premise the line from `exp u` is simple in the logarithmic plane. -/
theorem offGraph_injOn_of_escape (H : PlaneLineEscapeStmt) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : flowing p.q) (hk2 : p.q ≤ 2) (ha : 0 ≤ p.A) :
    ∀ᵐ h ∂(Background.plane p.r).law,
      InjOn (offGraph (.plane p.r) p u v h).u (Ici 0) := by
  filter_upwards [H p u v hp hk2 ha,
    IGBlueprint.Lib.N46_1.ae_offGraph_simple p hp hk (by linarith) u v] with h h1 h2
  obtain ⟨c, -, hi⟩ := h2
  exact hi (armEscapes_of_tendsto c h1)

end IGBlueprint.PrintedIV
