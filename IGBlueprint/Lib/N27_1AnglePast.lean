import IGBlueprint.Lib.N27_1AngleBase

/-! Node 27.1 (board draft, igc-c2): **angle nondegeneracy from a fresh tip, in both regimes.**

Correction (21:30Z) to the ForceAtBase/BarrierOn route of ForceBarrier. For the flow seed
`ρ = 2 − k` the gap reaches `{0, 2π}` exactly when `ρ < k/2 − 2`, i.e. `k > 8/3` (self-touching
flow lines). There the force point leaves the base, so ForceAtBase cannot hold on long
stretches, and `BarrierOn` plus one base time cannot both hold almost surely. The invariant
valid in both regimes is weaker: the force point's image lies on the **strict past or the
base** (`ForceOnPast`). At a stop where the tip is **fresh** (not on the earlier trace) and
nonzero, the angle is then interior.

* `forceOnPast_of_base`: ForceAtBase is the base case.
* `angle_interior_of_onPast`: `atTip`, `X ∈ [0, 2π]`, `ForceOnPast`, `η ≠ 0` and a fresh tip
  give `X ∈ (0, 2π)`.
* `angleInterior_of_onPast`: the same at every pre-exit stop. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace AnglePast

/-- The force point's image is a point of the strict past of the ray, or the base `0`. -/
def ForceOnPast (e : PlaneRay) (s : ℝ) : Prop :=
  e.inv s (cpt (e.v s)) ∈ pt '' insert 0 (e.η '' Iio s)

theorem forceOnPast_of_base {e : PlaneRay} {s : ℝ} (h : AngleBase.ForceAtBase e s) :
    ForceOnPast e s :=
  ⟨0, mem_insert _ _, h.symm⟩

/-- **Angle nondegeneracy at a fresh tip.** -/
theorem angle_interior_of_onPast {e : PlaneRay} {s : ℝ} (hat : e.atTip s)
    (hX : e.X s ∈ Icc 0 fullTurn) (hp : ForceOnPast e s) (hη : e.η s ≠ 0)
    (hfr : e.η s ∉ e.η '' Iio s) : e.X s ∈ Ioo 0 (2 * π) := by
  have hcpt : cpt (e.v s) ≠ cpt (e.w s) := by
    intro h
    obtain ⟨y, hy, hyv⟩ := hp
    rw [h, hat.2] at hyv
    have hy' : y = e.η s := OnePoint.coe_injective hyv
    rcases Set.mem_insert_iff.1 hy with h0 | hy
    · exact hη (hy'.symm.trans h0)
    · rw [hy'] at hy
      exact hfr hy
  have hX' : e.X s ∈ Icc 0 (2 * π) := hX
  refine ⟨lt_of_le_of_ne hX'.1 fun h0 => hcpt ?_, lt_of_le_of_ne hX'.2 fun h1 => hcpt ?_⟩
  · show pt (cis (e.w s - e.X s)) = pt (cis (e.w s))
    rw [← h0, sub_zero]
  · show pt (cis (e.w s - e.X s)) = pt (cis (e.w s))
    rw [h1, AngleBase.cis_sub_two_pi]

/-- **AngleInterior at fresh stops.** -/
theorem angleInterior_of_onPast {V : Window} {σ : ℕ → PlaneRay → ℝ} {a : PlaneRay}
    (hg : a.generated) (hp : ∀ n, σ n a < a.exitTime V → ForceOnPast a (σ n a))
    (hη : ∀ n, σ n a < a.exitTime V → a.η (σ n a) ≠ 0)
    (hfr : ∀ n, σ n a < a.exitTime V → a.η (σ n a) ∉ a.η '' Iio (σ n a)) :
    CoverStop.AngleInterior V σ a := fun n hn => by
  obtain ⟨hX, hat, -⟩ := (hg (σ n a)).2.2.2 (σ n a) le_rfl
  exact angle_interior_of_onPast hat hX (hp n hn) (hη n hn) (hfr n hn)

end AnglePast

end IGBlueprint.Lib.N27_1
