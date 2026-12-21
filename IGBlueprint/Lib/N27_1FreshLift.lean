import IGBlueprint.Lib.N27_1Fresh
import IGBlueprint.Lib.N27_1LiftInj
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1H23Use

/-! Node 27.1 (board draft, igc-c2): **`Ray.fresh` from the ray's lifted simplicity**
(better/27.1 steps 2 and 5).

`fresh_of_simpleLift_slit`: along a consistent family of stopped rays, suppose:
* each stage has 23.1's `simpleLiftTo` up to its end time;
* its late piece `[s, endTime i]` lies in one rotated slit plane in the ray's own coordinates
  (in particular in any disk missing the seed point);
* the later points avoid the front at `s` ("clearance of the earlier compact prefix").

Then the ray is fresh at `s`. No chordal simplicity (hsimp₂) is used.

`ae_ordinary_stages` and `ae_simpleLift_stages`: under any maximal law of a good seed with
`q < 4` (for example the flow seed, for every `k ∈ (0, 4)`), every stage is almost surely
`ordinaryTo`, and hence `simpleLiftTo`, its end time. This is 23.1 clause 2, applied through
the exit marginals. So the `hsl` input above holds almost surely. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace FreshLift

theorem fresh_of_simpleLift_slit {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r)
    (hs : Ray.live (around U z) γ s)
    (hsl : ∀ i, (γ i).simpleLiftTo (Ray.endTime (around U z) γ i))
    (hηc : ∀ i, ContinuousOn (γ i).η (Icc s (Ray.endTime (around U z) γ i)))
    {c : ℂ} (hc : c ≠ 0)
    (hS : ∀ i, ∀ t ∈ Icc s (Ray.endTime (around U z) γ i), (γ i).η t / c ∈ Complex.slitPlane)
    (hav : ∀ i, ∀ t ∈ Ioc s (Ray.endTime (around U z) γ i),
      (γ i).η t + z ∉ (Ray.front U z γ s).finiteTrace) :
    Ray.fresh U z γ s :=
  Fresh.fresh_of_eta_stages hmono hstep hs
    (fun i => LiftInj.injOn_Icc_of_slit (hsl i) (hηc i) hc (hS i)) hav

/-- **23.1 on every stage of a maximal law.** -/
theorem ae_ordinary_stages (h22 : H22) (h23 : H23) {p : Seed} (hp : p.good) (hq : p.q < 4)
    {U : Window} {m : ℂ → ℝ} (hU : properData U m) :
    ∀ᵐ x ∂maximal p U m, ∀ i, (x.1 i).ordinaryTo ((x.1 i).exitTime (exhauster U i)) := by
  rw [ae_all_iff]
  intro i
  have hJ := maximal_spec h22 hp hU
  have h := H23Use.ae_ordinaryTo h23 hp hq hU ((exhausts_exhauster h22 hp hU).1 i).1
  rw [← (hJ.2.2 i).2] at h
  exact ae_of_ae_map (hJ.2.2 i).1 h

/-- **Lifted simplicity of every stage up to its end time**, almost surely. -/
theorem ae_simpleLift_stages (h22 : H22) (h23 : H23) {p : Seed} (hp : p.good) (hq : p.q < 4)
    {U : Window} {m : ℂ → ℝ} (hU : properData U m) :
    ∀ᵐ x ∂maximal p U m, ∀ i, (x.1 i).simpleLiftTo (Ray.endTime U x.1 i) :=
  (ae_ordinary_stages h22 h23 hp hq hU).mono fun _ hx i => (hx i).2.1

end FreshLift

end IGBlueprint.Lib.N27_1
