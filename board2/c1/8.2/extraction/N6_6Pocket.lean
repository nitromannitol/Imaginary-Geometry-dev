import IGBlueprint.Lib.N6_6Rec
import IGBlueprint.Lib.N4_5H
import IGBlueprint.Lib.N15_6Q
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Derivatives
import IGBlueprint.Lib.N6_6PocketSpec

/-!
# Node 6.6, part 1: the incident pocket of a simple half chord at a real point off it

* `ispec_of_chart`: a pocket whose chart sends a real point `t` of its side to `x` gives a witness
  of `N9_8.ispec c x` (dilate the chart, cut it off outside `closure half`, calibrate the argument);
  the general form of `N15_6P.ispec_of`.
* `exists_base`: a pocket whose domain has a real point `x` off the curve in its closure sends a
  real point of its side to `x` (the general form of `N15_6P.Land.exists_base`).
* `exists_ispec`: **a simple chord in `closure half` from `0` to `pole` has an incident pocket at
  every real point off its trace** (record order `N6_6Rec.rec_of_simple`, every component is a
  pocket `N4_5H.all_pocket`).
* `simple_changeEnds`, `trace_changeEnds`, `exists_ispec_changeEnds`: the same for the end exchange
  of a simple half chord, at `x` with `-x⁻¹` off the original trace.
* `exists_ispec_mark`: the incident pocket of `changeEnds C` at `-(m.1)⁻¹` for every nonzero mark of
  `w.right`, when `C` is a right holder of `w`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N6_6Pocket

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_6P

/-! ### The end exchange -/

theorem simple_changeEnds {c : Curve} (hs : c.Simple) : (changeEnds c).Simple := by
  rw [N17_2Ends.changeEnds_eq]
  refine N4_5B.simple_ofRaw fun a b he => ?_
  have he' := N7_1C.exchange_injective he
  have : c.run (unitInterval.symm a) = c.run (unitInterval.symm b) := by
    rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact he'
  have := hs (unitInterval.symm a).2 (unitInterval.symm b).2 this
  have h2 := congrArg unitInterval.symm (Subtype.ext this : unitInterval.symm a = unitInterval.symm b)
  simpa using h2

theorem trace_changeEnds (c : Curve) : (changeEnds c).trace = exchange '' c.trace := by
  rw [N17_2Ends.changeEnds_eq, N19_2.trace_ofRaw]
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨c.run (unitInterval.symm a), ⟨_, (unitInterval.symm a).2, rfl⟩, by
      show exchange (c.run _) = exchange (c.rep (unitInterval.symm a)); rw [N17_2Chart.run_coe]⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨unitInterval.symm ⟨s, hs⟩, ?_⟩
    show exchange (c.rep (unitInterval.symm (unitInterval.symm ⟨s, hs⟩))) = exchange (c.run s)
    rw [unitInterval.symm_symm]
    exact congrArg exchange (N17_2Chart.run_coe c ⟨s, hs⟩).symm

/-- **The incident pocket of the end exchange of a simple half chord**, at a real point `x` whose
image `-x⁻¹` is off the original trace. -/
theorem exists_ispec_changeEnds {c : Curve} (hs : c.Simple) (hc : halfChord c) {x : ℝ} (hx0 : x ≠ 0)
    (hx : realPt (-x⁻¹) ∉ c.trace) : ∃ p, N9_8.ispec (changeEnds c) x p := by
  obtain ⟨hst, hfin, hin⟩ := hc
  refine exists_ispec (simple_changeEnds hs) ?_ ?_ (N17_2Ends.trace_changeEnds_subset hin) ?_
  · have := N17_2Ends.start_changeEnds c
    rw [Curve.start] at this
    rw [this, show c.finish = pole from hfin, N17_2Ends.exchange_pole]
  · have := N17_2Ends.finish_changeEnds c
    rw [Curve.finish] at this
    rw [this, show c.start = pt 0 from hst, N17_2Ends.exchange_pt_zero]
  · rw [trace_changeEnds]
    rintro ⟨q, hq, he⟩
    apply hx
    have hq0 : q ≠ pt 0 := by
      rintro rfl
      rw [N17_2Ends.exchange_pt_zero] at he
      exact OnePoint.coe_ne_infty _ he.symm
    induction q using OnePoint.rec with
    | infty =>
      rw [show (OnePoint.infty : Sph) = pole from rfl, N17_2Ends.exchange_pole] at he
      exact absurd (OnePoint.coe_injective he) (by exact_mod_cast hx0.symm)
    | coe z =>
      have hz : z ≠ 0 := fun h => hq0 (by rw [h]; rfl)
      rw [show (z : Sph) = pt z from rfl, N6_3.exchange_pt hz] at he
      have he' : -z⁻¹ = (x : ℂ) := OnePoint.coe_injective he
      have : z = ((-x⁻¹ : ℝ) : ℂ) := by
        push_cast
        rw [← he']; simp
      rw [this] at hq
      exact hq


/-- **The incident pocket of the reversed holder at each mark** (part 1 of 6.6). -/
theorem exists_ispec_mark {w : Word} {C : Curve} (hc : Holder C .right w) {m : ℝ × ℝ}
    (hm : m ∈ w.right) (hm0 : m.1 ≠ 0) : ∃ p, N9_8.ispec (changeEnds C) (-(m.1)⁻¹) p := by
  refine exists_ispec_changeEnds hc.1 hc.2.1 (neg_ne_zero.2 (inv_ne_zero hm0)) ?_
  rw [inv_neg, inv_inv, neg_neg]
  intro hmem
  have hsite : m.1 ∈ w.sites .right \ {0} := ⟨⟨m.2, hm⟩, hm0⟩
  exact Set.disjoint_left.1 hc.2.2.2 hsite hmem

end IGBlueprint.Lib.N6_6Pocket
