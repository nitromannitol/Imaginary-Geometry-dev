import IGBlueprint.Lib.N27_1ChartTermMeas
import IGBlueprint.Lib.N27_1OpeningLift
import IGBlueprint.Lib.N4_6PullCongr

/-! # 27.1 board draft (igc-c2): the cap read from the prefix is the `fromExit` read

The chain's cap step reads the field through a chart family `E c` and an additive term `g c`
taken from the decoded prefix `c` alone. `capChart` and `capTerm` are those reads, built from a
measurable chart read `Gc`: `chartRd` and `chartTermRead` of `ChartTermMeas`, composed with the
opening map. On a valid prefix of stop `s` (`Gc (c, ·) = e.inv s` on the closed disc) the cap read
of a field `h` is exactly the field part of `o.fromExit N p s (e, h)`, the object decoded by
`RayStep.ray_cap_step_maximal` (`capRead_eq_fromExit`). With `CapStepState.chainState_succ`,
the a.s. decode identity `hD` is then the RayStep conclusion read at the actual state. Board
only, not compiled before the ticket after b65. -/

set_option autoImplicit false
noncomputable section

open Set Metric

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapRead

/-- The cap chart read from a prefix curve. -/
def capChart (Gc : Curve × ℂ → Sph) (o : Opening) (c : Curve) (z : ℂ) : ℂ := chartRd Gc c (o.f z)

/-- The cap additive term read from a prefix curve. -/
def capTerm (Gc : Curve × ℂ → Sph) (o : Opening) (N : Nest) (p : Seed) (c : Curve) (z : ℂ) : ℝ :=
  o.windowTerm N p.q p.b z - chartTermRead Gc p c (o.f z)

/-- **The cap read is the `fromExit` read on a valid prefix.** -/
theorem capRead_eq_fromExit {Gc : Curve × ℂ → Sph} {e : PlaneRay} {s : ℝ} {c : Curve}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hGc : ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z)) (p : Seed) (o : Opening)
    (hz : 0 < o.z.im) (N : Nest) (hW : ∀ z ∈ points N.middle.inside, 0 < z.im ∧ z ≠ o.z)
    {U : Window} (h : Fld U) :
    pullAdd N.middle.inside (capChart Gc o c) (capTerm Gc o N p c) h = (o.fromExit N p s (e, h)).2 := by
  have hbd : ∀ z ∈ points N.middle.inside, o.f z ∈ ball (0 : ℂ) 1 \ {0} := fun z hzm =>
    OpeningLift.f_mem_puncDisc o hz (hW z hzm).1 (hW z hzm).2
  have hpd : ∀ z ∈ points N.middle.inside, o.f z ∈ (N21_3.puncDisc : Set ℂ) := fun z hz =>
    hbd z hz
  show _ = pullAdd N.middle.inside (localCoord (e.inv s) ∘ o.f)
    (fun z => o.windowTerm N p.q p.b z - e.chartTerm p s ((localCoord (e.inv s) ∘ o.f) z)) h
  refine N4_6FieldRead.pullAdd_congr_on h (fun z hz => ?_) (fun z hz => ?_)
  · show chartRd Gc c (o.f z) = N21_3.chart (e.inv s) (o.f z)
    exact chartRd_eq hGc (hbd z hz).1
  · show o.windowTerm N p.q p.b z - chartTermRead Gc p c (o.f z) =
      o.windowTerm N p.q p.b z - e.chartTerm p s (N21_3.chart (e.inv s) (o.f z))
    rw [chartTermRead_eq hf hGc p (hpd z hz)]

end CapRead

end IGBlueprint.Lib.N27_1
