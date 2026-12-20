import IGBlueprint.Lib.N5_3MarkedChart
import IGBlueprint.Lib.N4_6InverseCurveCode

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

private theorem inverse_bank_exists :
    ∃ S : BankMap × Curve → Curve, Measurable S ∧
      ∀ (f : BankMap) (F : SphereMap), ContinuousOn F (closure half) → InjOn F (closure half) →
        (∀ z : BankDomain, f z = F z) → ∀ c, c.trace ⊆ F '' closure half →
          S (f,c) = c.map (InverseOn F (closure half)) :=
  N4_6SegmentCode.exists_inverse_curve_code (K := closure half) isClosed_closure.isCompact ⟨pole,N17_2Chart.pole_mem⟩

def markedBranch (n : ℕ) (z : Curve × Curve) : Curve :=
  inverse_bank_exists.choose (markChart n z.1,z.2.between (markEnds n z.1).1 (markEnds n z.1).2)

theorem measurable_markedBranch (n : ℕ) : Measurable (markedBranch n) := by
  let M : Curve × Curve → Curve × Sph × Sph := fun z => (z.2,markEnds n z.1)
  let R : Curve × Sph × Sph → Curve := fun z => z.1.between z.2.1 z.2.2
  have hM : Measurable M := measurable_snd.prodMk ((measurable_markEnds n).comp measurable_fst)
  have hR : Measurable R := N14_1.measurable_between_points
  have hRM : Measurable (R ∘ M) := hR.comp hM
  have hC : Measurable (markChart n ∘ (Prod.fst : Curve × Curve → Curve)) :=
    (measurable_markChart n).comp measurable_fst
  have hN := hC.prodMk hRM
  have hS : Measurable inverse_bank_exists.choose := inverse_bank_exists.choose_spec.1
  change Measurable (inverse_bank_exists.choose ∘ (fun z => (markChart n z.1,(R ∘ M) z)))
  exact hS.comp hN

theorem markedBranch_spec {c y : Curve} {side : Side} {n : ℕ} (hc : c.Simple ∧ halfChord c)
    (hy : Pasted c y side) (hn : markValid c n) (hs : markedSide n = side) :
    markedBranch n (c,y) = (incident c (rationalMark n)).branch y := by
  let p := incident c (rationalMark n)
  have hp : p.ofChord c := (marked_incident_spec hc hn).1
  have hps : p.side = side := (marked_incident_side hc hn).trans hs
  have hf := hy.2.2.2.1 p hp hps
  have hchart := markChart_spec hc hn
  have htrace : (y.between p.entry p.exit).trace ⊆ p.chart '' closure half := by
    rw [N6_6Branch.closed_image hp]
    exact hf.2
  change inverse_bank_exists.choose (markChart n c,y.between (markEnds n c).1 (markEnds n c).2) = p.branch y
  rw [markEnds_spec hc hn]
  exact inverse_bank_exists.choose_spec.2 _ p.chart hp.2.2.2.2.1.1.1.2 hp.2.2.2.2.1.2
    (fun z => (fill_at _ z.2).symm.trans (hchart z.2)) _ htrace

end IGBlueprint.Lib.N5_3
