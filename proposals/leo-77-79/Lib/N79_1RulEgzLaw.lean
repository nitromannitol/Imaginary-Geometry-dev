import IGBlueprint.Lib.N27_4_LabelLaw
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N27_3K1Ker
import IGBlueprint.Lib.N79_1RulEdg
import IGBlueprint.Lib.N42_1FinRead

/-!
# Node 79.1, `EdgeZero` and `GrowZero`: the conditional law given the window and the mean

`cond_law`: if `M` is the harmonic mean of the field in the random window `A`, then the field given the pair `(A,M)` has a conditional law which
in the window `A` is the free field with mean `M`. An almost sure property of the field holds almost surely under this law, and a function of
the field with finite mean has a finite mean under it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Egz

open IGBlueprint IGBlueprint.Lib

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- **The field given the window and the mean.** -/
theorem cond_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} (hU : LQGMetric.ZBAdmissible U)
    {m : ℂ → ℝ} {h M : Ω → Fld U} {A : Ω → Window} (hh : AEMeasurable h P) (hA : ∀ x, A x ≤ U) (hs : LocalMean (.proper U m) P h A M) :
    ∃ (X : Type) (_ : MeasurableSpace X) (R : Ω → X) (K : X → Measure (Fld U)), Given P R h K ∧
      ∀ᵐ x ∂P, IsProbabilityMeasure (K (R x)) ∧ Harmonic (points (A x)) (hvalue (M x)) ∧
        (K (R x)).map (restrictField (A x)) = gffLaw (A x) (hvalue (M x)) := by
  have hR0 : AEMeasurable (fun x => (A x, M x)) P := hs.1.1.prodMk hs.2.1
  obtain ⟨-, -, -, hG⟩ := N27_3K1.green_of_split (N21_3.readSigma_le P _) hh hs
  set R : Ω → Window × Fld U := hR0.mk _ with hR
  have hRm : Measurable R := hR0.measurable_mk
  have hne : Nonempty (Fld U) := ⟨0⟩
  have hG' : GreenGiven P (readSigma P R) h M fun x => points (A x) := by
    rw [hR, ← N42_1Fin.readSigma_congr hR0.ae_eq_mk]
    exact hG
  have hlaw := N22_1.greenGiven_condDistrib_full hU hh hRm (A := fun x => points (A x)) (ae_of_all _ fun x => ⟨(A x).isOpen, hA x⟩) hG'
  refine ⟨_, inferInstance, R, fun y => condDistrib h R P y, N22_1Fin.given_condDistrib hRm.aemeasurable hh, ?_⟩
  filter_upwards [hlaw, hs.2.2.2.1] with x h1 h2
  obtain ⟨ν, hν, hZ, hc⟩ := h1
  obtain ⟨g, hg, hgr⟩ := h2
  have hval : ∀ z ∈ points (A x), hvalue (M x) z = g z := fun z hz => N26_2.hvalue_eq (A x).isOpen (hA x) hg hgr hz
  have hharm : Harmonic (points (A x)) (hvalue (M x)) := fun z hz =>
    (InnerProductSpace.harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem ((A x).isOpen.mem_nhds hz) hval)).2 (hg z hz)
  have hrep : Represents (M x) (points (A x)) (hvalue (M x)) := fun φ hφ => by
    refine (hgr φ hφ).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    show g z * φ z = hvalue (M x) z * φ z
    by_cases hz : z ∈ points (A x)
    · rw [hval z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hz (hφ ht), mul_zero, mul_zero]
  have hwin : win (points (A x)) = A x := TopologicalSpace.Opens.ext (A x).isOpen.interior_eq
  have hZ' : InteractingSLE.GFF.IsZBGFFExtOn (A x) U id ν := Eq.mp (congrArg (fun D => InteractingSLE.GFF.IsZBGFFExtOn D U id ν) hwin) hZ
  have hfin := N22_1.ambient_restrict_gffLaw (P := ν) (hA x) (InteractingSLE.GFF.zbAdmissible_mono (hA x) hU) hZ' hharm hrep
  refine ⟨inferInstance, hharm, ?_⟩
  rw [hc, Measure.map_map (N2_3R.measurable_restrictField (hA x)) (N25_2.measurable_add_fld _), ← hfin]
  refine congrArg (fun F => ν.map F) ?_
  funext T
  exact N25_2.restrictField_eq (hA x) _

end IGBlueprint.Lib.N79_1Rul.Egz
