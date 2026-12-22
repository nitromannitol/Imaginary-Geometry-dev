import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_CutHelpers
import IGBlueprint.Lib.N27_1_RemRecorded
import IGBlueprint.Lib.N27_1_ExitRegProper
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N22_1GroundedHarmonic

/-! Node 27.1, piece 8.04: the recorded mean at a proper cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N22_1 InteractingSLE.GFF
open N25_2

namespace Items

/-- Assembly of a cut mean from the recorded mean, its harmonicity and the residual identity on
every finite patch. -/
theorem cutMean_of_patch {k : ℝ} {U : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    {τ : PlaneRay → ℝ} {M : ExitPair U → Fld U}
    (hrec : Recorded J (cutG J τ) M) (hmean : ∀ᵐ x ∂J, actualMean k m τ x (M x))
    (ho : AEMeasurable (oldObs τ) J) (hsf : SigmaFinite (J.map (oldObs τ)))
    (hreg : ∀ᵐ x ∂J, ExitReg U x.1 (τ x.1))
    (hharm : ∀ᵐ x ∂J, HarmonicDist (M x) (points (remWin τ x)))
    (hgreen : ∀ E : Set (ExitPair U), MeasurableSet[cutG J τ] E → 0 < J E → J E < ⊤ →
      GreenGiven (onPatch J E) (cutG J τ) (fun x => x.2 - M x) (fun _ => 0)
        (points ∘ remWin τ)) :
    CutMean k m J τ M := by
  refine ⟨hrec, hmean, ho, hsf, hreg, fun E hE h0 htop => ?_⟩
  have hac := onPatch_ac J E
  refine ⟨recorded_ac (remRecorded ho hreg) hac, hrec.1.mono_ac hac, recorded_ac hrec hac,
    hac.ae_le hharm, hgreen E hE h0 htop⟩

theorem points_remWin_of_reg {U : Window} {τ : PlaneRay → ℝ} {x : ExitPair U}
    (h : ExitReg U x.1 (τ x.1)) : points (remWin τ x) = points U \ x.1.trace (τ x.1) :=
  (U.isOpen.sdiff h.2.1.isClosed).interior_eq

section
variable {U V : Window} {k : ℝ} {m : ℂ → ℝ} {J : Measure (ExitPair U)} {τ : PlaneRay → ℝ}

theorem cutProper (hk : flowing k) (hu : properData U m) (hv : exitWindow V U)
    (hj : ExitPrescription (Seed.flow k 0 0) m V J) (ht : exitStop V J τ) :
    ∃ M, CutMean k m J τ M := by
  haveI := hj.1.1
  obtain ⟨M, hM, hG⟩ := hj.2.2 τ ht
  have hreg := exitRegProper hk hu hv hj ht
  have hτ : AEMeasurable (fun x : ExitPair U => τ x.1) J :=
    ht.1.1.comp_aemeasurable measurable_fst.aemeasurable
  have ho : AEMeasurable (oldObs τ) J :=
    hτ.prodMk (N22_1.aemeasurable_absolute measurable_fst (N22_1.exit_continuous hj) hτ)
  have hgeo : ∀ᵐ x ∂J, points (remWin τ x) = points U \ x.1.trace (τ x.1) :=
    hreg.mono fun _ hx => points_remWin_of_reg hx
  have hG' : GreenGiven J (cutG J τ) Prod.snd M (fun x => points (remWin τ x)) :=
    ⟨hG.1, hG.2.1, fun φ => (hG.2.2 φ).trans (hgeo.mono fun x hx => by simp only [hx])⟩
  have hres := greenGiven_residual (cutG J τ) (cutG_le J τ) measurable_snd.aemeasurable hG'
  refine ⟨M, cutMean_of_patch ⟨hG.1, hG.2.1⟩ ?_ ho inferInstance hreg ?_ ?_⟩
  · filter_upwards [hM] with x hx
    unfold actualMean
    rw [if_neg hu.2.2.2.1]
    exact hx
  · filter_upwards [hM, hreg, hgeo] with x hx hr hg
    have hDU : remWin τ x ≤ U := interior_subset.trans sdiff_subset
    exact N22_1.grounded_represents_harmonic (Seed.flow k 0 0) (τ x.1) hu.1.2 hDU hg
      hu.2.2.2.2 hr.2.1 hr.2.2.1 hx
  · intro E hE h0 _
    refine greenGiven_patch (fun φ => ?_) (cutG_le J τ) hE h0 hres
    exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).aemeasurable.sub
      ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hG.1)
end

end Items
end IGBlueprint.Lib.N27_1.Q025
