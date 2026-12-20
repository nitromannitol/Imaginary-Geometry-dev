import IGBlueprint.S21Radial
import IGBlueprint.Lib.N35_2CoincidentField
import IGBlueprint.Lib.N21_2ReciprocalRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_2

/-- The chosen disk kernel supplies the finite-time conditional character
and martingale limits on a full-lifetime legal word. -/
theorem diskK_live_stops {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal) :
    let P := diskK q b C a
    IsProbabilityMeasure P ∧ P.map Prod.fst = radial q (b/Real.sqrt q) a ∧
      (∀ᵐ x ∂P, x.1 ∈ IGBlueprint.Lib.RadTransfer.Cont ∧ x.1.life = ⊤) ∧
      ∃ M : Radial → ℝ≥0 → DiskField, ∀ t : ℝ≥0,
        GreenGiven P (readSigma P (fun x : DiskPair => x.1.record a t)) Prod.snd
          (fun x => M x.1 t) (fun x => x.1.residual t) ∧
        FieldMartAt P (fun u x => x.1.innovation a q b u) (fun _ => (t:ℝ≥0∞))
          (fun x u => x.1.poisson u) (a.harmonic q C) (fun x => x.1.residual t) (fun x => M x.1 t) := by
  intro P
  have hK : DiskKernels q b C (diskK q b C) := Classical.epsilon_spec (n21_1 q b C hq).2
  have hP := hK.1.2 a ha.1
  have hC := (hK.2 a ha.1).1.1
  have hG : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, r∈IGBlueprint.Lib.RadTransfer.Cont ∧ r.life=⊤ := by
    filter_upwards [legal_radial_global (μ := b/Real.sqrt q) hq ha,
      ae_radial_live_cuts (μ := b/Real.sqrt q) hq ha.1 (legal_not_killed ha)] with r hr hcont
    exact ⟨hcont.1,hr.1⟩
  have hG' : ∀ᵐ x ∂P, x.1∈IGBlueprint.Lib.RadTransfer.Cont ∧ x.1.life=⊤ :=
    ae_of_ae_map measurable_fst.aemeasurable (hC.symm ▸ hG)
  obtain ⟨M,_,hM⟩ := (hK.2 a ha.1).2.2
  refine ⟨hP,hC,hG',M,fun t => ?_⟩
  have h := hM (fun _ => t) (radialRecordStop_const _ t)
  have he : P.restrict {x : DiskPair | (t:ℝ≥0∞)<x.1.life} = P :=
    Measure.restrict_eq_self_of_ae_mem (hG'.mono fun x hx => by simp [hx.2])
  change (GreenGiven (P.restrict {x : DiskPair | (t:ℝ≥0∞)<x.1.life}) _ _ _ _) ∧ _ at h
  rw [he] at h
  exact ⟨h.1,h.2.1⟩

end IGBlueprint.Lib.N35_2
