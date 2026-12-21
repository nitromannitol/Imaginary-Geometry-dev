import IGBlueprint.DiskMean
import IGBlueprint.Lib.N21_1DiskKernelsAll

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- The joint kernel indexed by an ordered lifted state. Each fiber
uses one version of the ambient mean for all the indicated stops. -/
def DiskKernels (q b C : ℝ) (L : CircleWord → Measure DiskPair) :=
  ProbKernelOn {a | a.ordered} L ∧
  ∀ a : CircleWord, a.ordered →
    let P := L a
    let μ := b/Real.sqrt q
    Coupling P (radial q μ a) (gffLaw dWin (a.harmonic q C)) ∧
    GFF P (fun x => a.absolute q b x.2) (a.harmonic q C + insertion (a.strength q) b) ∧
    ∃ M : Radial → ℝ≥0 → DiskField,
      (∀ᵐ r ∂radial q μ a, r.sealedMeans a q b C (M r)) ∧
      ∀ τ : Radial → ℝ≥0, RecordStop (radial q μ a) Radial.past τ →
        let ν := P.restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life}
        let H := fun x : DiskPair => x.1.record a (τ x.1)
        let A := fun x : DiskPair => x.1.residual (τ x.1)
        let m := fun x : DiskPair => M x.1 (τ x.1)
        GreenGiven ν (readSigma ν H) Prod.snd m A ∧
        FieldMartAt ν (fun t x => x.1.innovation a q b t)
          (fun x => τ x.1) (fun x => x.1.poisson) (a.harmonic q C) A m ∧
        Given ν H (fun x => (x.1.rest (τ x.1),
          x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2)) (fun z => L z.2.2)

def diskK (q b C : ℝ) := Classical.epsilon (DiskKernels q b C)

/-- 21.1. Absolute radial coupling, including an initial threshold
and the ambient conditional character even on a space-filling piece. -/
theorem n21_1 (q b C : ℝ) (hq : 0 < q) :
    (∀ a : CircleWord, a.ordered →
      let μ := b/Real.sqrt q
      a.boundary q C ∧ (∃! ν, RadialLaw q μ a ν) ∧
      RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a, r.valid ∧ (r.life = 0 ↔ a.killed)) ∧
    ∃ L, DiskKernels q b C L := by
  refine ⟨?_,Lib.N21_1Pair.exists_diskKernels_all q b C hq⟩
  intro a ha
  exact ⟨Lib.N21_1.boundary a q C,Lib.N21_1Pair.existsUnique_radialLaw_all hq ha,
    Lib.N21_1Pair.radialStrong_all hq a,Lib.N21_1Pair.radialMarkov_all hq ha,
    Lib.N21_1Pair.ae_radial_valid_all hq ha⟩

end IGBlueprint
