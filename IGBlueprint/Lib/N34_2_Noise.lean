import IGBlueprint.Lib.N34_2_Stopping
import IGBlueprint.Lib.N34_2_Center

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib

/-- Card 21: the driver of a pair with the dyadic transforms is a filtered Brownian motion. -/
theorem Noise {p : Seed} (hp : p.good) (w : CircleWord) (M : Measure DiskPair)
    [IsProbabilityMeasure M]
    (hc : w.legal ∧
      M.map Prod.snd = gffLaw dWin (w.harmonic p.q (p.C+p.P)) ∧
      ∀ᵐ x ∂M, let r := x.1
        w = CircleWord.reciprocal (r.W 0) (r.V 0 0) p.ρ ∧
        r.frozen w ∧ r.life = ⊤ ∧
        separatorODE (Ici 0) (fun t : ℝ => r.W t.toNNReal) (fun t : ℝ => r.V 0 t.toNNReal) ∧
        LocallyBoundedVariationOn (fun t : ℝ => r.V 0 t.toNNReal) (Ici 0))
    (ht : ∀ m n : ℕ, let t := (m:ℝ≥0)/(n+1)
      ProjectionTest M (readSigma M (fun x : DiskPair => x.1.record w t)) (fun x : DiskPair => x.2)
        0 (fun x : DiskPair => x.1.dom t) ∧
      ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom t →
        condExp (readSigma M (fun x : DiskPair => x.1.record w t)) M (fun y => cis (y.2 φ)) x =
          charGaussian (against (x.1.survivorMean w p.q p.b (p.C+p.P) t) φ)
            (greenCov (x.1.dom t) φ φ)) :
    ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair),
      Adapted F (fun t x => x.1.past t) ∧
      InteractingSLE.IsFilteredBrownianReal F (fun t : ℝ≥0 => fun x : DiskPair =>
        (x.1.W t - x.1.W 0 + p.ρ/2*(x.1.V 0 t - x.1.V 0 0))/Real.sqrt p.q - p.b*t) M := by
  have hcont : ∀ᵐ x ∂M, Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) := by
    filter_upwards [hc.2.2] with x hx
    exact ⟨hx.2.1.1, hx.2.1.2.1⟩
  have h19 : ∀ t : ℝ≥0, ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom t →
      condExp (readSigma M (fun x : DiskPair => x.1.record w t)) M (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean w p.q p.b (p.C+p.P) t) φ)
          (greenCov (x.1.dom t) φ φ) := by
    intro t φ
    have hτ : RecordStop (M.map Prod.fst) Radial.past (fun _ => t) :=
      ⟨aemeasurable_const, fun s =>
        ⟨{_r | t ≤ s}, @MeasurableSet.const _ (observed (fun r : Radial => r.past s)) (t ≤ s),
          ae_of_all _ fun _ => Iff.rfl⟩⟩
    exact (Stopping w M hcont ht (fun _ => t) hτ).2 φ
  exact noise_of_center p M (hcont.mono fun x hx => ⟨hx.1, hx.2 0⟩)
    (center_of_stop p w M (hc.2.2.mono fun x hx => ⟨hx.1, hx.2.1⟩) h19)

end IGBlueprint.Lib.N34_2
