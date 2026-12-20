import IGBlueprint.Lib.N22_1PlaneAmbientLawCountable

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 LQGMetric InteractingSLE.GFF

/-- Countably many coordinate-combination identities give a single
almost-sure set of entire Gaussian conditional field laws. This is the
law needed for deterministic seam arguments at individual histories. -/
theorem plane_fiber_model_ae {Ω H : Type}
    [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
    {A : Ω→H} (K : Kernel H PlaneField) [IsMarkovKernel K]
    (M : Ω→PlaneField) (V : Ω→Window)
    (hV : ∀ᵐ x∂P,ZBAdmissible (V x))
    (hChar : ∀ φ : PlaneTest,∀ᵐ x∂P,
      (K (A x)).map (fun g=>g φ)=gaussianReal (M x φ)
        (greenCov (points (V x)) φ φ).toNNReal) :
    ∀ᵐ x∂P,∃ ν : Measure PlaneField,IsProbabilityMeasure ν ∧
      IsZBGFFExtOn (V x) ⊤ id ν ∧ K (A x)=ν.map (fun T=>T+M x) := by
  have h : ∀ᵐ x∂P,∀ c : CoordJ,
      (K (A x)).map (fun g=>g (comb ⊤ c))=gaussianReal (M x (comb ⊤ c))
        (greenCov (points (V x)) (comb ⊤ c) (comb ⊤ c)).toNNReal :=
    ae_all_iff.2 (fun c=>hChar (comb ⊤ c))
  filter_upwards [hV,h] with x hx h
  exact plane_gaussian_law_eq_of_comb hx (M x) h

end IGBlueprint.Lib.N22_1
