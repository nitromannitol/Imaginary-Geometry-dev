import IGBlueprint.Lib.N26_3_RaysMeas
import IGBlueprint.Lib.N26_3_MeshLimit
import IGBlueprint.Lib.N26_3_MeshCost
import IGBlueprint.Lib.N26_3_PredictLimit

/-! 26.3: the tests of the field are predicted by the rays. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem tests_of_rays {Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hd : denseList b.U z) (hs : SameField b k P z (fun _ => θ) h γ) :
    b.U = ⊤ ∨ (∀ᵐ x ∂P, ∀ i, divergent b.U (geometries b.U z (γ x) i)) →
    AEMeasurable (fun x => geometries b.U z (γ x)) P ∧
    ∀ φ : Test b.U, (b.U = ⊤ → resonant (Seed.flow k 0 0).r φ) →
      Predict P (fun x => geometries b.U z (γ x)) (fun x => cis (h x φ)) := by
  intro hx
  letI : IsProbabilityMeasure P := hs.2.2.1
  have hz := rays_meas hs hx
  refine ⟨hz, ?_⟩
  intro φ hr
  obtain ⟨d, M, hd0, ht, hm⟩ := mesh_limit hd φ
  refine predict_limit hz hs.2.2.2.1.1 (T := fun n => (M n).approx)
    (c := fun n => 3 * d n * (∫ y, |φ y|)) hm ?_ (fun n => mesh_cost hs hx hr (hd0 n) (M n))
  simpa using ((tendsto_const_nhds (x := (3:ℝ))).mul ht).mul_const (∫ y, |φ y|)

end IGBlueprint.Lib.N26_3
