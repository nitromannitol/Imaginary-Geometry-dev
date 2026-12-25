import IGBlueprint.Lib.PrintedP4Every
import IGBlueprint.Lib.PrintedP4SharedProof

/-!
Theorem 1.9 of Imaginary Geometry IV, shared stretches: two flow lines of one field, each started inside the
domain or on the real line, do not separate after running together, in the half-plane and in a simply connected
domain.  It follows from the interaction rule at every common point (Theorem 1.7) and local arcs of the lines.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE

namespace IGBlueprint.PrintedIV.Domain

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.P4K4
open IGBlueprint.PrintedIV.Assembly

/-- A flow line has a local arc at every time, and its times form an interval. -/
theorem ae_line_isPath {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField) (hlaw : HasLawOn P h b.law)
    (s : Start) (θ : ℝ) (A : Ω → Passage) (hA : IsLine k b P h s θ A) :
    ∀ᵐ ω ∂P, IsPath (A ω) := by
  cases s with
  | inner z =>
    obtain ⟨γ, hγ, rfl⟩ := hA
    have hF := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
      (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
      (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hγ
    filter_upwards [hF] with ω hf
    exact hf.isPath
  | bdry x =>
    filter_upwards [ae_boundary_line_fresh P k hk b hb h hlaw x θ A hA] with ω ha
    exact ha.2.1

/-- **Theorem 1.9, shared stretches, in the half-plane.** -/
theorem noLeaving_halfPlane {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hg : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P h s₁ θ₁ A) (hB : IsLine k b P h s₂ θ₂ B) :
    ∀ᵐ ω ∂P, NoLeaving QuantumZipper.H (A ω) (B ω) := by
  filter_upwards [interaction_every_halfPlane P k hk b hb h hg hlaw s₁ s₂ θ₁ θ₂ A B hA hB,
    ae_line_isPath P k hk b hb h hlaw s₁ θ₁ A hA, ae_line_isPath P k hk b hb h hlaw s₂ θ₂ B hB]
    with ω hr pa pb
  refine noLeavingOfRule k QuantumZipper.H (A ω) (B ω) ?_ pa.ord pb.ord pa.arc pb.arc ?_
  · exact isOpen_lt continuous_const Complex.continuous_im
  · intro s hs t ht he hH
    exact hr s t ⟨pa.arc s hs, pb.arc t ht, he⟩ hH

/-- The same in a simply connected domain: times and common points are those of the chart. -/
theorem noLeaving_domain (c : Chart) (hc : c.good) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → Fld c.D) (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b)))
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P (fun ω => c.pull k (h ω)) s₁ θ₁ A)
    (hB : IsLine k b P (fun ω => c.pull k (h ω)) s₂ θ₂ B) :
    ∀ᵐ ω ∂P, NoLeaving QuantumZipper.H (A ω) (B ω) := by
  obtain ⟨hlaw', hh⟩ := chart_field c hc k b hb P h hm hlaw
  exact noLeaving_halfPlane P k hk b hb _ hh hlaw' s₁ s₂ θ₁ θ₂ A B hA hB

end IGBlueprint.PrintedIV.Domain
