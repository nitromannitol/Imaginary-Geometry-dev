import IGBlueprint.Lib.PrintedP4OffNoRetraceOf
import IGBlueprint.Lib.N29_13FinNoSelf
import IGBlueprint.Lib.PrintedP4ConeBoundary
import IGBlueprint.Lib.PrintedP4CleanStretches

/-!
Theorem 1.9 of Imaginary Geometry IV with a conical singularity. No flow line started off the singularity retraces a
stretch of its past: the absence of forward arcs in the plane field gives it. With it, the two statements on shared
stretches which had it as a premise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.PrintedIV.Domain
open scoped Classical NNReal ENNReal Real

/-- **No forward common arc in the plane**: no stretch of a line off the singularity is traced
twice in the same direction. -/
theorem no_forward_arcs : NoForwardArcs := fun _ hk hG _ phi w hp hF =>
  IGBlueprint.Lib.N29_13Fin.noForward hk hG phi w hp hF

/-- A flow line started off the singularity does not run back along itself. -/
theorem off_graph_noRetrace_law : OffGraphNoRetraceStmt := offGraph_noRetrace_of no_forward_arcs

theorem off_graph_noRetrace : OffGraphNoRetrace := by
  intro b p u v hp hq hb h0 hu Ω _ P _ h hh
  have e := off_graph_noRetrace_law b p u v hp hq hb h0 hu
  rw [← hh.2] at e
  exact ae_of_ae_map hh.1 e

/-- `h - α arg - β log` with the singularity `0` inside the domain: the first line from `0`,
the second from another point or from `0`. -/
theorem theorem_1_9_cone_stretches (k α β : ℝ) (hk : flowing k) (hα : -chi k < α)
    (b : Background) (hb : b.fits (Seed.flow k α β)) (h0 : 0 ∈ points b.U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (θ₁ : ℝ) (γ₁ : Ω → Ray)
    (hh : HasLawOn P h b.law) (hγ : RaySample b (Seed.flow k α β) P 0 θ₁ h γ₁) :
    (∀ (u : ℂ) (θ₂ : ℝ), Complex.exp u ∈ points b.U →
      ∀ᵐ x ∂P, CleanPair (Passage.fromRay b.U 0 (γ₁ x) (Seed.flow k α β) θ₁)
        ((offGraph b (Seed.flow k α β) u (θ₂ * chi k) (h x)).passage)) ∧
    (∀ (θ₂ : ℝ) (γ₂ : Ω → Ray), RaySample b (Seed.flow k α β) P 0 θ₂ h γ₂ →
      ∀ᵐ x ∂P, CleanPair (Passage.fromRay b.U 0 (γ₁ x) (Seed.flow k α β) θ₁)
        (Passage.fromRay b.U 0 (γ₂ x) (Seed.flow k α β) θ₂)) := by
  refine theorem_1_9_cone_stretches_of k α β hk hα b hb h0 P h θ₁ γ₁ hh hγ fun u v hu => ?_
  obtain ⟨hp, -, -⟩ := IGBlueprint.n28_3 k α β hk hα
  exact off_graph_noRetrace_law b (Seed.flow k α β) u v hp hk.2 hb h0 hu

/-- **The line from a cone point inside and the line from the real line after the cut-off time**: every stretch
of the continued line which stays off
the real line, against the whole line from `z`. -/
theorem theorem_1_9_cone_boundary_continued {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k α β x θ θ' : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ' h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (hη : SingularLine k α β b x θ z P h η ζ)
    (ξ : Ω → ℝ≥0 → ℂ) (T : Ω → ℝ≥0∞) (hξ : GoesOn k α β b θ z P h η ζ ξ T) :
    ∀ᵐ ω ∂P,
      let a := Passage.fromRay (around hWin z) 0 (γ ω) (Seed.flow k α β) θ'
      ∀ B : Passage, B.I.OrdConnected →
        B.I ⊆ {q | 0 < q ∧ ENNReal.ofReal q < T ω ∧ 0 < (ξ ω q.toNNReal).im} →
        (∀ q ∈ B.I, B.pos q = ξ ω q.toNNReal - z) →
        CleanPair a B :=
  theorem_1_9_cone_boundary_continued_of_noRetrace off_graph_noRetrace P k α β x θ θ' z hk hα hz b
    hb h hlaw γ hγ η ζ hη ξ T hξ

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.off_graph_noRetrace_law
#print axioms IGBlueprint.PrintedIV.off_graph_noRetrace
#print axioms IGBlueprint.PrintedIV.theorem_1_9_cone_stretches
#print axioms IGBlueprint.PrintedIV.theorem_1_9_cone_boundary_continued
