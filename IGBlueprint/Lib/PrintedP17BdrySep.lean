import IGBlueprint.Lib.PrintedP17BdrySepLines
import IGBlueprint.Lib.PrintedP17End
import IGBlueprint.Lib.PrintedP4NoLeaving

/-!
IG IV (arXiv 1302.4738), Theorem 1.7, shared stretches in the half-plane: two flow lines of one field, each
started inside the half-plane or on the real line, at any two angles, do not leave a shared stretch while
the first stays in the half-plane.  This gives premises 3 and 6 of the end statement in `PrintedP17End`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV.Domain

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- Two lines from any two starts, at any two angles, do not leave a shared stretch in the half-plane. -/
theorem halfPlane_no_separate {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P h s₁ θ₁ A) (hB : IsLine k b P h s₂ θ₂ B) :
    ∀ᵐ ω ∂P, Follows QuantumZipper.H (A ω) (B ω) := by
  have hfar : ∀ᵐ ω ∂P, ∀ t ∈ (B ω).I, ∀ K : Set ℂ, IsCompact K → IsConnected K →
      K ⊆ QuantumZipper.H → (B ω).pos t ∈ K → ∃ T ∈ (B ω).I, t < T ∧ (B ω).pos T ∉ K := by
    cases s₂ with
    | inner w =>
      obtain ⟨γ, hγ, rfl⟩ := hB
      have hfit : (Background.proper hWin b.mean).fits (.flow k 0 0) :=
        ⟨.inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top,
          (IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb).1, rfl⟩,
          IGBlueprint.Lib.N4_1.isConnected_H, fun h => absurd h IGBlueprint.Lib.N25_6Fin.hWin_ne_top⟩
      exact (IGBlueprint.PrintedIV.NoSep.ae_ray_far hk hfit hγ).mono fun ω h1 => h1.2.2
    | bdry y =>
      obtain ⟨hr, X, hX, rfl⟩ := hB
      exact IGBlueprint.PrintedIV.NoSep.ae_line_far hk hb hh hX hr
  filter_upwards [noLeaving_halfPlane P k hk b hb h hh hlaw s₁ s₂ θ₁ θ₂ A B hA hB,
    ae_line_isPath P k hk b hb h hlaw s₁ θ₁ A hA, ae_line_isPath P k hk b hb h hlaw s₂ θ₂ B hB,
    hfar] with ω stay pa pb far
  intro u₀ u₁ v₀ v₁ hu hv h0 h1 h2 h3 heq U hU hlt hH
  exact IGBlueprint.PrintedIV.NoSep.lines_follow QuantumZipper.isOpen_H pa.ord pb.ord
    (fun q hq => locArc_of (pa.arc q hq)) (fun q hq => locArc_of (pb.arc q hq)) far stay
    hu hv h0 h1 h2 h3 heq hU hlt hH

/-- Premise 3 of the end of Theorem 1.7 holds. -/
theorem boundaryNoSeparate : BoundaryNoSeparate := by
  intro Ω _ P _ k hk b hb h hh hlaw x y θ₁ θ₂ A B hA hB
  exact halfPlane_no_separate P k hk b hb h hh hlaw (.bdry x) (.bdry y) θ₁ θ₂ A B hA hB

/-- Premise 6 of the end of Theorem 1.7 holds. -/
theorem mixedNoSeparate : MixedNoSeparate := by
  intro Ω _ P _ k hk b hb h hh hlaw z x θ₁ θ₂ A B hA hB
  filter_upwards [halfPlane_no_separate P k hk b hb h hh hlaw (.inner z) (.bdry x) θ₁ θ₂ A B hA hB,
    halfPlane_no_separate P k hk b hb h hh hlaw (.bdry x) (.inner z) θ₂ θ₁ B A hB hA] with ω h1 h2
  exact ⟨h1, h2⟩

end IGBlueprint.PrintedIV.Domain
