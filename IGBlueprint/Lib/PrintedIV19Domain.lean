import IGBlueprint.Lib.PrintedIV19
import IGBlueprint.Lib.PrintedP4Domain

/-!
# IG IV (arXiv 1302.4738), Theorem 1.9 in a simply connected domain other than the half-plane

`Chart`, `Start`, `IsLine` and `chart_field` are those of Lib/PrintedP4Domain: the lines are those of the
pulled back field, and starting points, times and crossings are read in the chart.

**Excluded case.** Two different starts on the boundary with
(angle at the right start) - (angle at the left start) ≥ π (`NarrowPair` fails). Above `π` "at most one
crossing" looks false; at `π` itself no claim is made either. No condition for the other pairs of starts.

Where this says less than the print besides:
* a crossing is counted only when one line passes from one side of the other to the other side at a single
  time: a passage through a shared stretch is not counted;
* the field with a conical singularity is not treated here. `theorem_1_9_cone` covers a first start at the
  singularity inside the domain and a second start inside it; no statement covers the second start on the
  boundary of the domain, or the singularity on the boundary;
* boundary data is piecewise constant in the chart, the lines aim at the point which goes with infinity, and
  that point is not a start;
* crossings are those of the lines in the chart; that their images under the chart cross the same number of
  times is not typed;
* only the crossing count is transferred (the print states merging for the plane only).

For two starts inside the domain no chart is needed: `theorem_1_9_inside` speaks about the field on the domain
itself. The lines here are images of lines in the half-plane.

The half-plane clauses with a start on the real line, `MixedCrossOnce` and `BoundaryCrossOnceNarrow`, are
hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV.Domain

/-- For two starts on the real line: the angle of the line from the right start exceeds the angle of the line
from the left start by less than `π`. No condition for the other pairs. -/
def NarrowPair (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) : Prop :=
  match s₁, s₂ with
  | .bdry x, .bdry y => (y < x → θ₁ < θ₂ + Real.pi) ∧ (x < y → θ₂ < θ₁ + Real.pi)
  | _, _ => True

/-- Two lines from the real line cross at most once, outside the excluded case. -/
def BoundaryCrossOnceNarrow (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x y θ φ : ℝ) (b : Steps), b.valid → NarrowPair (.bdry x) (.bdry y) θ φ →
  ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
  ∀ (X Y : Ω → Curve), BoundaryLine k b x θ P h X → BoundaryLine k b y φ P h Y →
  ∀ᵐ ω ∂P, ((boundaryPassage k θ (X ω)).crossPairs
    (boundaryPassage k φ (Y ω))).encard ≤ 1

/-- Theorem 1.9, at most one crossing, in the half-plane: two flow lines of one field, each from a point of
`H` or of `R`, outside the excluded case. -/
def CrossingHalfPlane : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ), flowing k →
    ∀ (b : Steps), b.valid → ∀ (h : Ω → HField),
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
    ∀ (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage), NarrowPair s₁ s₂ θ₁ θ₂ →
    IsLine k b P h s₁ θ₁ A → IsLine k b P h s₂ θ₂ B →
    ∀ᵐ ω ∂P, ((A ω).crossPairs (B ω)).encard ≤ 1

/-- The half-plane statement follows from the two clauses with a start on the real line; the case of two
starts inside is proved. -/
theorem crossingHalfPlane_of (hmixed : ∀ k, flowing k → MixedCrossOnce k)
    (hboundary : ∀ k, flowing k → BoundaryCrossOnceNarrow k) : CrossingHalfPlane := by
  intro Ω _ P _ k hk b hb h hgff hlaw s₁ s₂ θ₁ θ₂ A B hw hA hB
  cases s₁ with
  | inner z =>
    obtain ⟨γ, hγ, rfl⟩ := hA
    cases s₂ with
    | inner w =>
      obtain ⟨δ, hδ, rfl⟩ := hB
      have hne : hWin ≠ ⊤ := Lib.N25_6Fin.hWin_ne_top
      have hfit : (Background.proper hWin b.mean).fits (.flow k 0 0) :=
        ⟨Or.inl ⟨Lib.N6_4Fin.greenian_hWin, hne,
          fun z hz => (Lib.N25_6Fin.mean_spec hb).1 z hz, rfl⟩,
          Lib.N6_4Fin.isRegion_H.2, fun e => absurd e hne⟩
      have hlaw' : HasLawOn P h (Background.proper hWin b.mean).law := by
        have e : (Background.proper hWin b.mean).law = b.law := if_neg hne
        rw [e]; exact hlaw
      have hf : SameField (Background.proper hWin b.mean) k P ![z, w] ![θ₁, θ₂] h
          (fun ω => ![γ ω, δ ω]) := by
        refine ⟨hk, hfit, inferInstance, hlaw', fun i => ?_⟩
        fin_cases i
        · simpa using hγ
        · simpa using hδ
      filter_upwards [n29_11 (Background.proper hWin b.mean) k P ![z, w] ![θ₁, θ₂] h _ hf] with ω hω
      exact hω
    | bdry y =>
      obtain ⟨-, Y, hY, rfl⟩ := hB
      filter_upwards [hmixed k hk P y θ₁ θ₂ z b hb h hgff hlaw γ hγ Y hY] with ω hω
      exact hω.1
  | bdry x =>
    obtain ⟨-, X, hX, rfl⟩ := hA
    cases s₂ with
    | inner w =>
      obtain ⟨δ, hδ, rfl⟩ := hB
      filter_upwards [hmixed k hk P x θ₂ θ₁ w b hb h hgff hlaw δ hδ X hX] with ω hω
      exact hω.2
    | bdry y =>
      obtain ⟨-, Y, hY, rfl⟩ := hB
      exact hboundary k hk P x y θ₁ θ₂ b hb hw h hgff X Y hX hY

/-- **Theorem 1.9, at most one crossing, in a simply connected domain**, outside the excluded case. It follows
from the statement in the half-plane, taken as a hypothesis. -/
theorem theorem_1_9_domain (half : CrossingHalfPlane) (c : Chart) (hc : c.good) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k)
    (b : Steps) (hb : b.valid) (h : Ω → Fld c.D)
    (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b)))
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage) (hw : NarrowPair s₁ s₂ θ₁ θ₂)
    (hA : IsLine k b P (fun ω => c.pull k (h ω)) s₁ θ₁ A)
    (hB : IsLine k b P (fun ω => c.pull k (h ω)) s₂ θ₂ B) :
    ∀ᵐ ω ∂P, ((A ω).crossPairs (B ω)).encard ≤ 1 := by
  obtain ⟨h1, h2⟩ := chart_field c hc k b hb P h hm hlaw
  exact half P k hk b hb _ h2 h1 s₁ s₂ θ₁ θ₂ A B hw hA hB

end IGBlueprint.PrintedIV.Domain
