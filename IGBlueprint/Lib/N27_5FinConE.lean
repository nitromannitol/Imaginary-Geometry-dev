import IGBlueprint.Lib.N27_5FinCon
import IGBlueprint.Lib.N27_3K8Ref

/-!
# Node 27.5, the conic side: the statement for stopped rays

`CRel`: the arcs of a stopped ray after a new tip, in a disc and off the past, are represented given the field. It is
a relation between a field seen from the seed and a stopped ray. `ExitHits`: it holds for almost every plane pair.
`ConicHitsQ`: the fresh arcs of a passage between rational times are represented given the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N43_1Fin (Basis)

/-- The field on the sheet `l` in the window `B`, with the constant of the deck index `m`, from a field `f` seen from
the seed. -/
def sheetF (p : Seed) (l : Sheet) (m : ℤ) (B : Window) {W : Window} (f : Fld W) : Fld B :=
  l.field B p (moveField B (-l.z) 0 f : Fld B) + regular B (fun _ => m * p.r)

/-- **The arcs after a new tip are represented**, for a field `f` seen from the seed `l.z` and a stopped ray `e`. -/
def CRel {ι : Type} (k : ℝ) (p : Seed) (V : Window) (l : Sheet) (m : ℤ) (q : ℕ → ℂ) (w : ι → Window × Window)
    (s : ℝ) (c : ℂ) (ρ : ℝ) {W : Window} (f : Fld W) (e : PlaneRay) : Prop :=
  s ≤ e.exitTime V → (∀ u < s, e.η u ≠ e.η s) → e.η s ∈ Metric.ball (c - l.z) ρ →
    l.log (e.η s + l.z) = deck m (e.tipLog s) →
    ∀ r v : ℚ, s < r → (r : ℝ) < v → v ≤ e.exitTime V →
      (∀ y ∈ Ioc s (v : ℝ), e.η y ∈ Metric.ball (c - l.z) ρ ∧ e.η y ∉ e.trace s) →
      ∀ O' D : Set ℂ, IsOpen O' → IsOpen D → e.η r + l.z ∈ O' → (∀ y ∈ Icc (r : ℝ) v, e.η y + l.z ∈ D) →
        D ⊆ Metric.ball c ρ → HitsK (.flow k 0 0) 0 q w (sheetF p l m (ballWin c ρ) f) O' D
          (arc (fun y => e.η y + l.z) r v)

/-- **The relation for almost every plane pair.** -/
def ExitHits (k : ℝ) : Prop :=
  ∀ {p : Seed}, p.good → p.q = k → ∀ {V O N : Window} (l : Sheet), (0 : ℂ) ∈ points V → IsConnected (points V) →
    insideCompactly V (around O l.z) → IsCompact (closure (points (around O l.z))) →
    ∀ (q : ℕ → ℂ) {ι : Type} [Countable ι] (w : ι → Window × Window), denseList N q → Basis (points N) w →
    ∀ (m : ℤ) (s : ℚ) (c : ℂ) (ρ : ℝ), Metric.ball c ρ ⊆ points N →
      closure (Metric.ball (c - l.z) ρ) ⊆ points V → (0 : ℂ) ∉ Metric.ball (c - l.z) ρ → l.over (ballWin c ρ) →
        N27_3K8.RefAe p V (around O l.z) (CRel k p V l m q w s c ρ)

/-- **Fresh arcs of a ray of an arbitrary seed between rational times are represented given the field.** -/
def ConicHitsQ (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (O : Window) (l : Sheet), IsProbabilityMeasure P → OnSheet P k b p θ h γ O l →
    ∀ (V : Window) (q : ℕ → ℂ) {ι : Type} [Countable ι] (w : ι → Window × Window), O ≤ V → denseList V q →
      Basis (points V) w → ∀ (m : ℤ) (φ : ℝ), -θ * p.σ - m * p.r = -φ * chi k →
    ∀ᵐ x ∂P, ∀ (c : ℂ) (ρ : ℝ), Metric.ball c ρ ⊆ points O → ∀ α β, let a := Passage.fromRay b.U l.z (γ x) p θ m
      α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ Metric.ball c ρ → (∀ s ∈ Icc α β, l.marked b.U (γ x) s m) →
        ∀ r v : ℚ, α < r → (v : ℝ) < β → a.freshInterval r v → ∀ O' D : Set ℂ, IsOpen O' → IsOpen D →
          a.pos r ∈ O' → a.pos '' Icc (r : ℝ) v ⊆ D → D ⊆ Metric.ball c ρ →
            HitsK (.flow k 0 0) (φ * (Seed.flow k 0 0).σ) q w (l.field O p (h x)) O' D (arc a.pos r v)

end IGBlueprint.Lib.N27_5Fin
