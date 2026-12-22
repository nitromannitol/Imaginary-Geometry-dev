import IGBlueprint.Lib.N27_5FinMark
import IGBlueprint.Lib.N27_5FinRecB
import IGBlueprint.Lib.N28_2FinHyp

/-!
# Node 27.5: the parts of `ConicPath`

`HelpedC`: every new stretch of a curve is followed by short passages of a list. `FamHelped`: this holds for the
curves of the kernel `cl` and the other rays of an ordinary family. `HelpGeo`: represented stretches and
`HelpedC` give short helpers `HelpP`. `RepMeas`: representations are measurable. `ConicHits`: the fresh arcs of a
ray of an arbitrary seed are represented given the field. `ConicPathG`: short helpers, in general windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N43_1Fin (RepF New Pair Basis)

/-- **Every new stretch of the curve `e` is followed by short passages of the list `f`.** -/
def HelpedC (f : ℕ → Passage) (e : Curve) : Prop :=
  ∀ t t', 0 < t → t < t' → t' ≤ 1 → New e.rep t t' → ∀ u, t < u → u < t' → ∀ O : Set ℂ, IsOpen O →
    e.run t ∈ pt '' O → ∃ i, ∃ s ∈ Ioo t u, ∃ α β, (f i).freshInterval α β ∧
      e.part s t' = arc (f i).pos α β ∧ (f i).earlier α ⊆ O ∧
      Disjoint (pt '' ((f i).pos '' ((f i).I ∩ Iio α))) (e.run '' Icc 0 t')

/-- **The curves of the conditional law are helped by the family.** -/
def FamHelped (k : ℝ) : Prop :=
  ∀ {V : Window} {m : ℂ → ℝ} {Λ : Measure (Std V)} {z : ℕ → ℂ} {φ : ℝ},
    OrdinaryFamily (.proper V m) k Λ z (fun _ => φ) Prod.fst raysOf → denseList V z →
    ∀ w : Window × Window, Pair (points V) w → ∀ j, z j ∈ points w.1 →
      ∀ᵐ s ∂Λ, ∀ᵐ e ∂cl (.flow k 0 0) (z j) (φ * (Seed.flow k 0 0).σ) w.1 w.2 (restrictField w.2 s.1),
        HelpedC (fun i => Passage.ray V (z i) (raysOf s i) k φ) e

/-- **From represented stretches to short helpers.** -/
def HelpGeo : Prop :=
  ∀ (a : Passage) (f : ℕ → Passage) (α β : ℝ), IsPath a → (∀ i, IsPath (f i)) →
    (∀ r v, α < r → v < β → a.freshInterval r v → ∀ O : Set ℂ, IsOpen O → a.pos r ∈ O →
      ∃ e, RepF (pt '' O) (arc a.pos r v) e ∧ HelpedC f e) → HelpP a f α β

/-- **Representations are measurable.** -/
def RepMeas : Prop :=
  ∀ O : Set ℂ, IsOpen O → MeasurableSet {y : Curve × Curve | RepF (pt '' O) y.1 y.2}

/-- **Fresh arcs of a ray of an arbitrary seed are represented given the field.** -/
def ConicHits (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (O : Window) (l : Sheet), IsProbabilityMeasure P → OnSheet P k b p θ h γ O l →
    ∀ (V : Window) (q : ℕ → ℂ) {ι : Type} [Countable ι] (w : ι → Window × Window), O ≤ V → denseList V q →
      Basis (points V) w → ∀ (m : ℤ) (φ : ℝ), -θ * p.σ - m * p.r = -φ * chi k →
    ∀ᵐ x ∂P, ∀ (c : ℂ) (ρ : ℝ), Metric.ball c ρ ⊆ points O → ∀ α β, let a := Passage.fromRay b.U l.z (γ x) p θ m
      α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ Metric.ball c ρ → (∀ s ∈ Icc α β, l.marked b.U (γ x) s m) →
        ∀ r v, α < r → v < β → a.freshInterval r v → ∀ O' D : Set ℂ, IsOpen O' → IsOpen D → a.pos r ∈ O' →
          a.pos '' Icc r v ⊆ D → D ⊆ points O →
            HitsK (.flow k 0 0) (φ * (Seed.flow k 0 0).σ) q w (l.field O p (h x)) O' D (arc a.pos r v)

/-- **Short ordinary helpers of a ray of an arbitrary seed, as paths, in general windows**, for arcs in
a disc. -/
def ConicPathG (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (O : Window) (l : Sheet) (V : Window) (Λ : Measure (Std V)) (z : ℕ → ℂ) (φ : ℝ)
    (κ : Kernel (Fld O) (Std V)), IsProbabilityMeasure P → OnSheet P k b p θ h γ O l →
    OrdinaryFamily (.proper V 0) k Λ z (fun _ => φ) Prod.fst raysOf → denseList V z → O ≤ V →
    (P.map fun x => l.field O p (h x)) ≪ (Λ.map fun e => restrictField O e.1) → IsMarkovKernel κ →
    (Λ.map fun e => (restrictField O e.1, e)) = (Λ.map fun e => restrictField O e.1) ⊗ₘ κ →
    ∀ m : ℤ, -θ * p.σ - m * p.r = -φ * chi k →
    ∀ᵐ x ∂P, ∀ᵐ e ∂κ (l.field O p (h x)), ∀ (c : ℂ) (ρ : ℝ), Metric.ball c ρ ⊆ points O → ∀ α β,
      let a := Passage.fromRay b.U l.z (γ x) p θ m
      α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ Metric.ball c ρ → (∀ s ∈ Icc α β, l.marked b.U (γ x) s m) →
        HelpP a (fun i => Passage.ray V (z i) (raysOf e i) k φ) α β

end IGBlueprint.Lib.N27_5Fin
