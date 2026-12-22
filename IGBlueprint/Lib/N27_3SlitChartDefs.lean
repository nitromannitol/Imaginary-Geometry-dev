import IGBlueprint.Lib.N27_3SlitDefs
import IGBlueprint.Lib.N27_3PanelDefs

/-! The four pieces of the slit reading of node 27.3: `SlitCharts` (normalized charts of the
slit disks), `Calibrated` (argument calibrated by the datum), `SlitTransition` (listed opening
coordinates of one ray) and `SlitTransfer` (a universal reader after every exit).  The reading
near the tip is `SlitChartNear`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- A countable list of opening coordinates `(z, R, x)` and of nests in them. -/
abbrev Listing := ℕ → (ℂ × ℝ × ℝ) × Nest

/-- The calibrated flank data of one ray at launch `τ`, with chart `Φ - z` and argument `α + θ`. -/
def Flank (k : ℝ) (z : ℂ) (θ : ℝ) (e : PlaneRay) (τ : ℝ) (Φ : SphereMap) (α : ℂ → ℝ) : Prop :=
  ∃ (g : ℂ → ℝ) (j : ℤ) (ρ : ℝ), LaunchFlank e τ k (fun w => localCoord Φ w - z) g j ρ ∧
    ∀ w ∈ H, g w + j * fullTurn = α w + θ

/-- Listed opening coordinates of the ray in which its own field on `N` is the slit field. -/
def Reach (k : ℝ) (L : Listing) (d : Background) (z : ℂ) (θ : ℝ) (e : PlaneRay) (τ : ℝ)
    (Φ : SphereMap) (α : ℂ → ℝ) (N : Nest) (a : Passage) (σ : ℝ)
    (V : Window) : Prop :=
  ∃ (n : ℕ) (φ : SphereMap) (β : ℂ → ℝ),
    let p := Seed.flow k 0 0
    let o : Opening := ⟨e.lifted p.ρ τ, (L n).1.1, (L n).1.2.1, (L n).1.2.2⟩
    let M := (L n).2
    let B : Launch := ⟨o.word, φ, β⟩
    o.usable M ∧ o.unforced ∧ baseLaunch.matchesOn M k o.model ∧
    MapsTo (localCoord (e.inv τ) ∘ o.f) (closure (points M.outer.inside)) (points V) ∧
    B.valid N ∧ baseLaunch.matchesOn N k B ∧
    MapsTo (localCoord φ) (closure (points N.outer.inside)) (closure (points M.inner.inside)) ∧
    (∀ w ∈ onSphere N.outer.inside,
      φ w = pt (o.inv (e.jCoord τ (value (Φ w) - z)))) ∧
    ∀ h : Fld d.U,
      let y := o.fromExit M p τ (e, moveField (around d.U z) z (θ * p.σ) h)
      coordField N.middle.inside (localCoord φ) β (chi k) y.2
          = coordField N.middle.inside (localCoord Φ) α (chi k) h ∧
        B.segment N y.1 = slitSegment ⟨Word.bare, Φ, α⟩ N (a.piece τ σ)

/-- Piece A: measurable normalized charts of the slit disks. -/
def SlitCharts : Prop :=
  ∃ Φ : SlitCode → Curve → SphereMap,
    (∀ (c : SlitCode) (a : Passage) (r : ℚ) (u τ σ : ℝ), Cut a c r u τ σ →
      ∃ α : ℂ → ℝ, SlitChartOf c ⟨Word.bare, Φ c (a.piece u τ), α⟩ a u τ) ∧
    ∀ c, Measurable fun p : Curve × ℂ => localCoord (Φ c p.1) p.2

/-- Piece B: the argument calibration depends only on the datum, and every ray has flank data. -/
def Calibrated (k : ℝ) : Prop :=
  ∀ Φ : SlitCode → Curve → SphereMap,
    (∀ (c : SlitCode) (a : Passage) (r : ℚ) (u τ σ : ℝ), Cut a c r u τ σ →
      ∃ α : ℂ → ℝ, SlitChartOf c ⟨Word.bare, Φ c (a.piece u τ), α⟩ a u τ) →
    ∃ α : SlitCode → Datum → ℂ → ℝ,
      (∀ (c : SlitCode) (a : Passage) (r : ℚ) (u τ σ : ℝ), Cut a c r u τ σ →
        ∃ b : ℝ, Lift H (localCoord (Φ c (a.piece u τ)))
          (fun w => α c (datum k a u τ) w + b)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
        (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
        OrdinaryFamily d k P z θ h γ → ∀ c : SlitCode, c.clear (points d.U) z →
        ∀ᵐ x ∂P, ∀ (i : Fin 2) (r : ℚ) (u τ σ : ℝ),
          let a := Passage.ray d.U (z i) (γ x i) k (θ i)
          Cut a c r u τ σ → ∃ n : ℕ, τ < Ray.endTime (around d.U (z i)) (γ x i) n ∧
            Flank k (z i) (θ i) (γ x i n) τ (Φ c (a.piece u τ)) (α c (datum k a u τ))

/-- Piece C: transition from the slit chart to listed opening coordinates of one ray. -/
def SlitTransition (k : ℝ) : Prop :=
  ∃ L : Listing,
    ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily d k P z θ h γ → ∀ c : SlitCode, c.clear (points d.U) z →
      ∀ᵐ x ∂P, ∀ (i : Fin 2) (r : ℚ) (u τ σ : ℝ) (n : ℕ) (Φ : SphereMap) (α : ℂ → ℝ),
        let a := Passage.ray d.U (z i) (γ x i) k (θ i)
        Cut a c r u τ σ → τ < Ray.endTime (around d.U (z i)) (γ x i) n →
        SlitChartOf c ⟨Word.bare, Φ, α⟩ a u τ → Flank k (z i) (θ i) (γ x i n) τ Φ α →
        ∃ m : ℕ, τ < Ray.endTime (around d.U (z i)) (γ x i) m ∧
          σ ≤ Ray.endTime (around d.U (z i)) (γ x i) m ∧
          ∃ ρ > 0, ∀ N : Nest, N.valid → N.outer.flat ⊆ Ioo (-ρ) ρ →
            Reach k L d (z i) (θ i) (γ x i m) τ Φ α N a σ
              (exhauster (around d.U (z i)) m)

/-- Piece E: a universal reader of one nest reads the slit field after every exit. -/
def SlitTransfer (k : ℝ) : Prop :=
  ∀ (L : Listing) (Φ : SlitCode → Curve → SphereMap),
    (∀ c, Measurable fun p : Curve × ℂ => localCoord (Φ c p.1) p.2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily d k P z θ h γ → ∀ N : Nest, N.valid →
      ∀ G : Fld N.middle.inside → Curve, Measurable G →
      (∀ B : Launch, B.valid N → baseLaunch.matchesOn N k B →
        ∀ᵐ p ∂paired k B.word, G (B.localField N k p.2) = B.segment N p.1) →
      ∀ c : SlitCode, c.clear (points d.U) z →
      ∀ᵐ x ∂P, ∀ (i : Fin 2) (r : ℚ) (u τ σ : ℝ) (n : ℕ) (α : ℂ → ℝ),
        let a := Passage.ray d.U (z i) (γ x i) k (θ i)
        Cut a c r u τ σ → τ < Ray.endTime (around d.U (z i)) (γ x i) n →
        Reach k L d (z i) (θ i) (γ x i n) τ (Φ c (a.piece u τ)) α N a σ
            (exhauster (around d.U (z i)) n) →
          G (coordField N.middle.inside (localCoord (Φ c (a.piece u τ))) α (chi k) (h x))
            = slitSegment ⟨Word.bare, Φ c (a.piece u τ), α⟩ N (a.piece τ σ)

/-- The reading of the continuation near the tip. -/
def SlitChartNear (k : ℝ) : Prop :=
  ∃ Φ : SlitCode → Datum → Launch,
    (∀ (c : SlitCode) (a : Passage) (r : ℚ) (u τ σ : ℝ), Cut a c r u τ σ →
      SlitChartOf c (Φ c (datum k a u τ)) a u τ) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily d k P z θ h γ → ∀ N : ℕ → Nest, (∀ m, (N m).valid) → ∀ c : SlitCode,
      c.clear (points d.U) z →
      ∃ G : ℕ → Datum → Fld d.U → Curve,
        ∀ᵐ x ∂P, ∀ (i : Fin 2) (r : ℚ) (u τ σ : ℝ),
          let a := Passage.ray d.U (z i) (γ x i) k (θ i)
          Cut a c r u τ σ → ∃ ρ > 0, ∀ m, (N m).outer.flat ⊆ Ioo (-ρ) ρ →
            G m (datum k a u τ) (h x) =
              slitSegment (Φ c (datum k a u τ)) (N m) (a.piece τ σ)

end IGBlueprint.Lib.N27_3
