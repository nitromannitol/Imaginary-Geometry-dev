import IGBlueprint.Lib.N11_4ScwAsm

/-! # Node 11.4, the middle of a walk, `RecStep`: the cut

`RecStep`: with all gates shut the law of the stroke is a Borel function of `z.rf`, that is of the records of the middle and of the first walk, of the
crossing and of the path from there. The three parts which are left:
* `EdgeStep`: the last domain is bounded by what the records see;
* `OnceStep`: the launch point is one access of the domain of the state;
* `CodeStep`: up to what the reference sees, the states are a Borel family over an analytic set. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open Strand (Based)

variable {A : Scheme}

/-- The boundary of the domain of the state. -/
def Bdr (Φ : Strand A) (z : Pt) : Set Sph := (⋃ t, (flk Φ z.x z.y t).trace) ∪ z.P.trace

/-! ### The parts of `RecStep` -/

/-- With all gates shut the domain is bounded by what the records see. -/
def EdgeAt (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ) : Prop := ∀ g E, Gates Φ N₀ B₀ δ H g → N11_4Scw.Chain Φ N₀ B₀ N B δ g E →
  ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .idle →
    ∀ q ∈ closure (E 2 z).alt.d.region, q ∈ Bdr Φ z → Recs Φ z q

/-- **R1** (plane topology). -/
def EdgeStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop := AllCopies Adm i k p fun Φ => EdgeAt Φ

/-- The launch point of a state is one access of its domain. -/
def OnceAt (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (_N : ℕ) (_B _δ _H : ℝ) : Prop := ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .idle → ∀ v : ℝ, z.d.f (realPt v) = z.d.launch → v = 0

/-- **R2** (plane topology). -/
def OnceStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop := AllCopies Adm i k p fun Φ => OnceAt Φ

/-- The states which are about to draw a stroke are a Borel family over an analytic set, up to what the reference sees. -/
def CodeAt (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (_N : ℕ) (_B _δ _H : ℝ) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (V : Set Z) (s : Z → Pt), Ana V ∧ BorelPt V s ∧
    (∀ q ∈ V, Rdy Φ N₀ B₀ (s q) ∧ (s q).μ ≠ .idle) ∧ ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .idle → ∃ q ∈ V, (s q).rf Φ = z.rf Φ

/-- **R3** (measure). -/
def CodeStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop := AllCopies Adm i k p fun Φ => CodeAt Φ

end IGBlueprint.Lib.N11_4Sqf
