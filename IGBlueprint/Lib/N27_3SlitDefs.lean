import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N27_3_FirstRule

/-!
# Node 27.3: definitions for the continuation from a common slit (one ray at a time)
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

variable {k : ℝ}

/-- A disk with rational centre and radius. -/
structure QDisk where
  x : ℚ
  y : ℚ
  r : ℚ
deriving Countable

def QDisk.disk (d : QDisk) : Set ℂ := ball (⟨d.x, d.y⟩ : ℂ) d.r

def QDisk.center (d : QDisk) : ℂ := ⟨d.x, d.y⟩

/-- The outer disk `Δ`, the inner disk `δ` of the tip and a disk picking the side of the slit on
which the passage continues. -/
structure SlitCode where
  out : QDisk
  inn : QDisk
  side : QDisk
deriving Countable

/-- The domain of the chart: the component of `Δ` minus the slit which holds the side disk. -/
def SlitCode.dom (c : SlitCode) (K : Set ℂ) : Set ℂ :=
  connectedComponentIn (c.out.disk \ K) c.side.center

/-- `Δ` lies in the ambient window and misses both seeds. -/
def SlitCode.clear (c : SlitCode) (U : Set ℂ) (z : Fin 2 → ℂ) : Prop :=
  closure c.out.disk ⊆ U ∧ ∀ i, z i ∉ closure c.out.disk

/-- A passage first meets `Δ` at `u`; before that it stays away from it.  It may leave `Δ` and
come back until the tip `τ`, the first exit of `δ` after the rational cursor `r`.  After the tip
it stays in `Δ` until `σ`, on the side of the slit named by `side`.  `[u,σ]` is a simple arc. -/
structure Cut (a : Passage) (c : SlitCode) (r : ℚ) (u τ σ : ℝ) : Prop where
  ur : u < r
  rτ : (r : ℝ) < τ
  τσ : τ < σ
  mem : σ ∈ a.I
  inner : ∀ x ∈ Ico (r : ℝ) τ, a.pos x ∈ c.inn.disk
  tip : a.pos τ ∉ c.inn.disk
  sub : closure c.inn.disk ⊆ c.out.disk
  entry : a.pos u ∉ c.out.disk
  outer : ∀ x ∈ Ico τ σ, a.pos x ∈ c.out.disk
  exit : a.pos σ ∉ c.out.disk
  before : ∀ x ∈ a.I, x < u → a.pos x ∉ closure c.out.disk
  simple : InjOn a.pos (Icc u σ)
  cont : ContinuousOn a.pos (Icc u σ)
  sideR : (0 : ℝ) < c.side.r
  sideFree : c.side.disk ⊆ c.out.disk \ a.pos '' Icc u τ
  after : a.pos '' Ioo τ σ ⊆ c.dom (a.pos '' Icc u τ)
  hit : a.pos u ∈ closure c.out.disk

/-- The slit: the piece up to the tip and the heights along it. -/
abbrev Datum := Curve × Set (ℂ × ℂ × ℝ)

def datum (k : ℝ) (a : Passage) (u τ : ℝ) : Datum :=
  (a.piece u τ, {w | ∃ p q, u ≤ p ∧ p < q ∧ q ≤ τ ∧
    w = (a.pos p, a.pos q, a.offset + chi k * a.arg p q)})

/-- A normalized chart of the slit disk, with the tip at zero.  `A.embed` is the chart and
`A.arg` its argument calibrated by the heights; `A.word` is not used. -/
structure SlitChartOf (c : SlitCode) (A : Launch) (a : Passage) (u τ : ℝ) : Prop where
  holo : DifferentiableOn ℂ (localCoord A.embed) H
  bij : BijOn (localCoord A.embed) H (c.dom (a.pos '' Icc u τ))
  cont : ContinuousOn A.embed (closure half)
  zero : A.embed (pt 0) = pt (a.pos τ)
  fin : ∀ w ∈ H, A.embed (pt w) = pt (localCoord A.embed w)
  tipOnly : ∀ x ∈ closure half, A.embed x = pt (a.pos τ) → x = pt 0
  lift : ∃ b : ℝ, Lift H (localCoord A.embed) (fun w => A.arg w + b)

/-- The nest is small enough for the chart: its flat goes into the slit near the tip. -/
def Adapted (N : Nest) (A : Launch) (a : Passage) (u τ : ℝ) : Prop :=
  ∀ x ∈ N.outer.flat, A.embed (realPt x) ∈ pt '' (a.pos '' Ioc u τ)

/-- A curve read in the chart up to the inner edge. -/
def slitSegment (A : Launch) (N : Nest) (q : Curve) : Curve :=
  (q.through (A.embed '' N.inner.edge.trace)).map
    (InverseOn A.embed (insert (pt 0) (onSphere N.outer.inside)))

/-- The analytic piece: for each single ray, the continuation after the tip, read in the chart
of the slit, is a function of the slit and of the field.  (In the proof the function is the
`G` of `OwnTests` applied to the field read in the chart, for the launch given by the past.) -/
def SlitChartRead (k : ℝ) : Prop :=
  ∃ Φ : SlitCode → Datum → Launch,
    (∀ (c : SlitCode) (a : Passage) (r : ℚ) (u τ σ : ℝ), Cut a c r u τ σ →
      SlitChartOf c (Φ c (datum k a u τ)) a u τ) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily d k P z θ h γ → ∀ N : Nest, N.valid → ∀ c : SlitCode,
      c.clear (points d.U) z →
      ∃ G : Datum → Fld d.U → Curve,
        ∀ᵐ x ∂P, ∀ (i : Fin 2) (r : ℚ) (u τ σ : ℝ),
          let a := Passage.ray d.U (z i) (γ x i) k (θ i)
          Cut a c r u τ σ → Adapted N (Φ c (datum k a u τ)) a u τ →
            G (datum k a u τ) (h x) =
              slitSegment (Φ c (datum k a u τ)) N (a.piece τ σ)

/-- Two rays with the same slit have the same continuation up to the exit of `Δ`. -/
def SameCont (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
    OrdinaryFamily d k P z θ h γ →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray d.U (z i) (γ x i) k (θ i)
      ∀ (c : SlitCode), c.clear (points d.U) z →
      ∀ (r r' : ℚ) (u τ σ u' τ' σ' : ℝ), Cut (a 0) c r u τ σ → Cut (a 1) c r' u' τ' σ' →
        datum k (a 0) u τ = datum k (a 1) u' τ' → (a 0).piece τ σ = (a 1).piece τ' σ'

end IGBlueprint.Lib.N27_3
