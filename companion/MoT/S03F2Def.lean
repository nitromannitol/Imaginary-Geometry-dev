import MoT.S03F1Def

/-!
# Local splitting: cells, the mixed field, the splitting (text §3.2)

A *cell* is a disk, or a half-disk in `ℍ` with centre on `ℝ`. `Splits P h C Z R` says that the field `h`
is the independent sum of `R` and of local fields `Z i`, one in each of the disjoint cells `C i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F2

open MoT.S03F1

/-- The open disk as a window. -/
def ballWin (z : ℂ) (r : ℝ) : Window := ⟨Metric.ball z r, Metric.isOpen_ball⟩

/-- A disk with centre `z` and radius `r`, or the half-disk in `ℍ` with centre `x ∈ ℝ` and radius `r`. -/
inductive Cell
  | disk (z : ℂ) (r : ℝ)
  | half (x r : ℝ)

/-- The whole disk; for a half-disk its double. -/
def Cell.full : Cell → Window
  | disk z r => ballWin z r
  | half x r => ballWin (x : ℂ) r

/-- The cell itself: the disk, or the half-disk `{|z - x| < r, Im z > 0}`. -/
def Cell.dom : Cell → Window
  | disk z r => ballWin z r
  | half x r => ballWin (x : ℂ) r ⊓ hWin

/-- The cell is a cell of `U`: a disk in `U`; half-disks only for `U = ℍ`. -/
def Cell.Fits (U : Window) : Cell → Prop
  | disk z r => ballWin z r ≤ U
  | half _ _ => U = hWin

/-- The **mixed field** on the half-disk `{|z - x| < r, Im z > 0}` (zero on the arc, free on the
segment): its law is that of `(Z + Z ∘ conj)/√2`, `Z` a zero boundary field on the disk
`{|z - x| < r}`. -/
def IsMixed (x r : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → Fld (Cell.half x r).dom) : Prop :=
  Measurable Y ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
    (Z : Ω' → Fld (ballWin (x : ℂ) r)), LQGMetric.IsZeroBoundaryGFF (ballWin (x : ℂ) r) Z P' ∧
      P.map Y = P'.map fun ω => evenFld (Cell.half x r).dom (Z ω)

/-- The local field of a cell: the zero boundary field in a disk, the mixed field in a half-disk. -/
def Cell.IsLocal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) :
    (C : Cell) → (Ω → Fld C.dom) → Prop
  | disk z r, Z => LQGMetric.IsZeroBoundaryGFF (ballWin z r) Z P
  | half x r, Z => IsMixed x r P Z

/-- The remainders: harmonic functions in the disk; for a half-disk, even harmonic functions in the
whole disk. -/
def Cell.Harm : Cell → (ℂ → ℝ) → Prop
  | disk z r, g => InnerProductSpace.HarmonicOnNhd g (Metric.ball z r)
  | half x r, g => InnerProductSpace.HarmonicOnNhd g (Metric.ball (x : ℂ) r) ∧
      ∀ z, g (star z) = g z

/-- **The splitting.** `R` is one field on all of `U`: in the cells it is the harmonic part `𝔥`, off
the closed cells it is `h`. So independence of `R` is independence of `(𝔥, h|_{U ∖ ⋃ C̄ i})`. The local
fields are independent of each other (`indep`) and all together independent of `R` (`rest`), and they
and `R` are functions of `h` (`read`, `readR`). -/
structure Splits {U : Window} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld U)
    {ι : Type} (C : ι → Cell) (Z : ∀ i, Ω → Fld (C i).dom) (R : Ω → Fld U) : Prop where
  loc : ∀ i, (C i).IsLocal P (Z i)
  indep : iIndepFun Z P
  rest : IndepFun (fun ω i => Z i ω) R P
  meas : Measurable R
  inside : ∀ i, ∀ᵐ ω ∂P, restrictField (C i).dom (h ω) = Z i ω + restrictField (C i).dom (R ω)
  harm : ∀ i, ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, (C i).Harm g ∧
    restrictField (C i).dom (R ω) = regular (C i).dom g
  outside : ∀ᵐ ω ∂P, ∀ φ : Test U, (∀ i, Disjoint (tsupport φ) (closure (points (C i).dom))) →
    h ω φ = R ω φ
  read : ∀ i, ∃ Φ : Fld U → Fld (C i).dom, Measurable Φ ∧ ∀ᵐ ω ∂P, Z i ω = Φ (h ω)
  readR : ∃ Ψ : Fld U → Fld U, Measurable Ψ ∧ ∀ᵐ ω ∂P, R ω = Ψ (h ω)

end MoT.S03F2
