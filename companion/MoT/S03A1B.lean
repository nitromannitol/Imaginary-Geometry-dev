import MoT.S03A1BZG

/-!
# A1b.

The statements are for all covariances `-log|z-w| + g` in the interior and `-log|z-w| - log|z-w̄| + g` at a flat edge, with `g`
locally Lipschitz (up to the edge). This contains the fields of the text (`fields_area`, `fields_edge`) and also the lateral fields.

Changes against the text. (1) An average at the edge need not be symmetric in its horizontal coordinate. (2) The semicircle averages are
those of a field `H|_U` for an even field `H` around the edge (`length_circle`): they are the circle averages of `H`. (3) The rate in mean is
for a fixed normalization; for a free field with any constant the almost sure statements hold, no moment of the constant is needed.
The proofs are in `S03A1BA`-`S03A1BZG`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1 MoT.S03F2

/-- **Length.** `h` on `U` with the covariance `-log|z-w| - log|z-w̄| + g`, `J` a flat edge of `U`, `g` locally Lipschitz up to `J`.
Almost surely the length exists as the limit of the averaged rule and the end bands vanish; the approximants with any average `φ`
converge to the length in mean, with a rate which depends on `γ` only. -/
theorem length_of_ker {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ β > 0, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (h : Ω → Fld U),
      FlatEdge U J → LipOn2 g (points U ∪ onLine J) → IsGauss U (edgeKer g) P h →
        (∀ᵐ ω ∂P, EdgeEvent γ J (h ω)) ∧ EdgeConv γ β P J h :=
  length_ker hγ

/-- **Area**: the averaged rule, the end bands and the dyadic circles, for the covariance `-log|z-w| + g`. -/
theorem area_of_ker {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ β > 0, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Window) (g : ℂ → ℂ → ℝ) (h : Ω → Fld U),
      LipOn2 g (points U) → IsGauss U (bulkKer g) P h →
        (∀ᵐ ω ∂P, AreaEvent γ (h ω)) ∧ S03A1A.AreaConv γ β P h :=
  area_ker hγ

/-- **The circles at the edge.** `H` is a field on `V ⊇ J` with the covariance `-log|z-w| - log|z-w̄| + g` (an even field), `U ⊆ V` lies
above `J`. The length of `H|_U` is the limit along dyadic circle averages of `H`, which are the semicircle averages of `H|_U`,
DMS (1.2). -/
theorem length_circle {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U V : Window} {J : Set ℝ}
    {g : ℂ → ℂ → ℝ} {H : Ω → Fld V} (hUV : U ≤ V) (hJ : FlatEdge U J) (hJV : onLine J ⊆ points V) (hg : LipOn2 g (points V))
    (hH : IsGauss V (edgeKer g) P H) :
    ∀ᵐ ω ∂P, dyadicVague J (localLength γ J (H ω)) (edgeLen γ J (restrictField U (H ω))) :=
  length_circle_aux hγ hUV hJ hJV hg hH

/-- **All windows together, area** (deterministic): if the limit exists on `U`, it exists on every open `V ⊆ U`, and is the restriction. -/
theorem area_window {γ : ℝ} {U V : Window} (hVU : V ≤ U) {h : Fld U}
    (H : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)) :
    QuantumZipper.IsVagueLimitOn (points V) (areaSeq γ (restrictField V h)) (qArea γ (restrictField V h)) ∧
      qArea γ (restrictField V h) = (qArea γ h).restrict (points V) :=
  area_window_aux hVU H

/-- **All windows together, length** (deterministic). -/
theorem edge_window {γ : ℝ} {U V : Window} {I J : Set ℝ} (hVU : V ≤ U) (hI : FlatEdge V I) (hJ : FlatEdge U J) (hIJ : I ⊆ J) {h : Fld U}
    (H : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h)) :
    QuantumZipper.IsVagueLimitOnR I (edgeSeq γ (restrictField V h)) (edgeLen γ I (restrictField V h)) ∧
      edgeLen γ I (restrictField V h) = (edgeLen γ J h).restrict I :=
  edge_window_aux hVU hI hJ hIJ H

/-- **The fields of the text, area**: the zero boundary field on a disk; the free fields on `ℂ` and `ℍ` with any constant (any pin);
the mixed field on a half-disk. -/
theorem fields_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} :
    (∀ (z : ℂ) (r : ℝ) (Z : Ω → Fld (S03F2.ballWin z r)), LQGMetric.IsZeroBoundaryGFF (S03F2.ballWin z r) Z P →
      ∀ᵐ ω ∂P, AreaEvent γ (Z ω)) ∧
    (∀ (U : Window) (K : ℂ → ℂ → ℝ) (h : Ω → Fld U), Flat U K → IsFree U K P h → ∀ᵐ ω ∂P, AreaEvent γ (h ω)) ∧
    ∀ (x r : ℝ) (Y : Ω → Fld (Cell.half x r).dom), IsMixed x r P Y → ∀ᵐ ω ∂P, AreaEvent γ (Y ω) :=
  fields_area_aux hγ

/-- **The fields of the text, length**: the free field on `ℍ` with any constant, on the whole line; the mixed field on a half-disk, on
its diameter, with the rate; and the dyadic circles for the mixed field, in the form of Lemma 3.1 (`Anc.anc_3_1`). -/
theorem fields_edge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} :
    (∀ h : Ω → HField, IsFree hWin kerH P h → ∀ᵐ ω ∂P, EdgeEvent γ univ (h ω)) ∧
    (∀ (x r : ℝ) (Y : Ω → Fld (Cell.half x r).dom), IsMixed x r P Y →
      (∀ᵐ ω ∂P, EdgeEvent γ (Ioo (x - r) (x + r)) (Y ω)) ∧ ∃ β > 0, EdgeConv γ β P (Ioo (x - r) (x + r)) Y) ∧
    ∀ (x r : ℝ), 0 < r → ∀ Z : Ω → Fld (ballW x r), GFF P Z (fun _ => 0) →
      ∀ᵐ ω ∂P, edgeLen γ (Ioo (x - r) (x + r)) (evenFld (halfBallW x r) (Z ω)) =
        lengthLimit γ (Ioo (x - r) (x + r)) (evenFld (ballW x r) (Z ω)) :=
  fields_edge_aux hγ

end MoT.S03A1B
