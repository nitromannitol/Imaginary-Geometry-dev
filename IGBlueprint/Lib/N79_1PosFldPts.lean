import IGBlueprint.Lib.N79_1PosPts
import IGBlueprint.Lib.N79_1PosFldGen

/-!
# `FieldStep` of step 1a of 79.1: the parts

Both fields are read in the two bands. In the wide bands (half width `2 η`) the field of the strip is a pair of independent zero boundary fields
plus a random harmonic function (the remainder) plus a mean; the reference is the same pair plus another mean. The remainder and the difference of
the means vanish at the two true edges. What enters is only the integral `cost` of `k² / edge²` over the band of half width `7/4 η`: by
`∫ |∇(χ k)|² = ∫ k² |∇χ|²` it bounds the energy of `k` after a cutoff at the sides and at the edges.

`DecayStep`, `RemainderStep`, `StripMeanStep`, `TubeMeanStep` are the parts. The assembly is in `N79_1PosFldAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pos.Fld

open IGBlueprint IGBlueprint.Lib.N79_1Pos
open IGBlueprint.Lib.N80_3Fin (RibbonFits)

/-- Distance to the two true edges. -/
def edge (s : ℝ) (w : ℂ) : ℝ := min w.re (s - w.re)

/-- The integral which bounds the energy after a cutoff. -/
def cost (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (k : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ w in band I m j (7 / 4 * η), ENNReal.ofReal (k w ^ 2 / edge I.modulus w ^ 2)

/-- The domain of the reference chord. -/
def wide (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) : Window := win (band I m j (2 * η))

/-- A harmonic remainder of cost at most `q`, read in the window. -/
def Small (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (q : ℝ) (R : Fld (bandWin I m η j)) : Prop :=
  ∃ k, Harmonic (band I m j (7 / 4 * η)) k ∧ cost I m η j k ≤ ENNReal.ofReal q ∧ R = regular (bandWin I m η j) k

/-- The mean of the field of the strip, read with the angle of line `j`. -/
def stripMean (p : PairParameters) (I : AnnularCut) (j : Bool) (w : ℂ) : ℝ :=
  I.regularMean p w - AnnularCut.γ p * w.im + turn p j

/-- The slanted strip of slope `m` and half width `w * s` over `(0, s)`; `band I m j δ` is `slant I.modulus (m j) (mark I j) δ`. -/
def slant (s m c w : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 s ∧ |z.im - (c + m * z.re)| < w * s}

/-- The limits of `r` at the two true edges of the wide band are the heights of the strip, outside finitely many points. -/
def EdgeData (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (r : ℂ → ℝ) : Prop :=
  ∃ F : Set ℝ, F.Finite ∧
    (∀ y ∉ F, |y - mark I j| < 2 * η * I.modulus →
      Tendsto r (𝓝[band I m j (2 * η)] ((y : ℂ) * Complex.I)) (𝓝 (I.leftHeight p y + turn p j))) ∧
    ∀ y ∉ F, |y - goal I m j| < 2 * η * I.modulus →
      Tendsto r (𝓝[band I m j (2 * η)] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.rightHeight p y + turn p j))

/-- The hypotheses on a cut in `FieldStep`. -/
structure Cut (p : PairParameters) (M : OuterObservation) (a b K η : ℝ) (m : Bool → ℝ) (I : AnnularCut) : Prop where
  marked : I.marked
  sep : I.separated
  out : I.outer = M
  size : I.modulus ∈ Icc a b
  drv : |I.driver| ≤ K
  fits : RibbonFits I m η

/-! ### The parts -/

/-- Part 1 (one harmonic function). It is bounded in the wider slanted strip and tends to 0 at the two true edges, except at finitely many
points. Then in the narrower strip it is at most a multiple of the distance to the edges. The constant does not depend on the size `s`. -/
def DecayStep : Prop := ∀ m w w' : ℝ, 0 < w → w < w' → ∃ C : ℝ, 0 ≤ C ∧ ∀ (s c B : ℝ) (v : ℂ → ℝ), 0 < s → Harmonic (slant s m c w') v →
  (∀ z ∈ slant s m c w', |v z| ≤ B) →
  (∃ F : Set ℝ, F.Finite ∧ (∀ y ∉ F, |y - c| < w' * s → Tendsto v (𝓝[slant s m c w'] ((y : ℂ) * Complex.I)) (𝓝 0)) ∧
    ∀ y ∉ F, |y - (c + m * s)| < w' * s → Tendsto v (𝓝[slant s m c w'] ((s : ℂ) + y * Complex.I)) (𝓝 0)) →
  ∀ z ∈ slant s m c w, |v z| ≤ C * B * (edge s z / s)

/-- Part 2 (the random part). In the two bands the field of the strip is a pair of independent zero boundary fields `Z` plus an independent
remainder `R` plus the mean. `R` is harmonic, and with probability at least 1/2 its cost is at most `q`; `q` depends on the slopes and the width
only. No boundary values of `R` along single samples are asked. -/
def RemainderStep : Prop := ∀ (m : Bool → ℝ) (η : ℝ), 0 < η → ∃ q : ℝ, 0 ≤ q ∧ ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked →
  I.separated → RibbonFits I m η →
    (∀ j, Measurable (stripRead p I j (bandWin I m η j))) ∧ IsProbabilityMeasure (I.gaussian p) ∧
    ∃ (Z : (j : Bool) → Fld I.window → Fld (wide I m η j)) (R : (j : Bool) → Fld I.window → Fld (bandWin I m η j)),
      (∀ j, Measurable (Z j)) ∧ (∀ j, Measurable (R j)) ∧
      (I.gaussian p).map (fun h => (Z false h, Z true h)) =
        (gffLaw (wide I m η false) fun _ => 0).prod (gffLaw (wide I m η true) fun _ => 0) ∧
      IndepFun (fun h => (Z false h, Z true h)) (fun h => (R false h, R true h)) (I.gaussian p) ∧
      I.gaussian p {h | ¬ ∀ j, Small I m η j q (R j h)} ≤ 1 / 2 ∧
      (∀ᵐ h ∂I.gaussian p, ∀ j, ∃ q', Small I m η j q' (R j h)) ∧
      ∀ᵐ h ∂I.gaussian p, ∀ j, stripRead p I j (bandWin I m η j) h =
        restrictField (bandWin I m η j) (Z j h) + R j h + regular (bandWin I m η j) (stripMean p I j)

/-- Part 3 (the mean of the strip). It has the heights of the strip at the edges and one bound for all cuts. -/
def StripMeanStep : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
  ∀ (a b K η : ℝ) (m : Bool → ℝ), 0 < a → a ≤ b → 0 < η → ∃ B : ℝ, ∀ I, Cut p M a b K η m I → ∀ j,
    Harmonic (band I m j (2 * η)) (stripMean p I j) ∧ (∀ w ∈ band I m j (15 / 8 * η), |stripMean p I j w| ≤ B) ∧
      EdgeData p I m η j (stripMean p I j)

/-- Part 4 (the mean of the reference). The field of the half-plane, read in the band through any tube which fits, is the zero boundary field of the
wide band plus a mean `r` with the same edge heights and one bound for all cuts and tubes. -/
def TubeMeanStep : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
  ∀ (a b K η : ℝ) (m : Bool → ℝ), 0 < a → a ≤ b → 0 < η → ∃ B : ℝ, ∀ I, Cut p M a b K η m I → ∀ (j : Bool) (T : Tube), T.fits p I m η j →
    IsProbabilityMeasure (paired p.q T.word) ∧ Measurable (T.read p (bandWin I m η j)) ∧
    ∃ r : ℂ → ℝ, Harmonic (band I m j (2 * η)) r ∧ (∀ w ∈ band I m j (15 / 8 * η), |r w| ≤ B) ∧ EdgeData p I m η j r ∧
      (paired p.q T.word).map (fun x => T.read p (bandWin I m η j) x.2) =
        (gffLaw (wide I m η j) fun _ => 0).map fun Z => restrictField (bandWin I m η j) Z + regular (bandWin I m η j) r

end IGBlueprint.Lib.N79_1Pos.Fld
