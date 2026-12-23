import IGBlueprint.Lib.N80_3FinPts

/-!
# Node 80.3, part `RibbonStep`: the parts

All ribbons are read in one fixed tube, after the dilation by the modulus. The field of a cut, read in the tube, has the fixed data on the two true
edges. So one fixed field in the tube serves as reference for all cuts, and the only uniform estimate is a bound of an energy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

/-! ### The tube -/

/-- The tube of slope `m` and half width `w` over the unit interval. -/
def tube (m w : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 1 ∧ |z.im - m * z.re| < w}

def tubeW (m w : ℝ) : Window := win (tube m w)

/-- Distance to the two true edges, up to a factor. -/
def depth (z : ℂ) : ℝ := min z.re (1 - z.re)

/-- The integral which bounds the energy of a harmonic function after a cutoff near the true edges. -/
def cost (m w : ℝ) (k : ℂ → ℝ) : ℝ≥0∞ := ∫⁻ z in tube m w, ENNReal.ofReal (k z ^ 2 / depth z ^ 2)

/-- The place of the path `j`: the tube of slope `m j` goes to the ribbon of the cut. -/
def spot (I : AnnularCut) (j : Bool) (z : ℂ) : ℂ := I.modulus * z + ((if j then I.force else I.driver : ℝ) : ℂ) * Complex.I

/-- Height added for the second path. -/
def lead (p : PairParameters) (j : Bool) : ℝ := if j then p.d else 0

/-- The field of the cut in the tube, with the height of the path `j` added. -/
def reading (p : PairParameters) (I : AnnularCut) (j : Bool) (m w : ℝ) (h : Fld I.window) : Fld (tubeW m w) :=
  pullAdd (tubeW m w) (fun z => localCoord (I.logPoint ∘ value) (spot I j z))
    (fun z => -AnnularCut.γ p * (I.diskLift (spot I j z)).im - chi p.q * I.diskTurn (spot I j z) + lead p j) h

/-- Its mean. -/
def readMean (p : PairParameters) (I : AnnularCut) (j : Bool) (z : ℂ) : ℝ :=
  I.regularMean p (spot I j z) - AnnularCut.γ p * (spot I j z).im + lead p j

/-- The data of the path `j` at the left edge, at the height `y` above its start. -/
def leftData (p : PairParameters) (j : Bool) (y : ℝ) : ℝ :=
  -(π * chi p.q / 2) + (if 0 < y then (if j then lam p.q - p.r + p.d else -lam p.q) else (if j then p.d - lam p.q else lam p.q))

/-- A bounded harmonic function in the tube with the data of the path `j` at the left edge and the constant `c` at the right edge, outside
finitely many points. Nothing is asked at the two sides. -/
def TubeMean (p : PairParameters) (j : Bool) (m w c : ℝ) (r : ℂ → ℝ) : Prop :=
  Harmonic (tube m w) r ∧ (∃ B, ∀ z ∈ tube m w, |r z| ≤ B) ∧
  ∃ F : Set ℝ, F.Finite ∧
    (∀ y : ℝ, |y| < w → y ≠ 0 → y ∉ F → Tendsto r (𝓝[tube m w] ((y : ℂ) * Complex.I)) (𝓝 (leftData p j y))) ∧
    ∀ y : ℝ, |y - m| < w → y ∉ F → Tendsto r (𝓝[tube m w] (1 + (y : ℂ) * Complex.I)) (𝓝 c)

/-- The two heights at which a line can end (`OuterObservation.matched`). -/
def goal (p : PairParameters) (c : ℝ) : Prop := c = π * chi p.q / 2 - lam p.q ∨ c = lam p.q - 3 * π * chi p.q / 2

/-- The hypotheses on a cut. -/
structure Cut (p : PairParameters) (M : OuterObservation) (a b K η : ℝ) (m : Bool → ℝ) (I : AnnularCut) : Prop where
  marked : I.marked
  sep : I.separated
  out : I.outer = M
  size : I.modulus ∈ Icc a b
  drv : |I.driver| ≤ K
  fits : RibbonFits I m η

/-! ### Part A: Cameron-Martin in one tube, up to the true edges -/

/-- A shift by a harmonic function of finite cost changes the probability of an event of the smaller tube in a controlled way. (Adaptation of
`N31_1Fin.cm_set`: cutoff at the sides and at depth `1/n`; energy identity `N31_1Fin.energy_mul`.) -/
def ShiftStep : Prop := ∀ m η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ → ℝ, Harmonic (tube m (3 / 2 * η)) d → ∀ q : ℝ, 0 ≤ q →
  cost m (3 / 2 * η) d ≤ ENNReal.ofReal q → ∀ A : Set (Fld (tubeW m η)), MeasurableSet A →
    gffLaw (tubeW m (2 * η)) (fun _ => 0) (restrictField (tubeW m η) ⁻¹' A) ^ 2 ≤ ENNReal.ofReal (Real.exp (C * q)) *
      gffLaw (tubeW m (2 * η)) (fun _ => 0) ((fun T => restrictField (tubeW m η) T + regular (tubeW m η) d) ⁻¹' A)

/-! ### Part B: the means -/

/-- The means of all cuts have the same data at the true edges, and one bound. -/
def MeanStep : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
  ∀ (a b K η : ℝ) (m : Bool → ℝ), 1 ≤ a → a ≤ b → 0 < η →
    ∃ (c : Bool → ℝ) (B : ℝ), (∀ j, goal p (c j)) ∧ ∀ I, Cut p M a b K η m I → ∀ j,
      TubeMean p j (m j) (2 * η) (c j) (readMean p I j) ∧ ∀ z ∈ tube (m j) (2 * η), |readMean p I j z| ≤ B

/-- A bounded harmonic function with zero data at the true edges is at most a multiple of the depth, away from the sides. -/
def EdgeDecay : Prop := ∀ m η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ℂ → ℝ) (B : ℝ), Harmonic (tube m (2 * η)) v →
  (∀ z ∈ tube m (2 * η), |v z| ≤ B) →
  (∃ F : Set ℝ, F.Finite ∧ (∀ y : ℝ, |y| < 2 * η → y ∉ F → Tendsto v (𝓝[tube m (2 * η)] ((y : ℂ) * Complex.I)) (𝓝 0)) ∧
    ∀ y : ℝ, |y - m| < 2 * η → y ∉ F → Tendsto v (𝓝[tube m (2 * η)] (1 + (y : ℂ) * Complex.I)) (𝓝 0)) →
  ∀ z ∈ tube m (3 / 2 * η), |v z| ≤ C * B * depth z

/-! ### Part C: the two independent fields and the remainder -/

/-- A remainder of cost at most `q`. -/
def Small (m η q : ℝ) (T : Fld (tubeW m (2 * η))) : Prop :=
  ∃ k, Harmonic (tube m (3 / 2 * η)) k ∧ cost m (3 / 2 * η) k ≤ ENNReal.ofReal q ∧ restrictField (tubeW m η) T = regular (tubeW m η) k

/-- The two readings are independent zero boundary fields plus a remainder plus the mean. The remainder is independent of the fields and has a
cost at most `q` with probability at least 3/4 for each path; `q` is the same for all cuts. -/
def SplitStep : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
  ∀ (a b K η : ℝ) (m : Bool → ℝ), 1 ≤ a → a ≤ b → 0 < η → ∃ q : ℝ, 0 ≤ q ∧ ∀ I, Cut p M a b K η m I →
    IsProbabilityMeasure (I.gaussian p) ∧ ∃ Z R : (j : Bool) → Fld I.window → Fld (tubeW (m j) (2 * η)),
      (∀ j, Measurable (Z j)) ∧ (∀ j, Measurable (R j)) ∧
      (∀ j, (I.gaussian p).map (Z j) = gffLaw (tubeW (m j) (2 * η)) fun _ => 0) ∧
      IndepFun (Z false) (Z true) (I.gaussian p) ∧
      IndepFun (fun h => (Z false h, Z true h)) (fun h => (R false h, R true h)) (I.gaussian p) ∧
      (∀ j, I.gaussian p {h | ¬ Small (m j) η q (R j h)} ≤ ENNReal.ofReal (1 / 4)) ∧
      ∀ j, ∀ᵐ h ∂I.gaussian p, reading p I j (m j) η h = restrictField (tubeW (m j) η) (Z j h + R j h) + regular (tubeW (m j) η) (readMean p I j)

/-! ### Part D: the line in one tube -/

/-- A simple path through the tube, from 0 to the right edge. The second path may touch the left edge near its start. -/
def Rides (j : Bool) (m w : ℝ) (A : Curve) : Prop :=
  A.Simple ∧ A.start = pt 0 ∧ (∃ y : ℝ, |y - m| < w ∧ A.finish = pt (1 + (y : ℂ) * Complex.I)) ∧
    A.openTrace ⊆ pt '' (tube m w ∪ {z | j = true ∧ z.re = 0 ∧ z.im ≠ 0 ∧ |z.im| < w})

/-- For the fixed data the line rides through the tube with positive probability. The event and the line are functions of the field in the smaller
tube, fixed before the cut. In every cut with these data they give a line which follows the field of the cut. -/
def ChordStep : Prop := ∀ (p : PairParameters), p.good → ∀ (j : Bool) (m η c : ℝ), 0 < η → goal p c → ∀ r : ℂ → ℝ, TubeMean p j m (2 * η) c r →
  ∃ (E : Set (Fld (tubeW m η))) (L : Fld (tubeW m η) → Curve), MeasurableSet E ∧ Measurable L ∧
    0 < gffLaw (tubeW m (2 * η)) r (restrictField (tubeW m η) ⁻¹' E) ∧ (∀ u ∈ E, Rides j m η (L u)) ∧
    ∀ (M : OuterObservation) (a b K : ℝ) (n : Bool → ℝ) (I : AnnularCut), M.good → M.matched p → 1 ≤ a → n j = m → Cut p M a b K η n I →
      TubeMean p j m (2 * η) c (readMean p I j) →
      ∀ᵐ h ∂I.gaussian p, reading p I j m η h ∈ E → I.follows p h j ((L (reading p I j m η h)).map (atInfinity (spot I j)))

/-! ### Part E: the picture -/

/-- Two paths which ride through the two ribbons match (deterministic). -/
def CrossStep : Prop := ∀ (I : AnnularCut) (m : Bool → ℝ) (η : ℝ), 0 < η → I.marked → I.separated → RibbonFits I m η →
  ∀ A : Bool → Curve, (∀ j, Rides j (m j) η (A j)) →
    I.crossing ((A false).map (atInfinity (spot I false)), (A true).map (atInfinity (spot I true)))

/-- `RibbonStep` for moduli at least 1. This is all that 80.3 uses. -/
def RibbonStep1 : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
  ∀ (a b K η : ℝ) (m : Bool → ℝ), 1 ≤ a → a ≤ b → 0 < η →
    ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
      |I.driver| ≤ K → RibbonFits I m η → Sure p I ε

end IGBlueprint.Lib.N80_3Fin
