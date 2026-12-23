import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock

/-!
# Node 80.3: the inputs and the parts

`Open79_1`, `Open80_1`, `Open80_2` are the exact texts of the nodes which are used (checked by the `example`s below).
The parts of the proof are `EdgeStep`, `RibbonStep`, `CollarStep`, `RadialGapStep`, `ClockStep`. Each stands alone.
`GapStep` follows from the last three (`N80_3FinGap`), and 80.3 follows from `EdgeStep`, `RibbonStep`, `GapStep` (`N80_3FinAll`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

/-! ### The inputs -/

/-- The exact text of 79.1. -/
def Open79_1 : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → I.outer.matched p →
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s

example : Open79_1 := @n79_1

/-- The exact text of 80.1. -/
def Open80_1 : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1

example : Open80_1 := @n80_1

/-- The exact text of 80.2. -/
def Open80_2 : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
    ∀ (a : ℝ), a ∈ Ioo 0 1 →
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.grownIn p h (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹

example : Open80_2 := @n80_2

/-- The exact text of 80.3, the target. -/
def Target : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p

example : Target := @n80_3

/-! ### Part 1: the outer edge (deterministic) -/

/-- The disk angle along the outer edge is an increasing map with constants which do not depend on the cut. `diskLift` is
univalent on the strip and imaginary on the outer edge; reflect it there and use distortion on `|Re w - modulus| < 1`. -/
def EdgeStep : Prop := ∃ L : ℝ, 1 ≤ L ∧ ∀ I : AnnularCut, I.marked → 1 ≤ I.modulus →
  I.edgeAngle 0 = 0 ∧ (∀ y, I.edgeAngle (y + fullTurn) = I.edgeAngle y + fullTurn) ∧
  ∀ y y' : ℝ, y ≤ y' → (y' - y) / L ≤ I.edgeAngle y' - I.edgeAngle y ∧ I.edgeAngle y' - I.edgeAngle y ≤ L * (y' - y)

/-! ### Part 2: the match inside two fixed ribbons -/

/-- The success event contains a measurable set of fields of probability at least `ε`, up to a null set. -/
def Sure (p : PairParameters) (I : AnnularCut) (ε : ℝ≥0∞) : Prop :=
  ∃ G : Set (Fld I.window), MeasurableSet G ∧ ε ≤ I.gaussian p G ∧
    ∀ᵐ h ∂I.gaussian p, h ∈ G → I.crossing (I.experiment p h)

/-- Height at which the middle line of the ribbon number `j` ends: it starts at the driver (first path) or at the force mark
(second path) and has the slope `m j`. -/
def landing (I : AnnularCut) (m : Bool → ℝ) (j : Bool) : ℝ :=
  (if j then I.force else I.driver) + m j * I.modulus

/-- The two ribbons `|y - start j - m j x| < η * modulus` end in the receivers with room `2η`, and they are disjoint from each other and
from all their translates, with room (the distance of the middle lines is at least `5η`, twice the width with a margin). -/
def RibbonFits (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) : Prop :=
  (∀ j : Bool, ∀ z : ℝ, |z - landing I m j| ≤ 2 * η * I.modulus →
    I.edgeAngle z - fullTurn * I.outer.offsets j ∈ I.outer.receivers j) ∧
  I.force - I.driver ∈ Icc (5 * η * I.modulus) (fullTurn - 5 * η * I.modulus) ∧
  landing I m true - landing I m false ∈ Icc (5 * η * I.modulus) (fullTurn - 5 * η * I.modulus)

/-- For fixed slopes and width the match has a probability bounded below, uniformly over the cuts with the same outer data, bounded
modulus and bounded driver. The shape of the ribbons, up to the dilation by the modulus and one translation of each, is fixed. -/
def RibbonStep : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
  ∀ (a b K η : ℝ) (m : Bool → ℝ), 0 < a → a ≤ b → 0 < η →
    ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
      |I.driver| ≤ K → RibbonFits I m η → Sure p I ε

/-! ### Part 3: the first line in a collar of the inner edge against the radial line (needed for 80.5 too) -/

/-- The ray `e` reads the force mark at the angular distance `x` below the driver, in its reciprocal chart. -/
def readsForce (I : AnnularCut) (e : PlaneRay) (x : ℝ) : Prop :=
  Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] (I.force * Complex.I)) (𝓝 (cis (e.w I.time - x)))

/-- Two radial paths which are continuous and never stop, and agree up to time 1. -/
def SameToOne (r r' : Radial) : Prop :=
  Continuous r.W ∧ Continuous (r.V 0) ∧ Continuous r'.W ∧ Continuous (r'.V 0) ∧
    ∀ t : ℝ≥0, t ≤ 1 → r.W t = r'.W t ∧ r.V 0 t = r'.V 0 t

/-- `R h` is the radial driving pair (driver and force) of the first line of the cut in the reciprocal exterior chart of the stub.
Last clause, at two levels `u ≤ v`: the two grown cuts are cuts of ONE ray which continues the stub, the lower level is reached later, and as
long as at most one unit of capacity has been used, the ray has the driver of `R h` and reads the force mark of the cut at `u` at the gap of `R h`. -/
def Drives (p : PairParameters) (I : AnnularCut) (w x : ℝ) (R : Fld I.window → Radial) : Prop :=
  x ∈ Icc 0 fullTurn ∧ AEMeasurable R (I.gaussian p) ∧
  (∀ᵐ h ∂I.gaussian p, Continuous (R h).W ∧ Continuous ((R h).V 0)) ∧
  (∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e ∧ e.w I.time = w ∧ readsForce I e x) ∧
  ∀ u ∈ Ioo 0 I.modulus, ∀ v ∈ Ico u I.modulus, ∀ᵐ h ∂I.gaussian p,
    let J := I.unselectedGrowth p u h
    let J' := I.unselectedGrowth p v h
    let t := J.time - I.time
    ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ e.w I.time = w ∧ J.stub = e.prefixTo J.time ∧
      J'.stub = e.prefixTo J'.time ∧ (u < v → J'.time < J.time) ∧
      (t ≤ 1 → (∀ v : ℝ≥0, (v : ℝ) ≤ t → (e.inward I.time).W v = (R h).W v) ∧
        J.readsTip e ∧ readsForce J e (-(R h).oneGap t.toNNReal))

/-- The laws of the two driving pairs up to one unit of capacity compare in both directions, with one modulus for all cuts with bounded
modulus and slope. The gap between driver and force does not enter. -/
def CollarStep : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
  ∃ s₁ : ℝ, ∀ a b C : ℝ, s₁ ≤ a → a ≤ b → 0 ≤ C → ∀ θ > (0 : ℝ≥0∞), ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
    I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b → |I.slope p| ≤ C →
    ∃ (w x : ℝ) (R : Fld I.window → Radial), Drives p I w x R ∧
      ∀ E : Set Radial, MeasurableSet E → (∀ r r', SameToOne r r' → (r ∈ E ↔ r' ∈ E)) →
        (θ ≤ radial p.q 0 (.reciprocal w (w - x) p.ρ) E → ε ≤ I.gaussian p {h | R h ∈ E}) ∧
        (θ ≤ I.gaussian p {h | R h ∈ E} → ε ≤ radial p.q 0 (.reciprocal w (w - x) p.ρ) E)

/-! ### Part 4: the radial gap -/

/-- The gap of the one-force radial process without drift spends in the mean a time bounded below away from both collisions, before time 1,
from every starting gap (also from a collision). -/
def RadialGapStep : Prop := ∀ q ρ : ℝ, 0 < q → -2 < ρ → ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ w x : ℝ, x ∈ Icc 0 fullTurn →
  ENNReal.ofReal c ≤ ∫⁻ r, volume {t : ℝ | t ∈ Ioo 0 1 ∧ -r.oneGap t.toNNReal ∈ Icc δ (fullTurn - δ)}
    ∂radial q 0 (.reciprocal w (w - x) ρ)

/-! ### Part 5: the clock and the inner edge (deterministic) -/

/-- Two comparisons with constants which do not depend on the cuts. (1) Along one ray, capacity and modulus: the modulus falls at least by a
fixed multiple of the capacity used, and at most by the capacity used plus 1. (2) The gap read in the exterior chart and the gap in the
annulus. -/
def ClockStep : Prop := ∀ M : OuterObservation, M.good → ∃ s₁ c₀ : ℝ, 0 < c₀ ∧
  (∀ (I J : AnnularCut) (e : PlaneRay), I.marked → J.marked → I.outer = M → J.outer = M → e.generated →
    I.stub = e.prefixTo I.time → J.stub = e.prefixTo J.time → I.time < J.time → s₁ ≤ J.modulus →
      c₀ * (J.time - I.time) ≤ I.modulus - J.modulus ∧ I.modulus - J.modulus ≤ J.time - I.time + 1) ∧
  ∀ (J : AnnularCut) (e : PlaneRay) (x : ℝ), J.marked → J.outer = M → s₁ ≤ J.modulus → e.generated → J.stub = e.prefixTo J.time →
    J.readsTip e → readsForce J e x → x ∈ Ioo 0 fullTurn →
      c₀ * x ≤ J.force - J.driver ∧ c₀ * (fullTurn - x) ≤ fullTurn - (J.force - J.driver)

/-! ### The step for the gaps, from parts 3, 4, 5 -/

/-- After growth by at most 2 units of modulus the gap is away from both ends, with mean length of levels bounded below. -/
def GapStep : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
  ∃ s₁ : ℝ, ∀ a b C : ℝ, s₁ ≤ a → a ≤ b → 0 ≤ C → ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ≥0∞), ∀ I : AnnularCut,
    I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b → |I.slope p| ≤ C →
      c ≤ ∫⁻ u in Ioo (I.modulus - 2) I.modulus, I.gaussian p {h |
        let J := I.unselectedGrowth p u h
        J.force - J.driver ∈ Icc δ (fullTurn - δ)}

end IGBlueprint.Lib.N80_3Fin
