import IGBlueprint.Lib.N78_CrossPath
import IGBlueprint.Lib.N78_RingLift

/-!
# 78.1, `second_exists_ae`: the words and the open pieces

The lift of the second path of a pair to the strip of a marked cut (lem:singlestub). `O = startPt I true` is the point where the two banks of the stub meet:
the last contact of the first path with itself before the capacity `s`, or `0` if there is none. The proof is cut into

* `TipStep`: at a fixed capacity the tip is visited once (`N78_TipSingle.ae_singleTip_fst`, from node 77.1);
* `OpenPointStep`: `O` is a measurable function of the first path, which visits it exactly two times (law of one ray);
* `DoublePointStep`: a point visited exactly two times by the first path is visited exactly once by the second one (law in the lenses);
* `SideStep`: after `O` the second path is off the stub on a dense set of times, and its free part is locally connected (topology of the plane);
* `MarkStep`: a lift of the second path starts at a translate of the force, not at the other access of `O` (topology of the plane);
* `OrderStep`: the words of `order_of_lifts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_SexFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_CrossPath (startPt Lifted Ordering)
open IGBlueprint.Lib.N78_CutMap (stubFill)
open IGBlueprint.Lib.N78_RingLift (freeTimes)

/-- `I` is a marked cut of the path `A` at capacity `s`. -/
structure CutOf (I : AnnularCut) (A : Curve) (s : ℝ) : Prop where
  stub : I.stub = orderedPrefix A s
  time : I.time = s
  marked : I.marked
  sep : I.separated
  marks : I.stubMark

/-- What is used of the pair of paths: it holds almost surely at a fixed capacity. -/
structure PairOf (a b : Passage) (x : DirectedPair) (s : ℝ) : Prop where
  first : x.1 ∈ properCurves
  second : x.2 ∈ properCurves
  geo : stubGeometry x.1
  tip : singleTip x.1 s
  lifts : orderedLifts a b x

/-- The part `[t₁, t₂]` of a path, over the unit interval. -/
def piece (B : Curve) (t₁ t₂ : ℝ) (u : ℝ) : Sph := B.run (t₁ + (t₂ - t₁) * u)

/-- `y` is 0, or the path visits it exactly two times. -/
def Double (A : Curve) (y : Sph) : Prop :=
  y = pt 0 ∨ ∃ z : ℂ, z ≠ 0 ∧ y = pt z ∧ ∃ t t' : ℝ, t < t' ∧ A.times (pt z) = {t, t'}

/-- The path `x.2` after its one visit of `O`, up to the time `t₂`, stays in the outer region. -/
structure Exits (I : AnnularCut) (x : DirectedPair) (t₁ t₂ : ℝ) : Prop where
  once : x.2.times (startPt I true) = {t₁}
  lt : t₁ < t₂
  le_one : t₂ ≤ 1
  inside : ∀ u ∈ Ico (0:ℝ) 1, piece x.2 t₁ t₂ u ∈ I.outer.region

/-- **Open.** The tip at a fixed capacity is visited once. -/
def TipStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ s : ℝ, ∀ᵐ x ∂P, singleTip x.1 s

/-- **Open.** The point where the banks meet is a measurable function of the first path, which visits it exactly two times if it is not 0. -/
def OpenPointStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ s : ℝ, ∃ Z : Curve → Sph, AEMeasurable Z (P.map Prod.fst) ∧
    ∀ᵐ x ∂P, Double x.1 (Z x.1) ∧ ∀ I : AnnularCut, CutOf I x.1 s → startPt I true = Z x.1

/-- **Open.** The second path visits a double point of the first one exactly once. -/
def DoublePointStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ Z : Curve → Sph, AEMeasurable Z (P.map Prod.fst) → (∀ᵐ x ∂P, Double x.1 (Z x.1)) →
    ∀ᵐ x ∂P, ∃ t : ℝ, x.2.times (Z x.1) = {t}

/-- **Open.** The two hypotheses of `N78_RingLift.lift_closed` for the second path after `O`. -/
def SideStep : Prop := ∀ (I : AnnularCut) (x : DirectedPair) (a b : Passage) (s t₁ t₂ : ℝ),
  CutOf I x.1 s → PairOf a b x s → Exits I x t₁ t₂ →
    Icc (0:ℝ) 1 ⊆ closure (freeTimes I.outer I.stub (piece x.2 t₁ t₂)) ∧
    ∀ u ∈ Ico (0:ℝ) 1, ∀ N ∈ 𝓝 (piece x.2 t₁ t₂ u),
      ∃ C ⊆ N ∩ (I.outer.region \ stubFill I.stub), IsPreconnected C ∧
        ∀ᶠ t in 𝓝[freeTimes I.outer I.stub (piece x.2 t₁ t₂)] u, piece x.2 t₁ t₂ t ∈ C

/-- **Open.** The lift of the second path starts where the two banks meet. -/
def MarkStep : Prop := ∀ (I : AnnularCut) (x : DirectedPair) (a b : Passage) (s t₁ t₂ : ℝ),
  CutOf I x.1 s → PairOf a b x s → Exits I x t₁ t₂ → ∀ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) →
    (∀ u ∈ Icc (0:ℝ) 1, (β u).re ∈ Icc 0 I.modulus) → (∀ u ∈ Icc (0:ℝ) 1, I.logPoint (β u) = piece x.2 t₁ t₂ u) →
      ∃ k : ℤ, β 0 = deck k ((I.force : ℂ) * Complex.I)

/-- **Open.** The words of `IGBlueprint.E3.order_of_lifts`. -/
def OrderStep : Prop := ∀ (I : AnnularCut) (x : DirectedPair) (a b : Passage) (s : ℝ),
  CutOf I x.1 s → PairOf a b x s → ∀ (a₁ a₂ b₁ b₂ : ℝ) (β₁ β₂ : ℝ → ℂ),
    Lifted I false x.1 a₁ a₂ β₁ → Lifted I true x.2 b₁ b₂ β₂ → Ordering I β₁ β₂

end IGBlueprint.Lib.N78_SexFin
