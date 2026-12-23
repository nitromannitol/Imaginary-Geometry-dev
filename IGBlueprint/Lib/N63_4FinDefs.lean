import IGBlueprint.LandingCharts
import IGBlueprint.S63GraphsData
import IGBlueprint.Lib.N62_7FinDefs
import IGBlueprint.Lib.N38_3FinDefs
import IGBlueprint.Lib.N36_2FinDefs

/-!
# Node 63.4: the definitions with parameters, and the steps

The definitions which read `flipField`, the graph in `Arrival.attempt` or `radialTarget` are written with parameters `F`, `G`, `X` for
these three. `Statement` is 63.4.

The value of `θ` is only used through `π/2 ≤ θ < 3π/2`. The steps (each stands alone):
* `PositiveStep`: the event has positive probability before the comparison of the traces;
* `NearStep`: near `0` the interior target meets the real line in a set of dimension at most `2/5`;
* `WestStep` (deterministic): the western word is illegal and its attempt runs along the whole western ray;
* `EastStep`: the eastern attempt meets each neighborhood of `-∞` in a set of dimension at least `dd k q`, `q` its western total. It
  follows from `FarStep` (a chord near its end), which follows from `RootStep` (a chord near its start) and node 6.3;
* `ChartStep` (deterministic): the slit chart does not decrease the dimension of a set of points beyond the western corner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit viewed)
open IGBlueprint.Lib.N38_3Fin (dd)

/-! ### The definitions of 63.4 with free parameters -/

section Param

variable (F : HField → HField) (G : (ℝ × Word) × HField → Curve) (X : ℝ → Word → ℂ → HField → Curve)

/-- `Arrival.attempt`. -/
def attempt (a : Arrival) (s : Side) :=
  let b := a.singleData s
  let h := shift (viewed F a s) (s.sign*a.cornerShift s)
  let v := a.singleWord s
  if v.legal then G ((a.k,v),h) else
    (Outward.result a.k b [foreverTurn 0 .right] h).state.past

/-- `Arrival.singleArc`. -/
def singleArc (a : Arrival) (s : Side) := (attempt F G a s).map (a.place s)

/-- `noDirectCorner`. -/
def noDirect (θ : ℝ) (g : HField) :=
  let a := outwardArrival 5 .bare Complex.I θ g
  let X := (X 5 .bare Complex.I g).map exchange
  a.jumpLaw ∧ a.x ∈ Ioo (-2) (-1) ∧ a.index = -1 ∧
    ∀ s, ¬ (singleArc F G a s).trace ⊆ X.trace

/-- The text of 63.4. -/
def Text : Prop :=
  0 < Word.bare.field 5 {g | noDirect F G X (π/2) g} ∧
  0 < Word.bare.field 5 {g | noDirect F G X 2 g}

end Param

/-- 63.4. -/
def Statement : Prop := Text N43_3Fin.flip N47_2Fin.jointGraph N33_1Rep.interiorTarget

/-! ### The steps -/

/-- The arrival of 63.4. -/
abbrev arr (θ : ℝ) : HField → Arrival := outwardArrival 5 .bare Complex.I θ

/-- The dual variance. -/
def k5 : ℝ := dual 5

/-- A landing in the interval `(-2, -1)` with the integer `-1`. -/
structure Hit (a : Arrival) : Prop where
  hit : a.regularHit
  law : a.jumpLaw
  mem : a.x ∈ Ioo (-2) (-1)
  index : a.index = -1

/-- **The event has positive probability.** -/
def PositiveStep : Prop := ∀ θ ∈ Ico (π/2) (3*π/2), 0 < Word.bare.field 5 {g | Hit (arr θ g)}

/-- The slit data at almost every regular landing. -/
def KnownStep : Prop := ∀ θ, ∀ᵐ g ∂Word.bare.field 5, (arr θ g).regularHit →
  let a := arr θ g
  Slit a.stem a.z a.x a.port a.seam

/-- **The interior target near `0`.** -/
def NearStep : Prop := ∀ᵐ g ∂Word.bare.field 5, ∃ ε > 0,
  dimH {y ∈ Ioo 0 ε | realPt y ∈ (N33_1Rep.interiorTarget 5 .bare Complex.I g).trace} ≤ ENNReal.ofReal (2/5)

/-- **The western attempt** runs along the western ray. -/
def WestStep : Prop := ∀ θ ∈ Ico (π/2) (3*π/2), ∀ g, let a := arr θ g
  Hit a → Slit a.stem a.z a.x a.port a.seam →
    ∀ y < a.x, realPt y ∈ (singleArc N43_3Fin.flip N47_2Fin.jointGraph a .left).trace

/-- The curve `c` lies in the closed half-plane and meets each neighborhood of `-∞` in a set of dimension at least `d`. -/
def Far (d : ℝ≥0∞) (c : Curve) : Prop :=
  c.trace ⊆ closure half ∧ ∀ M : ℝ, d ≤ dimH (c.realTrace ∩ Iio (-M))

/-- The western total of the eastern word. -/
def qe (θ : ℝ) : ℝ := -1 - 4/5*(θ/(2*π))

/-- The numbers of the eastern word. -/
def EastWord : Prop := ∀ θ ∈ Ico (π/2) (3*π/2), ∀ g, let a := arr θ g
  Hit a → Slit a.stem a.z a.x a.port a.seam → (a.singleWord .right).legal ∧ (a.singleWord .right).total .left = qe θ

/-- **The eastern attempt near `-∞`.** -/
def EastStep : Prop := ∀ θ ∈ Ico (π/2) (3*π/2), ∀ᵐ g ∂Word.bare.field 5, let a := arr θ g
  Hit a → Far (dd k5 (qe θ)) (attempt N43_3Fin.flip N47_2Fin.jointGraph a .right)

/-- **A chord near its end.** -/
def FarStep : Prop := ∀ (k : ℝ) (v : Word), flowing k → v.legal → crit k < v.total .left → v.total .left < avoid k →
  ∀ᵐ c ∂chordal k v, Far (dd k (v.total .left)) c

/-- The curve `c` from `0` meets the positive ray near its start in sets of dimension at least `d`. -/
def Root (d : ℝ≥0∞) (c : Curve) : Prop :=
  ∀ r > 0, ∀ e > 0, d ≤ dimH ((c.stub r).realTrace ∩ Ioo 0 e)

/-- **A chord near its start**, with one weight on each side. -/
def RootStep : Prop := ∀ (k ρ σ : ℝ), 0 < k → -2 < ρ → -2 < σ → crit k < σ → σ < avoid k →
  ∀ᵐ c ∂adjLaw k ρ σ, Root (dd k σ) c

/-- **The slit chart does not decrease dimensions** beyond the western corner. The points are read near `0` after the exchange. -/
def ChartStep : Prop := ∀ (A : Curve) (z : ℂ) (x : ℝ) (e : Side → ℝ) (p : ℝ), Slit A z x e p → ∀ (d : ℝ≥0∞) (S : Set ℝ),
  (∀ M : ℝ, d ≤ dimH (S ∩ Iio (-M))) → ∀ ε > 0,
    d ≤ dimH {y ∈ Ioo 0 ε | ∃ t ∈ S, exchange (A.hydroChart (realPt (e .right + t))) = realPt y}

end IGBlueprint.Lib.N63_4Fin
