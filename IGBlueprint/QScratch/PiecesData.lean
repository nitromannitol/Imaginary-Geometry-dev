import IGBlueprint.QScratch.E4Obs

/-! C1 of the root of `decor_cross` (node 78.1): the marks of the two observed lines, read in the disk chart. By w1.
NOT to be used before igx-s1 has read it.

`trueDec p e m` is a function of the experiment and of the two observed lines `m` alone.

* `F` = the disk chart of the region (`diskChart`, unit disk to the component of 0 off the two lines).
* `G = log ∘ F ∘ exp` on the closed left half plane (off the pole), `G ζ - ζ → log F'(0)` at `-∞`. The angle `y` of the
  disk is the point `i y`; going up, the region is on the left.
* Receiver of `j`: the angles where the boundary runs along the arc `e.arc j` of line `j`, from the side from which path
  `j` arrives. The seed of `j` lies above path `j` (in logarithmic coordinates) iff `e.side j ≠ j`, so on `Base` (where
  `e.side false ≠ e.side true`) iff `e.side false`, for both `j`. Seed above: the path arrives from the right of the line,
  the boundary runs against the line (`RunsDown`). Seed below: from the left, `RunsUp`.
* Offsets: 0 for the first line; for the second, the turn which puts its receiver between the first one and its next copy.
* Lift of line `j`: the continuous logarithm which passes through `G` at the middle of its receiver, moved by the offset.
* Height at `y`: if near `y` the boundary `G` runs along the `k`-th turn of the lift of line `j`, forward in time,
  `πχ/2 - λ - (j ? d : 0) - k r`; backward, `λ - 3πχ/2 - (j ? d : 0) - k r`. Self-contacts and contacts of the two
  lines change nothing unless `j`, `k` or the direction changes, so there are finitely many jumps.

Why these numbers: a flow line has `-λ' + χ·winding` on its left and `λ' + χ·winding` on its right, `λ' = λ - πχ/2`, and
the coordinate change subtracts `χ arg F'`. Along a side the winding of the line and of the boundary differ by 0 (same
direction) or `-π` (opposite), whatever the line does elsewhere. The same numbers in the half plane chart are
`coneHeights` of `LensFields` (node 29.7). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

namespace Datum

/-- The two lines with no marks. `region` and `diskChart` read `paths` only. -/
def bare (e : Exp) (m : Curve × Curve) : OuterObservation :=
  ⟨m, fun _ => (0, 0), [], fun _ => 0, e.seed, fun j => (e.seed j, e.radius j)⟩

def lineOf (m : Curve × Curve) (j : Bool) : Curve := if j then m.2 else m.1

/-- The boundary point of the region at disk angle `y`. -/
def edge (e : Exp) (m : Curve × Curve) (y : ℝ) : Sph := (bare e m).diskChart (pt (cis y))

/-- Near `x` the boundary of the region runs along line `j` forward in time. -/
def RunsUp (e : Exp) (m : Curve × Curve) (j : Bool) (x : ℝ) : Prop :=
  ∃ ε > 0, ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo (x - ε) (x + ε)) ∧
    ∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ (lineOf m j).run (τ y) = edge e m y

/-- Near `x` the boundary of the region runs along line `j` backward in time. -/
def RunsDown (e : Exp) (m : Curve × Curve) (j : Bool) (x : ℝ) : Prop :=
  ∃ ε > 0, ∃ τ : ℝ → ℝ, StrictAntiOn τ (Ioo (x - ε) (x + ε)) ∧
    ∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ (lineOf m j).run (τ y) = edge e m y

/-- All disk angles (all turns) at which the receiver of `j` is seen from the side of the arriving path. -/
def receiverSet (e : Exp) (m : Curve × Curve) (j : Bool) : Set ℝ :=
  {x | edge e m x ∈ (lineOf m j).run '' e.arc j ∧
    (if e.side false then RunsDown e m j x else RunsUp e m j x)}

def midTime (e : Exp) (j : Bool) : ℝ := (((e.2.2.2.2 j).1 : ℝ) + ((e.2.2.2.2 j).2 : ℝ)) / 2

/-- The angle in one turn at which the middle of the receiver arc is seen. -/
def midAngle (e : Exp) (m : Curve × Curve) (j : Bool) : ℝ :=
  Classical.epsilon fun x => x ∈ Ico (0 : ℝ) fullTurn ∧ x ∈ receiverSet e m j ∧
    (lineOf m j).run (midTime e j) = edge e m x

/-- The interval of `receiverSet` which holds `midAngle`. -/
def receiverEnds (e : Exp) (m : Curve × Curve) (j : Bool) : ℝ × ℝ :=
  (sInf {y | y ≤ midAngle e m j ∧ Icc y (midAngle e m j) ⊆ receiverSet e m j},
    sSup {y | midAngle e m j ≤ y ∧ Icc (midAngle e m j) y ⊆ receiverSet e m j})

def offsets (e : Exp) (m : Curve × Curve) (j : Bool) : ℤ :=
  if j then ⌊(midAngle e m false - midAngle e m true) / fullTurn⌋ + 1 else 0

/-- Where `G` is taken: the closed left half plane off the preimages of the pole. -/
def logDom (e : Exp) (m : Curve × Curve) : Set ℂ :=
  {ζ | ζ.re ≤ 0 ∧ (bare e m).diskChart (pt (Complex.exp ζ)) ≠ pole}

def IsLogChart (e : Exp) (m : Curve × Curve) (G : ℂ → ℂ) : Prop :=
  ContinuousOn G (logDom e m) ∧
    (∀ ζ ∈ logDom e m, Complex.exp (G ζ) = value ((bare e m).diskChart (pt (Complex.exp ζ)))) ∧
    Tendsto (fun ζ => G ζ - ζ) (comap Complex.re atBot ⊓ 𝓟 (logDom e m))
      (𝓝 ((Real.log (deriv (localCoord (bare e m).diskChart) 0).re : ℝ) : ℂ))

def logChart (e : Exp) (m : Curve × Curve) : ℂ → ℂ := Classical.epsilon (IsLogChart e m)

/-- `log` of the boundary point at disk angle `y`, continuous along the circle; one turn of `y` adds `2πi`. -/
def edgeLog (e : Exp) (m : Curve × Curve) (y : ℝ) : ℂ := logChart e m ((y : ℂ) * Complex.I)

def IsLineLift (e : Exp) (m : Curve × Curve) (j : Bool) (Λ : ℝ → ℂ) : Prop :=
  ContinuousOn Λ (Ico (0 : ℝ) 1) ∧ (∀ t ∈ Ico (0 : ℝ) 1, Complex.exp (Λ t) = value ((lineOf m j).run t)) ∧
    Λ (midTime e j) = edgeLog e m (midAngle e m j + fullTurn * (offsets e m j : ℝ))

def lineLift (e : Exp) (m : Curve × Curve) (j : Bool) : ℝ → ℂ := Classical.epsilon (IsLineLift e m j)

/-- The left side of a line that goes up. -/
def leftValue (p : PairParameters) : ℝ := π * chi p.q / 2 - lam p.q

/-- The right side of a line that goes down. -/
def rightValue (p : PairParameters) : ℝ := lam p.q - 3 * π * chi p.q / 2

def colour (p : PairParameters) (j : Bool) : ℝ := if j then p.d else 0

/-- Near `x` the datum is `v`. -/
def HeightAt (p : PairParameters) (e : Exp) (m : Curve × Curve) (x v : ℝ) : Prop :=
  ∃ j : Bool, ∃ k : ℤ, ∃ ε > 0, ∃ τ : ℝ → ℝ,
    (∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧
      edgeLog e m y = lineLift e m j (τ y) + (k : ℂ) * (fullTurn : ℂ) * Complex.I) ∧
    (StrictMonoOn τ (Ioo (x - ε) (x + ε)) ∧ v = leftValue p - colour p j - (k : ℝ) * p.r ∨
      StrictAntiOn τ (Ioo (x - ε) (x + ε)) ∧ v = rightValue p - colour p j - (k : ℝ) * p.r)

/-- The datum just above `x` (the step function is continuous from the right). -/
def heightFrom (p : PairParameters) (e : Exp) (m : Curve × Curve) (x : ℝ) : ℝ :=
  Classical.epsilon fun v => ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), HeightAt p e m y v

def breaks (p : PairParameters) (e : Exp) (m : Curve × Curve) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) fullTurn | ¬ ∃ ε > 0, ∀ y ∈ Ioo (x - ε) (x + ε), heightFrom p e m y = heightFrom p e m x}

/-- The first value at 0, then the differences at the breaks in order. `[]` if there are infinitely many breaks. -/
def jumps (p : PairParameters) (e : Exp) (m : Curve × Curve) : Marks :=
  if h : (breaks p e m).Finite then
    let l := h.toFinset.sort (· ≤ ·)
    (0, heightFrom p e m 0) ::
      List.zipWith (fun a b => (b, heightFrom p e m b - heightFrom p e m a)) (0 :: l) l
  else []

/-- The marks of the two lines. -/
def trueDec (p : PairParameters) (e : Exp) (m : Curve × Curve) : Dec :=
  (receiverEnds e m, jumps p e m, offsets e m)

end Datum

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The chart of the observation is the chart of the two lines. -/
theorem diskChart_obs (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) :
    (obs e δ x γ).diskChart = (Datum.bare e (line e x γ false, line e x γ true)).diskChart := rfl

/-- On `Base`, a.e., `δ` is the marks of the two observed lines. -/
def TrueData (δ : Decor) : Prop :=
  ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) →
      δ e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true) =
        Datum.trueDec p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true)

/-- Piece: a measurable marking with the true marks. -/
theorem decor_exists (hp : p.good) (hP : OrderedResampling p P) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ TrueData p P δ := by
  sorry

/-- Piece: the true marks are a good observation, matched, and the paths arrive at the receivers. -/
theorem goodOn_of_trueData (hp : p.good) (hP : OrderedResampling p P) (δ : Decor) (h : TrueData p P δ) :
    GoodOn p P δ := by
  sorry

#print axioms diskChart_obs

end IGBlueprint.E3
