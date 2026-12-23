import IGBlueprint.Lib.Steps79

/-!
# Node 79.1, step 1b (`crossing_rules`): the parts

The pair `(first line, second line)` of the field of the annulus, given that both land in their receivers, has the two conditional
laws of `twoRules`. `second = true` means: the first line is held and the second one moves.

Big parts: `HoldStep` (disks of the held line), `LawStep` (Gaussian law in the disks), `LevelStep` (the levels, calibration of the turns),
`MoveStep` (the moving line is the chord graph in each disk), `OrderStep` (order of two lines which land).
Small parts: `MatchStep`, `AtomStep`, `ReceiveStep`, `GaussStep`. `PosStep` is step 1a, the text of `crossing_positive`.
The assembly is in `N79_1RulBay`, `N79_1RulRnd`, `N79_1RulFre`, `N79_1RulTop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

/-! ### Words -/

/-- The held line. -/
def held (second : Bool) (x : DirectedPair) : Curve := if second then x.1 else x.2
/-- The moving line. -/
def moved (second : Bool) (x : DirectedPair) : Curve := if second then x.2 else x.1
/-- The pair with held line `A` and moving line `B`. -/
def pair (second : Bool) (A B : Curve) : DirectedPair := if second then (A,B) else (B,A)

/-- The field of the annulus on the event that the held line lands in its own receiver. No test of the moving line. -/
def onHeld (p : PairParameters) (I : AnnularCut) (second : Bool) : Measure (Fld I.window) :=
  (I.gaussian p).restrict {h | (held second (I.experiment p h)).finish ∈ I.receive (!second)}

/-- The complete disks. -/
def complete (I : AnnularCut) (A : Curve) (second : Bool) : Set Chamber :=
  {D ∈ I.disks A second | Disjoint (closure D.U) I.oneEdge}

/-- A last disk: its exit is on the outer edge. The exit may be any point of the edge interval of the disk. -/
def IsLast (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) : Prop :=
  D ∈ I.disks A second ∧ D.leave ∈ I.oneEdge

/-- The field of the moving line in the half-plane chart of `D`. `a` is a continuous argument of the derivative of the chart. The
second line is a line of the field raised by `d`. -/
def readDisk (p : PairParameters) (I : AnnularCut) (second : Bool) (D : Chamber) (a : ℂ → ℝ) (h : Fld I.window) : HField :=
  pullAdd hWin (fun z => localCoord (I.logPoint ∘ value) (localCoord D.chart z))
    (fun z => let w := localCoord D.chart z;
      -AnnularCut.γ p*(I.diskLift w).im - chi p.q*I.diskTurn w - chi p.q*a z + (if second then p.d else 0)) h

/-- `w` is a word which the rule prescribes for `D`. -/
def rightWord (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (w : Word) : Prop :=
  w.ready ∧ (D ∈ complete I A second → w = AnnularCut.word p second I A D) ∧
    (IsLast I A second D → AnnularCut.terminalWord p second I A D w)

/-- `K` is a version of the conditional law of the field given the held line. -/
def Version (p : PairParameters) (I : AnnularCut) (second : Bool) (K : Curve → Measure (Fld I.window)) : Prop :=
  Given (onHeld p I second) (fun h => held second (I.experiment p h)) id K

/-- `T` holds for every good situation and both directions. -/
def InAll (T : (p : PairParameters) → AnnularCut → Bool → Prop) : Prop :=
  ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) →
    ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → ∀ second : Bool, T p I second

/-! ### The big parts -/

/-- The held line and its translate leave countably many complete disks and a last disk at the edge, which is bounded and does not start
on the edge. -/
def HoldStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second,
  (complete I (held second (I.experiment p h)) second).Countable ∧
    ∃ D, IsLast I (held second (I.experiment p h)) second D ∧ pole ∉ closure D.U ∧ D.enter ∉ I.oneEdge

/-- Given the held line, the fields read in the disks are independent free fields with some harmonic means. -/
def LawStep : Prop := InAll fun p I second => ∀ K, Version p I second K →
  ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
    ∀ a : Chamber → ℂ → ℝ, (∀ D ∈ I.disks A second, Lift H (localCoord D.chart) (a D)) →
      ∃ m : Chamber → ℂ → ℝ,
        (∀ D ∈ I.disks A second, Harmonic H (m D) ∧
          HasLawOn (K A) (readDisk p I second D (a D)) (gffLaw hWin (m D))) ∧
        ∀ D₀, IsLast I A second D₀ →
          iIndepFun (fun D : {D // D ∈ complete I A second ∨ D = D₀} => readDisk p I second D.1 (a D.1)) (K A)

/-- In each disk the mean is the one of the word of the rule, after the argument `a`, which is known only up to full turns, has been
moved by a suitable number of full turns. -/
def LevelStep : Prop := InAll fun p I second => ∀ K, Version p I second K →
  ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
    ∀ D ∈ I.disks A second, ∀ a m : ℂ → ℝ, Lift H (localCoord D.chart) a → Harmonic H m →
      HasLawOn (K A) (readDisk p I second D a) (gffLaw hWin m) →
      ∃ (k : ℤ) (w : Word), rightWord p I A second D w ∧ Lift H (localCoord D.chart) (fun z => a z + fullTurn*k) ∧
        HasLawOn (K A) (readDisk p I second D (fun z => a z + fullTurn*k)) (w.field p.q)

/-- Given the held line, in each disk the moving line is the chord of the field read there, the disks are met one after the other, the
line lands, and what comes before the last disk is a function of the fields in the complete disks. -/
def MoveStep : Prop := InAll fun p I second => ∀ K, Version p I second K →
  ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
    ∀ (a : Chamber → ℂ → ℝ) (w : Chamber → Word),
      (∀ D ∈ I.disks A second, Lift H (localCoord D.chart) (a D) ∧ rightWord p I A second D (w D) ∧
        HasLawOn (K A) (readDisk p I second D (a D)) ((w D).field p.q)) →
      ∀ D₀, IsLast I A second D₀ →
        (∀ᵐ h ∂K A, let B := moved second (I.experiment p h)
          B.finish ∈ I.oneEdge ∧
          (∀ D ∈ complete I A second, ∀ C ∈ complete I A second, D ≠ C → D.prior C B ∨ C.prior D B) ∧
          (∀ D ∈ complete I A second,
            D.piece B = (graphPath p.q (w D) (readDisk p I second D (a D) h)).map D.chart) ∧
          B.after (B.through {D₀.enter}) =
            ((graphPath p.q (w D₀) (readDisk p I second D₀ (a D₀) h)).map D₀.chart).through I.oneEdge) ∧
        Recovers (K A) (fun h => fun D : complete I A second => readDisk p I second D.1 (a D.1) h)
          (fun h => (moved second (I.experiment p h)).through {D₀.enter})

/-- If the held line lands in its receiver and the moving line lands at all, then the pair is ordered. -/
def OrderStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second,
  (moved second (I.experiment p h)).finish ∈ I.oneEdge → I.ordered (I.experiment p h)

/-- Step 1a, the exact text of `crossing_positive`. -/
def PosStep : Prop := ∀ (p : PairParameters), p.good →
    (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) →
    ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → 0 < I.successProbability p

example : PosStep ↔ CrossingPositive := Iff.rfl

/-! ### The small parts -/

/-- Deterministic: if the pair crosses and the moving line stays in the last disk from its entrance on, then it has the first match there. -/
def MatchStep : Prop := ∀ I : AnnularCut, I.marked → ∀ (second : Bool) (A B : Curve) (D : Chamber),
  I.crossing (pair second A B) → IsLast I A second D →
  (B.after (B.through {D.enter})).start = D.enter → (B.after (B.through {D.enter})).trace ⊆ closure D.U →
    I.firstMatch D second B

/-- A chord stopped at a closed set off its start is equal to a given curve with probability zero. -/
def AtomStep : Prop := ∀ (q : ℝ) (w : Word) (f : SphereMap) (U E : Region) (x y : Sph), q ∈ Ioo 0 4 → w.ready →
  StripChart f U x y → IsClosed E → x ∉ E →
    ∀ c : Curve, ∀ᵐ A ∂chordal q w, (A.map f).through E ≠ c

/-- The receivers are Borel sets. -/
def ReceiveStep : Prop := ∀ I : AnnularCut, I.marked → ∀ s : Bool, MeasurableSet (I.receive s)

/-- The law of the field of the annulus is a probability law. -/
def GaussStep : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → IsProbabilityMeasure (I.gaussian p)

/-- The target. -/
def Target : Prop := ∀ (p : PairParameters), p.good →
    (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) →
    ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → I.twoRules p (I.selected p)

example : Target ↔ CrossingRules := Iff.rfl

/-! ### What the parts give for one held line -/

/-- `crossingKernel` before the selection, and the first match for every pair which crosses. -/
def FreeLaw (p : PairParameters) (I : AnnularCut) (second : Bool) (A : Curve) (ν : Measure Curve) : Prop :=
  IsProbabilityMeasure ν ∧
    (∃ G : Chamber → Curve → HField,
      (∀ D ∈ complete I A second, HasLawOn ν (fun B => ((D.piece B).map (InverseOn D.chart (closure half)),G D B))
        (paired p.q (AnnularCut.word p second I A D))) ∧
      iIndepFun (fun D : complete I A second => fun B =>
        (D.val.piece B,G D.val B)) ν) ∧
    (∃ D ∈ I.disks A second, (closure D.U ∩ I.oneEdge).Nonempty ∧
      ∃ w : Word, AnnularCut.terminalWord p second I A D w ∧
        let F := (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)
        Given ν (fun B => B.through {D.enter}) (fun B => B.after (B.through {D.enter})) (fun _ => F)) ∧
    (∀ᵐ B ∂ν, ∀ D ∈ complete I A second, ∀ C ∈ complete I A second, D ≠ C → D.prior C B ∨ C.prior D B) ∧
    (∀ᵐ B ∂ν, I.ordered (pair second A B)) ∧
    ∀ᵐ B ∂ν, I.crossing (pair second A B) → ∃ D ∈ I.disks A second, I.firstMatch D second B

end IGBlueprint.Lib.N79_1Rul
