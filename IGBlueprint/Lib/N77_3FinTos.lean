import IGBlueprint.Lib.N77_3FinSpc
import IGBlueprint.Lib.N77_3FinEqv
import IGBlueprint.Lib.N77_3FinFix
import IGBlueprint.Lib.N77_3FinFirst
import IGBlueprint.Lib.N77_3FinSecond

/-!
# Node 77.3: the last steps for the third clause

`SideZero`, `Land`, `EqHalf`, `SuHalf`: the steps between the finished comparison and the third clause, each a statement of its
own. `third_of`, `corrected_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The hypotheses of the third clause. -/
structure Rcv (q : ℝ) (B : Ribbon) (G U I : Region) (f : SphereMap) (w v : Word) : Prop where
  val : B.valid
  ends : endsFull B
  sits : Ribbon.sitsIn B f G
  hw : w.ready
  hv : v.ready
  shut : IsClosed U
  disj : Disjoint U G
  rel : ∃ O, IsOpen O ∧ I = O ∩ U ∩ frontier G
  land : trueLanding U I B.model
  low : ∀ᶠ r : ℝ in atTop, ∀ s : Side, B.chart (realPt (s.sign * r)) ∈ U ∨ -2 < w.cum s r
  same : ∀ (s : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → B.chart (realPt (s.sign * r)) ∈ B.endFlanks →
    Ribbon.access B f (realPt (s.sign * r)) (realPt (s.sign * t)) → crit q < w.cum s r ∧ w.cum s r = v.cum s t

/-- **Step 1.** The restarted word has the sum zero at the points which the chart maps to the sides of the path. -/
def SideZero : Prop :=
  ∀ (w : Word) (a : Stage) (T : ℝ≥0) (s : Side) (x : ℝ), N42_1Fin.Reg w a → w.ordered → 0 < T → (T : ℝ≥0∞) ≤ a.life →
    x ∈ s.ray → a.zipChart T (realPt x) ∈ half → (a.reword w T).cum s |x| = 0

/-- **Step 2.** The chord up to its first visit of a closed set `V` at the end of the middle path `c` is close to `c` with
positive probability. -/
def Land (k : ℝ) : Prop :=
  ∀ (w : Word) (c : Curve) (V : Set Sph) (R ε : ℝ), w.ready → Middle c → IsClosed V → pole ∈ V →
    (∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ V) →
    (∀ (s : Side) (r : ℝ), R < r → crit k < w.cum s r ∧ (realPt (s.sign * r) ∈ V ∨ -2 < w.cum s r)) → 0 < ε →
    ¬ ∀ᵐ X ∂chordal k w, ¬ (c.fd (X.through V) < ε ∧ (X.through V).finish ∈ V)

/-- **Step 3.** The two laws are equivalent. -/
def EqHalf (q : ℝ) : Prop :=
  ∀ (B : Ribbon) (G U I : Region) (f : SphereMap) (w v : Word), Rcv q B G U I f w v →
    Equivalent (Ribbon.stopped B U I B.chart q w) (Ribbon.stopped B U I f q v)

/-- **Step 4.** The model is in the support. -/
def SuHalf (q : ℝ) : Prop :=
  ∀ (B : Ribbon) (G U I : Region) (f : SphereMap) (w v : Word), Rcv q B G U I f w v →
    supportAt (Ribbon.stopped B U I B.chart q w) B.model

/-- **The third clause from its two halves.** -/
theorem third_of {q : ℝ} (h1 : EqHalf q) (h2 : SuHalf q) : thirdClause q :=
  fun B G U I f w v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    have H : Rcv q B G U I f w v := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
    ⟨h2 B G U I f w v H, h1 B G U I f w v H⟩

/-- **The corrected statement from the halves of its third clause.** -/
theorem corrected_of (h : ∀ q ∈ Ioo (0 : ℝ) 4, EqHalf q ∧ SuHalf q) : Corrected :=
  fun q _ _ hq hl hr => ⟨first hq hl hr, second_fix hq hl hr, third_of (h q hq).1 (h q hq).2⟩

end IGBlueprint.Lib.N77_3Fin
