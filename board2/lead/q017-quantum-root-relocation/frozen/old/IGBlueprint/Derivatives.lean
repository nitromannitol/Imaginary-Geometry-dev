import IGBlueprint.Pockets

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §6. The physical change of chart for an end exchange is J(z) = -1/z.
List positions are transported *and* their order reverses. -/

def changeEnds (c : Curve) := c.rev.map exchange
def reverseLaw (μ : Measure Curve) := μ.map changeEnds

def Word.checkSide (w : Word) (s : Side) : Marks :=
  (0, w.total s) :: (((w.atSide s).filter (fun m => m.1 ≠ 0)).reverse.map
    (fun m => (-(m.1)⁻¹, -m.2)))

def Word.check (w : Word) : Word := ⟨w.checkSide .right, w.checkSide .left⟩

def Word.atMostOne (w : Word) : Prop := ∀ s, (w.sites s \ {0}).Subsingleton

def Word.limited (w : Word) (n : ℕ) (B : ℝ) : Prop :=
  w.left.length + w.right.length ≤ n ∧ ∀ s, ∀ m ∈ w.atSide s, |m.2| ≤ B

def Holder (c : Curve) (s : Side) (w : Word) : Prop :=
  c.Simple ∧ halfChord c ∧ noRealInterval c s ∧ Disjoint (w.sites s \ {0}) c.realTrace

instance : Inhabited Pocket := ⟨⟨.left,0,1,⊤,id,fun _ => 0⟩⟩

def incident (c : Curve) (x : ℝ) : Pocket :=
  Classical.epsilon fun p : Pocket => p.ofChord c ∧ realPt x ∈ p.base ∧
    p.chart (realPt p.side.sign) = realPt x ∧
    (∀ z ∉ closure half, p.chart z = pole) ∧ ∀ z ∉ H, p.arg z = 0

def Pocket.realInv (p : Pocket) (x : ℝ) : ℝ :=
  (value (InverseOn p.chart (closure half) (realPt x))).re

/-- The free scale in the forward chart cancels. At the chosen point the
normalized chart is ψ / |ψ(x)| and its absolute derivative is used. -/
def sideD (c : Curve) (x : ℝ) : ℝ :=
  let g := (incident c x).realInv
  |x * deriv g x / g x|

/-- Use a common chart for each ratio. -/
def sideRatio (c : Curve) (x y : ℝ) : ℝ :=
  let g := (incident c y).realInv
  |g x / g y|

def reversalExponent (k b : ℝ) : ℝ := (k-4) / (2*k) * b

/-- Input positions and increments are the OLD ones. -/
def sideTilt (k : ℝ) (l : Marks) (c : Curve) : ℝ :=
  ∏ i : Fin l.length, let m := l.get i
                      if m.1 = 0 then 1 else
                        sideD c (-(m.1)⁻¹) ^ reversalExponent k (-m.2)

def powers (k : ℝ) (w : Word) (c : Curve) :=
  sideTilt k w.right c * sideTilt k w.left c

def ReversalByPowers (k : ℝ) (w : Word) : Prop :=
  IsTilt (reverseLaw (chordal k w)) (chordal k w.check) (powers k w)

def withinHolderD (C Y : Curve) (x : ℝ) : ℝ :=
  let p := incident C x
  sideD (p.branch Y) (p.realInv x)

def componentProduct (k : ℝ) (C Y : Curve) (l : Marks) : ℝ :=
  ∏ i : Fin l.length, let m := l.get i
                      if m.1 = 0 then 1 else
                        withinHolderD C Y (-(m.1)⁻¹) ^ reversalExponent k (-m.2)

/-- Two agreeing, nonconstant end arcs and closed middle portions
which miss the entire closed genuine shore. -/
def SameEndsOff (s : Side) (c d : Curve) : Prop :=
  ∃ a b u v : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ 0 < u ∧ u ≤ v ∧ v < 1 ∧
    c.part 0 a = d.part 0 u ∧ c.part b 1 = d.part v 1 ∧
    Disjoint ((c.part a b).trace ∪ (d.part u v).trace) (closure s.physicalRay)

end IGBlueprint
