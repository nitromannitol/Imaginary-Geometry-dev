import IGBlueprint.StripFactor

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! §13. Both stubs point into the disk. Distinct copies of a root
are addressed on distinct open rays of a slit chart. -/

abbrev StubPair := Curve × Curve
abbrev Channel := Option Shields

def Curve.intoEnds (x : Curve) := (x,x.rev)

def takeStubs (n : ℝ) (x : Curve) : StubPair :=
  (x.through (atLevel (-n)),x.rev.through (atLevel n))

def StubPair.attach (e : StubPair) (y : Curve) := (e.1.join y.rev).join e.2.rev

def StubPair.dist (e f : StubPair) := max (e.1.fd f.1) (e.2.fd f.2)

def StubPair.inside (e : StubPair) (U : Region) (n : ℝ) :=
  0 < n ∧ e.1.Simple ∧ e.2.Simple ∧ Disjoint e.1.trace e.2.trace ∧
  e.1.start = pt 0 ∧ e.2.start = pole ∧
  e.1.finish ∈ atLevel (-n) ∧ e.2.finish ∈ atLevel n ∧
  (∀ t ∈ Ico 0 1, low (-n) (e.1.run t) ∧ high n (e.2.run t)) ∧
  e.1.run '' Ioc 0 1 ⊆ U ∧ e.2.run '' Ioc 0 1 ⊆ U

def preMark (f : SphereMap) (s : Side) (z : Sph) : ℝ :=
  Classical.epsilon fun x => x ∈ s.ray ∧ f (realPt x) = z

def Word.atA (w : Word) (f : SphereMap) (s : Side) : Marks :=
  (w.atSide s).map fun m => (preMark f s (realPt m.1),m.2)

def Word.atBoth (w : Word) (g : SphereMap) (s : Side) : Marks :=
  (preMark g s pole,w.total s.opp) ::
    ((w.atSide s.opp).reverse.map fun m => (preMark g s (realPt m.1),-m.2))

def Word.afterA (w : Word) (f : SphereMap) : Word := ⟨w.atA f .left,w.atA f .right⟩
def Word.fromB (w : Word) (g : SphereMap) : Word :=
  ⟨w.atBoth g .left,w.atBoth g .right⟩

/-- Reversal on the first-slit disk. All entries in the list are now
separated, including each copy of the original opening. -/
def slitPower (k : ℝ) (l : Marks) (c : Curve) :=
  ∏ i : Fin l.length, let m := l.get i
                     sideD c m.1 ^ ((4-k)*m.2/(2*k))

/-- The three products of IG.tex 2853–2865. The terminal pair factor
appears only for consecutive indices. -/
def fullF (k : ℝ) (l : Marks) (c : Curve) :=
  let x := fun i => (l.get i).1
  let b := fun i => (l.get i).2
  let s := fun i => ∑ j : Fin l.length, if j ≤ i then b j else 0
  (∏ i, sideD c (x i) ^ hExponent k (b i)) *
  (∏ i, ∏ j, if i < j then (1 - sideRatio c (x i) (x j)) ^ (b i*b j/(2*k)) else 1) *
  (∏ i, ∏ j, if i.val+1 = j.val then sideRatio c (x i) (x j) ^ hExponent k (s i) else 1)

namespace Channel

def good (G : Channel) := ∀ s, G = some s → usable s

def region : Channel → Region
  | none => half
  | some s => betweenChart s.1 s.2 '' half

def input : Channel → Profile → ℝ → Measure Curve
  | none, p, k => p.Q k
  | some s, p, k => p.redraw k s

def data : Channel → Profile → ℝ → Word
  | none, p, k => p.protectedWord k
  | some _, _, k => .adjacent (avoid k) (avoid k)

def tilt : Channel → Profile → ℝ → Curve → ℝ
  | none, p, k, x => p.density k x
  | some _, _, _, _ => 1

def approaches (G : Channel) (U : ℕ → Channel) : Prop :=
  match G with
  | none => ∀ᶠ i in atTop, U i = none
  | some s => ∃ t : ℕ → Shields, (∀ᶠ i in atTop, U i = some (t i)) ∧
      directedLimit atTop (Prod.fst ∘ t) s.1 ∧ directedLimit atTop (Prod.snd ∘ t) s.2

def chartA (G : Channel) (e : StubPair) :=
  Classical.epsilon fun f => ChordChart f (G.region \ e.1.trace) e.1.finish pole

def chartB (G : Channel) (e : StubPair) :=
  Classical.epsilon fun g => ChordChart g (G.region \ (e.1.trace ∪ e.2.trace))
    e.2.finish e.1.finish

def admitted (G : Channel) (e : StubPair) (n : ℝ) (x : Curve) :=
  G.good ∧ e.inside G.region n ∧ Middle x ∧ x.openTrace ⊆ G.region ∧ takeStubs n x = e

def fromA (G : Channel) (e : StubPair) (x : Curve) :=
  (x.after e.1).map (InverseOn (G.chartA e) (closure half))

def betweenStubs (G : Channel) (e : StubPair) (x : Curve) :=
  (x.between e.2.finish e.1.finish).map (InverseOn (G.chartB e) (closure half))

def V (G : Channel) (p : Profile) (k : ℝ) (e : StubPair) :=
  (G.data p k).fromB (G.chartB e)

def attachLaw (G : Channel) (e : StubPair) (k : ℝ) (w : Word) :=
  (chordIn (G.chartB e) k w).map e.attach

def base (G : Channel) (k : ℝ) (e : StubPair) := G.attachLaw e k .bare

def U (G : Channel) (p : Profile) (k : ℝ) (e : StubPair) :=
  G.attachLaw e k (G.V p k e)

def W (G : Channel) (p : Profile) (k : ℝ) (e : StubPair) (x : Curve) :=
  let y := G.fromA e x
  let w := (G.data p k).afterA (G.chartA e)
  G.tilt p k x * slitPower k w.left y * slitPower k w.right y

def R (G : Channel) (p : Profile) (k : ℝ) (e : StubPair) :=
  weight (G.U p k e) (G.W p k e)

def density (G : Channel) (p : Profile) (k : ℝ) (e : StubPair) (x : Curve) :=
  let c := G.betweenStubs e x
  let v := G.V p k e
  G.W p k e x * fullF k v.left c * fullF k v.right c

def conditioned (G : Channel) (p : Profile) (k n : ℝ) (μ : Measure Curve) :=
  Given μ (takeStubs n) id (normalize ∘ G.R p k) ∧
  ∀ᵐ e ∂μ.map (takeStubs n), e.inside G.region n ∧
    0 < G.R p k e univ ∧ G.R p k e univ < ⊤

end Channel

def whole : Channel := none

end IGBlueprint
