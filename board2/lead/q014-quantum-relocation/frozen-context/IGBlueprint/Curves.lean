import IGBlueprint.Laws

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Directed curves, IG.tex 33–60 and 86–116. -/

abbrev Sph := OnePoint ℂ
def pole : Sph := OnePoint.infty
def pt (z : ℂ) : Sph := OnePoint.some z
def realPt (x : ℝ) : Sph := pt x
def value (p : Sph) : ℂ := p.elim 0 id
def atInfinity (f : ℂ → ℂ) : Sph → Sph := OnePoint.map f

instance : MeasurableSpace Sph := borel Sph

/-- Great-circle distance under stereographic projection to the unit sphere. -/
def sdist (x y : Sph) : ℝ :=
  let g := fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2)
  2 * Real.arcsin (x.elim (y.elim 0 (fun w => 1 / g w))
    (fun z => y.elim (1 / g z) (fun w => ‖z - w‖ / (g z * g w))))

def sBall (x : Sph) (r : ℝ) : Set Sph := {y | sdist x y < r}

def sDiam (A : Set Sph) : ℝ := sSup {d | ∃ x ∈ A, ∃ y ∈ A, d = sdist x y}

abbrev RawCurve := C(unitInterval, Sph)

def matchCost (f g : RawCurve) : ℝ :=
  sInf {r | ∃ e : unitInterval ≃o unitInterval,
    r = sSup (range fun u => sdist (f u) (g (e u)))}

def Curve := Quot (fun f g : RawCurve => matchCost f g = 0)

namespace Curve

def ofRaw : RawCurve → Curve := Quot.mk (fun f g : RawCurve => matchCost f g = 0)

instance : Inhabited Curve := ⟨ofRaw default⟩

/-- Invalid inputs are never used to represent a trace. -/
def ofFun (f : ℝ → Sph) : Curve :=
  ofRaw (Classical.epsilon (fun p : RawCurve => ∀ u, p u = f u))

def const (z : Sph) : Curve := ofFun fun _ => z

def fd (a b : Curve) : ℝ := matchCost (Quot.out a) (Quot.out b)

/-- Borel structure for the uniform Fréchet metric. -/
instance : MeasurableSpace Curve :=
  MeasurableSpace.generateFrom {A | ∃ a r, A = {b | fd a b < r}}

/-- Prefix variation above the mesh, invariant under nondecreasing changes of clock. -/
def truncatedVariation (p : RawCurve) (t : unitInterval) (δ : ℝ) : ℝ :=
  sSup {r | ∃ (n : ℕ) (u : ℕ → unitInterval), Monotone u ∧ u 0 = 0 ∧ u n = t ∧
    r = ∑ i ∈ Finset.range n, max (sdist (p (u i)) (p (u (i+1))) - δ) 0}

def clock (p : RawCurve) (t : unitInterval) : ℝ :=
  ∑' n : ℕ, let δ := (1/2 : ℝ) ^ (n+1)
            let v := truncatedVariation p t δ
            δ * v / (1 + v)

/-- The unique constant clock-speed representative, also for a singleton.
The arbitrary representatives in fd occur only under an invariant. -/
def rep (c : Curve) : RawCurve :=
  Classical.epsilon fun p => ofRaw p = c ∧ ∀ t, clock p t = (t : ℝ) * clock p 1

def run (c : Curve) (t : ℝ) : Sph :=
  if h : t ∈ unitInterval then c.rep ⟨t,h⟩ else if t < 0 then c.rep 0 else c.rep 1

def start (c : Curve) := c.run 0
def finish (c : Curve) := c.run 1
def trace (c : Curve) := c.run '' unitInterval
def openTrace (c : Curve) := c.run '' Ioo 0 1
def finiteTrace (c : Curve) : Set ℂ := pt ⁻¹' c.trace
def realTrace (c : Curve) : Set ℝ := realPt ⁻¹' c.trace

def Simple (c : Curve) : Prop := InjOn c.run unitInterval

def Nontrivial (c : Curve) : Prop := c.trace.Nontrivial

def part (c : Curve) (a b : ℝ) : Curve := ofFun fun s => c.run (a + (b-a)*s)

def rev (c : Curve) : Curve := c.part 1 0

def map (c : Curve) (f : Sph → Sph) : Curve := ofFun (f ∘ c.run)

/-- A join is used only on incident traversals. A pause at the join is invisible. -/
def join (a b : Curve) : Curve :=
  ofFun fun t => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1)

def Prefix (a b : Curve) : Prop := ∃ t ∈ unitInterval, b.part 0 t = a

def StrictPrefix (a b : Curve) : Prop := Prefix a b ∧ a ≠ b

def after (b a : Curve) : Curve :=
  Classical.epsilon fun c => ∃ t ∈ unitInterval, b.part 0 t = a ∧ b.part t 1 = c

def times (c : Curve) (p : Sph) := {t ∈ unitInterval | c.run t = p}

def firstTime (c : Curve) (A : Set Sph) : ℝ :=
  sInf (insert 1 {t ∈ unitInterval | c.run t ∈ A})

def through (c : Curve) (A : Set Sph) := c.part 0 (c.firstTime A)

def stub (c : Curve) (r : ℝ) := c.through (sBall c.start r)ᶜ

def visits (c : Curve) (p : Sph) : ℕ∞ := (c.times p).encard

end Curve

/-- Allows a rule that can fail. The stopping decision may use the whole
ordered cut. All extensions must report the identical cut. -/
structure PrefixStop where
  hits : Set Curve
  cut : Curve → Curve

def PrefixStop.Valid (S : PrefixStop) : Prop :=
  MeasurableSet S.hits ∧ Measurable S.cut ∧
  ∀ c ∈ S.hits, (S.cut c).Prefix c ∧
    ∀ d, (S.cut c).Prefix d → d ∈ S.hits ∧ S.cut d = S.cut c

def PrefixStop.live (S : PrefixStop) : Set Curve := {c ∈ S.hits | S.cut c ≠ c}

def PrefixStop.tail (S : PrefixStop) (c : Curve) := c.after (S.cut c)

/-- Local uniform convergence on a curve clock through changes of speed. -/
def directedLimit {ι : Type} (L : Filter ι) (c : ι → Curve) (a : Curve) : Prop :=
  Tendsto (fun i => (c i).fd a) L (𝓝 0)

def IsChord (U : Set Sph) (x y : Sph) (c : Curve) : Prop :=
  c.start = x ∧ c.finish = y ∧ c.trace ⊆ closure U

end IGBlueprint
