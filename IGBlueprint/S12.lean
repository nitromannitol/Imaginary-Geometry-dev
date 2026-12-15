import IGBlueprint.StripFactor

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! J_h collapses the whole central band to a single point. First take
the quotient distance on points, then use the directed Fréchet distance.
This remembers returns from one end to the other in their joint order. -/

def centralDist (h : ℝ) (x : Sph) :=
  sInf {r | ∃ y ∈ band 0 |h|, r = sdist x y}

def collapsedDist (h : ℝ) (x y : Sph) :=
  min (sdist x y) (centralDist h x + centralDist h y)

def endDistance (h : ℝ) (c d : Curve) : ℝ :=
  sInf {r | ∃ f : unitInterval ≃o unitInterval,
    r = sSup (range fun t => collapsedDist h (c.rep t) (d.rep (f t)))}

def EndRecord (h : ℝ) := Quot (fun c d : Curve => endDistance h c d = 0)

def J (h : ℝ) : Curve → EndRecord h := Quot.mk (fun c d : Curve => endDistance h c d = 0)

instance (h : ℝ) : MeasurableSpace (EndRecord h) :=
  MeasurableSpace.generateFrom {A | ∃ c r, A = J h '' {d | endDistance h c d < r}}

def jWalk (h : ℝ) (w : Walks) :=
  ((J h w.1.1,J h w.1.2),(J h w.2.1,J h w.2.2))

def jRun (h : ℝ) (v : List Output) := v.map fun z => (jWalk h z.1,J h z.2)

def Profile.runLaw (p : Profile) (k : ℝ) : ℕ → Curve → Measure (List Output)
  | 0, _ => Measure.dirac []
  | n+1, x => (p.forward k x).bind fun z => (p.runLaw k n z.2).map (List.cons z)

def SameStubs (x y : Curve) := x.initialAgreement y ∧ x.rev.initialAgreement y.rev

def GermAndLimit {X : Type} [MeasurableSpace X] {Y : ℝ → Type}
    [∀ h, MeasurableSpace (Y h)] (P Q : Measure X) (obs : ∀ h, X → Y h) :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
  (∀ A, (∀ h : ℝ, 0 < h → Known (P + Q) (observed (obs h)) A) →
    P A = Q A ∧ ZeroOne P A) ∧
  Tendsto (fun h => tv (P.map (obs h)) (Q.map (obs h))) atTop (𝓝 0)

/-- 12.1. Taking the two inputs equal yields triviality for each input.
Agreement is tested on the completed joint germ under the sum law. -/
theorem n12_1 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    (∀ x y, Middle x → Middle y → SameStubs x y →
      GermAndLimit (p.K k x) (p.K k y) jWalk ∧
      ∀ n, GermAndLimit (p.runLaw k n x) (p.runLaw k n y) jRun) ∧
    ∀ s t, usable s → usable t → SameStubs s.1 t.1 → SameStubs s.2 t.2 →
      GermAndLimit (p.redraw k s) (p.redraw k t) J := by
  sorry

def Update.swap (z : Update) : Update := (z.new,z.draws,z.old)

/-- 12.2. Only invariance of the marginal is assumed. The walks include
the first pass, even when it differs from the exposed shield. -/
theorem n12_2 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (ν : Measure Curve) (A : Measure Update) (hA : p.stepLaw k ν A) (hs : A.map Update.new = ν) :
    A.map Update.swap = A ∧ Given A Update.draws Update.old (p.redraw k ∘ shields) := by
  sorry

end IGBlueprint
