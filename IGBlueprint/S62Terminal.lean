import IGBlueprint.RealReadings
import IGBlueprint.S60Shore

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A held stage has already absorbed the real angle into the
field. Its initial data include all the genuine probes that will
be used for this comparison. Two stages need no joint Markov law. -/

structure HeldStage where
  w : Word
  probes : ℕ → ℝ
  h : HField
  X : Stage

def heldLaw {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (D : Ω → HeldStage) :=
  Conditional P (fun x => ((D x).w,(D x).probes)) (fun x => ((D x).X,(D x).h))
    (fun b J => b.1.ready ∧ J ≪ coupled k b.1)

structure EndChart where
  f : SphereMap
  arg : ℂ → ℝ

namespace EndChart

def base (r : ℝ) := pt '' closure (halfDisk r)
def coord (F : EndChart) := localCoord F.f
def inv (F : EndChart) (r : ℝ) := InverseOn F.f (base r)
def pull (F : EndChart) (k r : ℝ) (h : HField) := coordField (hCap r) F.coord F.arg (chi k) h

/-- The reference chart is centered at 0. Its real s ray
represents the genuine side. At infinity the signs reverse. -/
def sector (F : EndChart) (r : ℝ) (s : Side) (y : Sph) :=
  let R := if y = pole then s.opp else s
  0 < r ∧ F.f (pt 0) = y ∧
  ContinuousOn F.f (base r) ∧ InjOn F.f (base r) ∧
  F.f '' base r ∈ 𝓝[closure half] y ∧
  DifferentiableOn ℂ F.coord (halfDisk r) ∧ MapsTo F.f (pt '' halfDisk r) half ∧
  Lift (halfDisk r) F.coord F.arg ∧
  ∀ v ∈ Ioo (0 : ℝ) r,
    F.f (realPt (s.sign*v)) ∈ R.physicalRay ∧
    F.f (realPt (-s.sign*v)) ∈ R.opp.physicalRay ∧
    Tendsto F.arg (𝓝[halfDisk r] ((s.sign*v : ℝ) : ℂ)) (𝓝 0)

def available (F : EndChart) (D : HeldStage) (s : Side) (r x : ℝ) :=
  x ∈ Ioo 0 r ∧ F.f (realPt (s.sign*x)) ∈ realPt '' range D.probes

def carries (F : EndChart) (D : HeldStage) (r : ℝ) (A : Curve) :=
  A.trace ⊆ F.f '' base r ∧ A.subarc D.X.path

end EndChart

def terminalWeights (D : HeldStage) (s : Side) (g m : ℝ) :=
  D.w.total s = g ∧ D.w.total s.opp = m

def sharedSector (k r : ℝ) (s : Side) (A B : HeldStage) (F G : EndChart) :=
  F.sector r s.opp pole ∧ G.sector r s.opp pole ∧ F.pull k r A.h = G.pull k r B.h ∧
    Ioo 0 r ⊆ closure {x | F.available A s.opp r x ∧ G.available B s.opp r x}

def commonTerminal (r : ℝ) (A B : HeldStage) (F G : EndChart) :=
  ∃ u ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
    let X := A.X.path.part u 1
    let Y := B.X.path.part v 1
    F.carries A r X ∧ G.carries B r Y ∧
      X.map (F.inv r) = Y.map (G.inv r)

/-- 62.4. Probes in the two systems need only have a common
dense subfamily. Each conditional law is tested separately.
Earlier separated intervals need not be legal. -/
theorem n62_4 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ) (A B : Ω → HeldStage)
    (hk : flowing k) (hP : IsProbabilityMeasure P) (ha : heldLaw k P A) (hb : heldLaw k P B) :
    ∀ᵐ x ∂P, ∀ s g m, g ∈ Ioo (-2) (avoid k) → -2 < m →
      terminalWeights (A x) s g m → terminalWeights (B x) s g m →
      (A x).X.life = ⊤ → (B x).X.life = ⊤ →
      ∀ r F G, sharedSector k r s (A x) (B x) F G →
        commonTerminal r (A x) (B x) F G := by
  sorry

end IGBlueprint
