import IGBlueprint.GateLines

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A single-valued field on a comparison window. At a fixed visit
match the argument of its sheet with the log lift by the deck index j.
A change of index changes the additive offset by minus r per turn. -/

structure Sheet where
  z : ℂ
  log : ℂ → ℂ

namespace Sheet

def «over» (l : Sheet) (O : Window) :=
  DifferentiableOn ℂ l.log (points O) ∧ ∀ w ∈ points O, Complex.exp (l.log w) = w-l.z

def insertion (l : Sheet) (p : Seed) (w : ℂ) :=
  -p.A * (l.log w).im - p.b * (l.log w).re

def field (l : Sheet) (O : Window) (p : Seed) {U : Window} (h : Fld U) :=
  restrictField O h + regular O (l.insertion p)

def marked (l : Sheet) (U : Window) (γ : Ray) (s : ℝ) (j : ℤ) :=
  l.log (Ray.atPoint U l.z γ s) = deck j (Ray.logPath (around U l.z) γ s)

end Sheet

/-- A gate completion may be required to pass any fixed conull test
of the reference field and its canonical graphs. -/
def Typical (k : ℝ) (T : GatePair → Set HField) :=
  ∀ g, g.valid k → ∀ᵐ h ∂g.steps.law, h ∈ T g

structure GateChart where
  cap : Window
  map : ℂ → ℂ
  turn : ℂ → ℂ → ℝ
  arg : ℂ → ℝ

namespace GateChart

def good (C : GateChart) (O : Window) :=
  let V := points C.cap
  V ⊆ H ∧ IsConnected V ∧ DifferentiableOn ℂ C.map V ∧
  InjOn C.map V ∧ MapsTo C.map V (points O) ∧
  Lift V C.map C.arg ∧ PairLift V C.map C.turn ∧
  ∀ z ∈ V, Tendsto (C.turn z) (𝓝[≠] z) (𝓝 (C.arg z))

def carries (C : GateChart) (k : ℝ) (a : Passage) (s : ℝ) (v : Passage) (u : ℝ) :=
  v.gateArc u ∧ ∃ I : Set ℝ, I ∈ 𝓝 s ∧ I ⊆ a.I ∧
    ∃ t : ℝ → ℝ, t s = u ∧ MapsTo t I v.I ∧
      StrictMonoOn t I ∧ ContinuousOn t I ∧
      (∀ r ∈ I, v.pos (t r) ∈ points C.cap ∧ C.map (v.pos (t r)) = a.pos r) ∧
      ∀ r ∈ I, ∀ w ∈ I, r < w →
        a.offset + chi k * a.arg r w =
          v.offset + chi k * (v.arg (t r) (t w) + C.turn (v.pos (t r)) (v.pos (t w)))

end GateChart

def RealizedPair (k : ℝ) (T : GatePair → Set HField)
    {O : Window} (h : Fld O) (a b : Passage) (s t : ℝ) :=
  ∃ (g : GatePair) (H' : HField) (C : GateChart), g.valid k ∧ H' ∈ T g ∧ C.good O ∧
    coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H' ∧
    (∃ u, C.carries k a s (g.first k H') u) ∧
    (∃ v, C.carries k b t (g.second k H') v)

def LocalRule (k : ℝ) (T : GatePair → Set HField)
    {O : Window} (h : Fld O) (a b : Passage) (s t : ℝ) :=
  (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
  (¬ a.sameIn b s t → RealizedPair k T h a b s t ∧ a.rule b k s t) ∧
  (a.raises b k 0 → a.matchedOut b k s t ∨ ∃ e, a.onSide b s t e) ∧
  ¬ ∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ v < t ∧ a.piece s u = b.piece t v

end IGBlueprint
