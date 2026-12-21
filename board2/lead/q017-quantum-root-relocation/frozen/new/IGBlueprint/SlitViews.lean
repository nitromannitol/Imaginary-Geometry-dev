import IGBlueprint.ConeFaces

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Inherited kernels in simply connected windows, including
windows cut out after a free stopped tip. -/

structure SlitView where
  W : Window
  I : Set ℝ
  f : SphereMap
deriving Inhabited

abbrev Reply (C : Window) := Response × Fld C

namespace SlitView

def bank (v : SlitView) (x : ℝ) :=
  Curve.ofFun fun t => v.f (realPt (t*x))

def valid (v : SlitView) (C : Window) :=
  v.W ≤ C ∧ IsOpen v.I ∧ OrdConnected v.I ∧ 0 ∈ v.I ∧
  IsUniformization v.f half (onSphere v.W) ∧
  ContinuousOn v.f (half ∪ realPt '' v.I) ∧ MapsTo v.f (realPt '' v.I) (frontier (onSphere C))

def followsBanks (v : SlitView) (d : SlitFace) (U : Window) (a : Ray) :=
  v.valid d.C ∧ ∀ e, v.bank '' (e.ray ∩ v.I) = d.arm U a e

def atTip (v : SlitView) (C : Window) (a : Curve) :=
  v.valid C ∧ v.f (pt 0) = a.finish ∧
  ∀ x ∈ v.I, x ≠ 0 → ∃ t ∈ Ico (0 : ℝ) 1, v.bank x = a.part 1 t

def lifts (v : SlitView) (l : ℂ → ℂ) (D₀ : ℂ → ℝ) :=
  DifferentiableOn ℂ l H ∧ (∀ z ∈ H, Complex.exp (l z) = localCoord v.f z) ∧
    Lift H (localCoord v.f) D₀

/-- In particular both branches, including the one multiplying
the conical charge, are carried in a single connected chart. -/
def field {C : Window} (v : SlitView) (p : Seed) (φ : ℝ)
    (l : ℂ → ℂ) (D₀ : ℂ → ℝ) (h : Fld C) :=
  pullAdd hWin (localCoord v.f)
    (fun z => φ*p.σ - p.A*(l z).im - p.b*(l z).re - p.σ*D₀ z) h

def graphs (v : SlitView) (d : RootData) (a : Curve) (ν : Measure (Response × HField)) :=
  ∃ u : ℂ → ℝ, d.valid u ∧ d.graph u (d.version u) ∧ ν.map Prod.snd = gffLaw hWin u ∧
    ∀ᵐ x ∂ν, ∀ B : Cap, B.valid → B.flat ⊆ v.I →
      a.join ((d.edge (d.version u x.2) B).map v.f) ∈ x.1.initial

/-- A countable code generates the field germ at the cuts modulo
null events. In the absence of cuts the code carries no information. -/
def inherited {C : Window} (v : SlitView) (B : Window) (p : Seed) (φ l r : ℝ)
    (a : Curve) (M : Fld C) (J : Measure (Reply C)) :=
  let d : RootData := ⟨p.q,l,r,v.I⟩
  ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), v.lifts L α ∧
    d.valid (hvalue (v.field p φ L α M)) ∧
    ∃ Y : Reply C → ℕ → Bool,
      let m : MeasurableSpace (Reply C) := inferInstance
      let G := germ (.proper B 0) J (fun x => restrictField B x.2)
        (fun _ => ()) (fun _ => v.W)
      letI := m
      AEMeasurable Y J ∧ (∀ A, Known J (observed Y) A ↔ Known J G A) ∧
      Conditional J Y (fun x => (x.1,v.field p φ L α x.2)) (fun _ => v.graphs d a)

end SlitView

namespace Response

def reaches (r : Response) (S : PrefixStop) := ∃ i, r.pieces i ∈ S.live
def cut (r : Response) (S : PrefixStop) := S.cut (r.pieces (sInf {i | r.pieces i ∈ S.live}))

end Response

def atFreeTip (C : Window) (a : Curve) :=
  a.Nontrivial ∧ a.finish ∈ onSphere C ∧ a.times a.finish = {1} ∧
    ∃ t ∈ Ioo (0 : ℝ) 1, InjOn a.run (Icc t 1)

def freeTipKernel {C : Window} (p : Seed) (φ : ℝ) (a : Curve) (J : Measure (Reply C)) :=
  let B := win (points C \ a.finiteTrace)
  ∃ M : Fld C, GreenGiven J ⊥ Prod.snd (fun _ => M) (fun _ => points B) ∧
    HarmonicDist M (points B) ∧
    (∃ v : SlitView, v.atTip B a) ∧
    ∀ v : SlitView, v.atTip B a → v.inherited B p φ 0 0 a M J

def allFreeTips {C : Window} (p : Seed) (φ : ℝ) (J : Measure (Reply C)) :=
  ∀ S : PrefixStop, S.Valid →
    let Z := fun x : Reply C => x.1.cut S
    let Q := J.restrict {x | x.1.reaches S ∧ atFreeTip C (Z x)}
    Conditional Q Z id (freeTipKernel p φ)

end IGBlueprint
