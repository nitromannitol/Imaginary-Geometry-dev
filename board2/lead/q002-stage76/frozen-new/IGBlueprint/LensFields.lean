import IGBlueprint.Lenses

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A turn of the common field changes both selected lifts together.
Use the geometry of the first ray, grounded at capacity zero, for
conditioning. The absolute field must be changed by the same index. -/

def Ray.groundIndex (a : Ray) := -(Ray.atClock ⊤ a 0).index 0
def Ray.ground (a : Ray) := a.addIndex a.groundIndex
def Ray.companion (a b : Ray) := b.addIndex a.groundIndex
def Ray.groundField (a : Ray) (p : Seed) (h : PlaneField) := shift h (a.groundIndex*p.r)

def planeList : ℕ → ℂ := Classical.epsilon DenseRange

namespace Lens

def scaled (l : Lens) :=
  let j := sInf {i | planeList i ∈ l.physical}
  ∃ z ∈ H, ‖z‖ = 1 ∧ l.project z = planeList j

def agrees (l : Lens) (a : Passage) (e : Side) :=
  ∀ s ∈ a.I, ∀ t ∈ a.I, s < t → ∀ x ∈ e.ray, ∀ y ∈ e.ray,
    l.liftMap x = a.pos s → l.liftMap y = a.pos t →
      a.arg s t = l.turn x y + e.select π 0

def calibrated (l : Lens) (a c : Passage) := l.agrees a .right ∧ l.agrees c .left

def upright (l : Lens) (b : Passage) (q : Curve) :=
  let r := boundaryPassage 0 0 (l.traversal q)
  ∀ u ∈ r.I, ∀ v ∈ r.I, u < v →
    ∀ s ∈ b.I, ∀ t ∈ b.I, s < t →
      b.pos s = l.liftMap (r.pos u) → b.pos t = l.liftMap (r.pos v) →
        b.arg s t = r.arg u v + l.turn (r.pos u) (r.pos v)

def argument (l : Lens) (z : ℂ) := limUnder (𝓝[≠] z) (l.turn z)

/-- Pull back the regular field and restore both singular terms.
The derivative of exp contributes the additional -σ Im F. -/
def field {U : Window} (l : Lens) (p : Seed) (θ : ℝ) (h : Fld U) :=
  pullAdd hWin l.project (fun z => θ*p.σ - (p.A+p.σ)*(l.liftMap z).im -
      p.b*(l.liftMap z).re - p.σ*l.argument z) h

def based (l : Lens) (p : Seed) (θ : ℝ) (a : Ray) :=
  let s := sheets p θ a
  l.incident (s 0) (s 1) ∧ l.calibrated (s 0) (s 1)

def transit (l : Lens) (p : Seed) (θ : ℝ) (b : Ray) :=
  l.traversal (sheets p θ b 0).packedLine

end Lens

def AcrossLenses {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω)
    (select : Lens → Prop) (obs : Lens → Ω → Y) :=
  ∀ (n : ℕ) (l : Fin n → Lens), (∀ i, select (l i)) →
    Function.Injective (Lens.dom ∘ l) → iIndepFun (fun i => obs (l i)) P

def coneHeights (p : Seed) (d : ℝ) : Steps :=
  ⟨fun r => if r < 0 then lam p.q-p.r+d else -lam p.q+d, {0}⟩

def coneWord (p : Seed) (d : ℝ) :=
  Word.adjacent ((p.r-d)/lam p.q-2) (d/lam p.q-2)

def LensFields (p : Seed) (θ φ : ℝ) (a : Ray) (J : Measure PlaneField) :=
  let B := fun l : Lens => l.based p θ a
  let d := (φ-θ)*p.σ
  (∀ l, B l → HasLawOn J (l.field p φ) (coneHeights p d).law) ∧
    AcrossLenses J B (fun l => l.field p φ)

def LensGraphs (p : Seed) (θ φ : ℝ) (a : Ray) (J : Measure (Ray × PlaneField)) :=
  let B := fun l : Lens => l.based p θ a ∧ l.scaled
  let d := (φ-θ)*p.σ
  let w := coneWord p d
  let obs := fun (l : Lens) (x : Ray × PlaneField) => (l.transit p φ x.1,l.field p φ x.2)
  (∀ l, B l → HasLawOn J (obs l) (paired p.q w)) ∧
  (∀ᵐ x ∂J, ∀ l, B l → (obs l x).1 = graphPath p.q w (obs l x).2) ∧
  AcrossLenses J B obs

end IGBlueprint
