import IGBlueprint.Arrivals

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Two boundary graph experiments. The secant normalization is
principal from the real opening. Fix the data after conditioning
on the gates. Reflection is encoded by the order of the starts. -/

def boundaryPassage (k θ : ℝ) (c : Curve) : Passage :=
  let v := value ∘ c.run
  ⟨Ioo 0 1,v,Classical.epsilon fun a =>
    liftedSecants (Ico 0 1) v a ∧ ∀ t ∈ Ioo (0 : ℝ) 1, a 0 t = (v t-v 0).arg,
    -θ*chi k⟩

structure GatePair where
  steps : Steps
  x : ℝ
  y : ℝ
  α : ℝ
  β : ℝ

namespace GatePair

def height (g : GatePair) (k : ℝ) := (g.α-g.β)*chi k
def first (g : GatePair) (k : ℝ) (h : HField) :=
  boundaryPassage k g.α (g.steps.line k g.x g.α h)
def second (g : GatePair) (k : ℝ) (h : HField) :=
  boundaryPassage k g.β (g.steps.line k g.y g.β h)

def freeAt (g : GatePair) (k x θ : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Ioo (-r) r, u ≠ 0 →
    g.steps.value (x+u) = (if u < 0 then -lam k else lam k) - θ*chi k

def valid (g : GatePair) (k : ℝ) :=
  g.steps.valid ∧ g.x ≠ g.y ∧ g.freeAt k g.x g.α ∧ g.freeAt k g.y g.β

def ordered (g : GatePair) (k : ℝ) (e : Side) :=
  g.valid k ∧ 0 < e.sign*(g.y-g.x) ∧ 0 < e.sign*g.height k

end GatePair

namespace Passage

def gateArc (a : Passage) (s : ℝ) :=
  0 < s ∧ s < 1 ∧ InjOn a.pos (Icc 0 s) ∧ MapsTo a.pos (Ioc 0 s) H

def returning (a : Passage) (t : ℝ) (K : Set ℂ) :=
  a.pos t ∈ K ∧ ∀ᶠ u in 𝓝[<] t, a.pos u ∉ K

def gateContacts (a b : Passage) :=
  {p : ℝ × ℝ | a.gateArc p.1 ∧ b.gateArc p.2 ∧ a.pos p.1 = b.pos p.2}

def gateOrder (a b : Passage) (k : ℝ) (e : Side) (d : ℝ) (K : ℕ → Set ℂ) :=
  ∀ p ∈ a.gateContacts b,
    a.onSide b p.1 p.2 e ∧ a.signed b k p.1 p.2 e d ∧ a.noCommonNear b p.1 p.2 ∧
    (∀ q ∈ a.gateContacts b, p.1 ≤ q.1 ↔ p.2 ≤ q.2) ∧
    ∀ i, ¬ a.returning p.1 (K i) ∧ ¬ b.returning p.2 (K i)

end Passage

end IGBlueprint
