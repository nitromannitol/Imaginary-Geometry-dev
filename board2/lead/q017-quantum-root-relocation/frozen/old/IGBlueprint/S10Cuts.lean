import IGBlueprint.S10Test

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Bad events live first on steps, then at both incident vertices.
All the lattice rules are total, also on the exceptional masks with no
finite highest reachable site. -/

abbrev BadMask := Site → Bool

namespace BadMask

def shift (b : BadMask) (j : ℤ) : BadMask := fun z => b (z.1+j,z.2)
def reflect (b : BadMask) : BadMask := fun z => b (-z.1,z.2)
def limitTo (b : BadMask) (j : ℤ) (m : ℕ) : BadMask :=
  fun z => if |z.1-j| ≤ (m : ℤ) ∧ z.2 ≤ m then b z else false

def move (b : BadMask) (x y : Site) :=
  (b x = true ∧ y = (x.1,x.2+1)) ∨ (x.2 = y.2+1 ∧ |x.1-y.1| ≤ 1)

def reachable (b : BadMask) (y : Site) :=
  ∃ i, Relation.ReflTransGen b.move (i,0) y

def cut (b : BadMask) (j : ℤ) := sSup {i : ℕ | b.reachable (j,i)}

def safe (b : BadMask) :=
  ∀ j, b (j,b.cut j) = false ∧
    b.cut (j+1) ≤ b.cut j + 1 ∧ b.cut j ≤ b.cut (j+1) + 1

def reliable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : Ω → BadMask) (C c : ℝ) :=
  AEMeasurable B P ∧ (∀ᵐ x ∂P, (B x).safe) ∧ ∀ (j : ℤ) (r : ℕ),
    P.real {x | r ≤ (B x).cut j} ≤ C * Real.exp (-c*r) ∧
    P.real {x | ((B x).limitTo j r).cut j ≠ (B x).cut j} ≤ C * Real.exp (-c*r)

end BadMask

namespace BandTests

def visibleMask (T : BandTests) (e : End) (L D : ℝ) (v : ℤ → Visible) : BadMask :=
  fun z => decide (∃ j ∈ ({z.1-1,z.1} : Set ℤ),
    (v j).localView (e.sign * (D+z.2*L)) T.view ∉ T.accept)

def mask (T : BandTests) (p : Profile) (k : ℝ) (e : End) (L D : ℝ) (full : Bool)
    (X : Chain) : BadMask :=
  fun z => T.visibleMask e L D (X.visible p k) z ||
    (full && decide (∃ j ∈ ({z.1-1,z.1} : Set ℤ), missing p k e L D (j,z.2) X))

def reverse (v : ℤ → Visible) : ℤ → Visible := fun i => (v (-i-1)).swap

end BandTests

/-- 10.10. Both incident steps are used. Reflection acts at vertices,
so it swaps the two middles of a step and sends step j to step -j-1. -/
theorem n10_10 (T : BandTests) (p : Profile) (k : ℝ) (e : End) (L q : ℝ)
    (hs : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) (ht : T.works p k e L q)
    (hL : 0 < L) (hq : 0 < q) (hsmall : 2 * Real.sqrt q < 1/16) :
    Measurable BadMask.cut ∧
    (∀ (b : BadMask) i j, (b.shift i).cut j = b.cut (j+i) ∧ b.reflect.cut j = b.cut (-j)) ∧
    (∀ D v, T.visibleMask e L D (BandTests.reverse v) = (T.visibleMask e L D v).reflect) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ D : ℝ in atTop, ∀ P, StripChain p k P →
      ∀ full, BadMask.reliable P (T.mask p k e L D full) C c) ∧
    ∀ P, StripChain p k P → ∀ J : Finset ℤ,
      Tendsto (fun D => P.real {X | ∃ j ∈ J,
        (T.mask p k e L D true X).cut j ≠ (T.mask p k e L D false X).cut j}) atTop (𝓝 0) := by
  sorry

end IGBlueprint
