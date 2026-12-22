import IGBlueprint.S30MarkedData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Coordinates on all requests, to avoid a random ambient dimension.
A displacement is constant on each positive component and zero on
absent entries and the fixed component. Thus one copy of ℤ remains
per free component, irrespective of the number of requests on it. -/

abbrev Charges (m : ℕ) := Fin m → ℤ
abbrev Plates (m : ℕ) := Fin m → Set ℂ

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

def plateValues (U : Window) (E : Plates m) (a : Charges m) (g : ℂ → ℝ) :=
  smooth g ∧ HasCompactSupport g ∧ tsupport g ⊆ points U ∧
  ∀ i, ∃ V : Set ℂ, IsOpen V ∧ E i ⊆ V ∧ EqOn g (fun _ => (a i : ℝ)) V

def plateCost (U : Window) (E : Plates m) (a : Charges m) :=
  sInf {q | ∃ g, plateValues U E a g ∧ q = energy (points U) g}

def plateSeq (U : Window) (E : ℕ → Plates m) (a : Charges m) :=
  fun i => plateCost U (E i) a

def finiteCost (U : Window) (E : ℕ → Plates m) (a : Charges m) :=
  (∀ i, ∃ g, plateValues U (E i) a g) ∧ BddAbove (range (plateSeq U E a))

def limitingCost (U : Window) (E : ℕ → Plates m) (a : Charges m) :=
  sSup (range (plateSeq U E a))

def latticeLaw (p : ℝ) (B : Set (Charges m)) (Q : Charges m → ℝ)
    (k : Charges m) (ν : Measure (Charges m)) :=
  let prob := fun j => (ν {j}).toReal
  IsProbabilityMeasure ν ∧ (∀ a, 0 < ν {k+a} ↔ a ∈ B) ∧
  ∃ L : Fin m → ℝ, ∀ a ∈ B,
    Real.log (prob (k+a)/prob k) = (∑ i, L i*a i) - p^2*Q a/2

namespace SurveyRun

variable {d : Survey n} (r : SurveyRun d m Ω)

def anchor (x : Ω) (i : Fin m) := d.z (r.s x i).label

def pieces (x : Ω) : Plates m :=
  fun i => if r.active x i then (r.s x i).seen d.b.U d.z (r.γ x) else ∅

def stages (x : Ω) (j : ℕ) : Plates m := fun i =>
  let a := (r.s x i).label
  if (r.s x i).atCut = .full then
    (Ray.geometry d.b.U (d.z a) (r.γ x a) j).finiteTrace
  else r.pieces x i

def sameComponent (x : Ω) (i j : Fin m) :=
  r.active x i ∧ r.active x j ∧ r.anchor x i ∈
    connectedComponentIn (⋃ l, r.pieces x l) (r.anchor x j)

def free (x : Ω) : Set (Charges m) :=
  {a | (∀ i, ¬r.active x i → a i = 0) ∧
    (∀ i j, r.sameComponent x i j → a i = a j) ∧
    (d.b.U = ⊤ → ∀ i, r.active x i → (∀ j, j < i → ¬r.active x j) → a i = 0)}

def lattice (x : Ω) (E : ℕ → Plates m) :=
  {a ∈ r.free x | finiteCost d.b.U E a}

def relativeKnown (P : Measure Ω) :=
  Recovers P r.Z (fun x => fun i j =>
    if r.sameComponent x i j then some (r.J x i - r.J x j) else none)

def compactLaw (P : Measure Ω) (M : Ω → Fld d.b.U) :=
  let U := d.b.U
  let P₁ := P.restrict r.positive
  r.relativeKnown P ∧
  ∃ K, Given P₁ r.Z (fun x => (r.J x,M x)) K ∧
    ∀ᵐ x ∂P₁,
      let E := r.pieces x
      let ν := K (r.Z x)
      let Q := plateCost U E
      latticeLaw d.p.r (r.free x) Q (r.J x) (ν.map Prod.fst) ∧
      ∀ a ∈ r.free x,
        (∃ g, plateValues U E a g) ∧ (a ≠ 0 → 0 < Q a) ∧
        ∀ g, plateValues U E a g →
          Q a = plateQ U (⋃ i, E i) g ∧
          ∀ᵐ y ∂ν, y.1 = r.J x+a → y.2 = M x + d.p.r • plateU U (⋃ i, E i) g

def contained (P : Measure Ω) :=
  let P₁ := P.restrict r.positive
  ∃ K, Given P₁ r.Z r.J K ∧ ∀ᵐ x ∂P₁, ∀ a,
    0 < K (r.Z x) {r.J x + a} → a ∈ r.lattice x (r.stages x)

def terminalLaw (P : Measure Ω) :=
  let P₁ := P.restrict r.positive
  ∃ K, Given P₁ r.Z r.J K ∧ ∀ᵐ x ∂P₁,
    latticeLaw d.p.r (r.lattice x (r.stages x)) (limitingCost d.b.U (r.stages x))
      (r.J x) (K (r.Z x))

end SurveyRun

end IGBlueprint
