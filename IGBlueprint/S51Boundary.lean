import IGBlueprint.S49Fill
import IGBlueprint.HighSlit

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
abbrev BoundaryList := ℕ → Sph
abbrev BoundaryTree := ℕ → Curve

def BoundaryList.good (e : BoundaryList) :=
  range e ⊆ frontier half ∧ pole ∈ range e ∧ frontier half ⊆ closure (range e)

def boundaryTree (K : ℝ) (w : Word) (e : BoundaryList) (g : HField) : BoundaryTree :=
  fun i => targetBranch K w (e i) g

namespace BoundaryTree

def skeleton (T : BoundaryTree) := closure (frontier half ∪ ⋃ i, (T i).trace)
def face (T : BoundaryTree) (z : ℂ) := connectedComponentIn T.skeletonᶜ (pt z) ∩ half

def decodes (T : BoundaryTree) (d : Fusion) :=
  d.marked ∧ d.cell = T.face d.u ∧ d.past.trace ⊆ T.skeleton ∧
    ∀ A, Curve.StrictPrefix A d.past → ∃ i, A.Prefix (T i)

/-- The chosen list names the disks with repetitions. Distinct
components are tested in every finite subfamily. The index of
the real constant, including the side at six, is fixed given T. -/
def product (T : BoundaryTree) (K : ℝ) (w : Word) (z : SeedList) (J : Measure HField) :=
  let d := fun g i => fusedAt K w g (z i)
  let X := fun i g => (d g i).unsigned
  ∃ s : ℕ → Side,
    (∀ᵐ g ∂J, ∀ i, T.decodes (d g i) ∧ (d g i).side = s i) ∧
    (∀ i, HasLawOn J (X i) ((s i).rootLaw K)) ∧
    (∀ (n : ℕ) (l : Fin n → ℕ), Function.Injective (fun i => T.face (z (l i))) →
      iIndepFun (X ∘ l) J)

end BoundaryTree

def boundaryDisks (K : ℝ) (w : Word) (e : BoundaryList) :=
  let B := boundaryTree K w e
  let P := w.field K
  (∀ᵐ g ∂P, volume (H ∩ pt ⁻¹' (B g).skeleton) = 0) ∧
  (∀ q ∈ H, let d := fun g => fusedAt K w g q
            Recovers P B (fun g => (d g).code) ∧
            (∀ᵐ g ∂P, (B g).decodes (d g)) ∧
            ∀ v ∈ H, ∀ᵐ g ∂P,
              let c := fusedAt K w g v
              v ∈ pt ⁻¹' (d g).cell → (d g).sameAccess c ∧ (d g).block = c.block) ∧
  (∀ z, inHalf z →
    Conditional P B id (fun T => T.product K w z) ∧
    Recovers P (fun g => (B g,fun i => (fusedAt K w g (z i)).block)) id) ∧
  ∀ e' : BoundaryList, e'.good →
    ∀ᵐ g ∂P, (B g).skeleton = (boundaryTree K w e' g).skeleton

/-- 51.1. Everything except the test of area is invariant
under changing the Jordan chart. The null assertion is open area. -/
theorem n51_1 (K : ℝ) (w : Word) (e : BoundaryList)
    (hK : narrow K) (hw : w.branching K) (he : e.good) :
    boundaryDisks K w e ∧
    ∀ U a b f, StripChart f U a b →
      ∀ᵐ g ∂w.field K,
        volume (pt ⁻¹' (U ∩ f '' (boundaryTree K w e g).skeleton)) = 0 := by
  sorry

end IGBlueprint
