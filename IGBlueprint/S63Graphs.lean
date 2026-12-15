import IGBlueprint.S62Corner
import IGBlueprint.S62Old
import IGBlueprint.S62Witness
import IGBlueprint.CoverKernels

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Identification of the projected *directed* banks, including
the correct continuation at each multiple occurrence. Their lift
is fixed from the opening. -/

def byReturns (K : ℝ) (w : Word) (u : ℂ) (s : Side) :=
  let θ := s.θ + π
  returnLaw K w u θ ∧
  ∀ᵐ g ∂w.field K,
    let a := outwardArrival K w u θ g
    let A := geometricBanks K w u g s
    a.regularHit ∧ a.jumpLaw ∧ a.pieces ∧ a.completed = A.map (coverOut u)

/-- 63.3. In the narrower variance interval the landing
integer can require several returns to the same point. -/
theorem n63_3 (K : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    liftedGeometry K .bare u ∧ ∀ s, byReturns K .bare u s ∧
    (6 ≤ K → ∀ᵐ g ∂Word.bare.field K,
      (outwardArrival K .bare u (s.θ+π) g).index = s.select 1 0) := by
  sorry

def noDirectCorner (θ : ℝ) (g : HField) :=
  let a := outwardArrival 5 .bare Complex.I θ g
  let X := (interiorTarget 5 .bare Complex.I g).map exchange
  a.jumpLaw ∧ a.x ∈ Ioo (-2) (-1) ∧ a.index = -1 ∧
    ∀ s, ¬ (a.singleArc s).trace ⊆ X.trace

/-- 63.4. Angle 2 is a strict letter in physical coordinates. -/
theorem n63_4 :
    0 < Word.bare.field 5 {g | noDirectCorner (π/2) g} ∧
    0 < Word.bare.field 5 {g | noDirectCorner 2 g} := by
  sorry

def rootReturns (K : ℝ) (s : Side) (u : ℂ) (h : HField) :=
  ∀ e : Side,
    let θ := e.θ + π
    let a := rootArrival K s u e h
    let b := rootNative K s u e h
    a.jumpLaw ∧ b.jumpLaw ∧ b.c = s.select (-lam K) (lam K-period (dual K)) + θ*chi (dual K) ∧
    a.c = b.c + period (dual K) ∧ a.index = b.index+1 ∧
    a.jumps = b.jumps ∧ b.pieces ∧ b.completed = rootPhysical K s u h e

def Fusion.inRoot (d : Fusion) :=
  let X := interiorTarget d.K d.w d.u d.g
  d.marked ∧ d.past.StrictPrefix X ∧
    X.after d.past = (rootBranch d.K d.side 0 (pt Complex.I) d.unsigned).map d.chart

def onFusion (K : ℝ) (w : Word) (u : ℂ) (R : Side → HField → Prop) :=
  let D := fun g => fusedAt K w g u
  Conditional (w.field K) (Fusion.code ∘ D) id (fun _ J =>
    ∃ s : Side, HasLawOn J (Fusion.unsigned ∘ D) (s.rootLaw K) ∧
      ∀ᵐ g ∂J, (D g).side = s ∧ (D g).inRoot ∧ R s (D g).unsigned)

/-- 63.7. The first representative in 62.3 and the native
one here differ by a period on every interval simultaneously. -/
theorem n63_7 (K : ℝ) (hK : narrow K) :
    (∀ s : Side, ∀ u ∈ H, ∀ᵐ h ∂s.rootLaw K, rootReturns K s u h) ∧
    (∀ s : Side, ∀ u ∈ H, ∀ e, byReturns K (s.rootWord K) u e) ∧
    (∀ w : Word, w.branching K → ∀ u ∈ H,
      onFusion K w u (fun s => rootReturns K s Complex.I)) ∧
    ∀ (k c : ℝ) (n m : ℤ), k = dual K →
      genuineJump k (c+m*period k) (n+m) = genuineJump k c n := by
  sorry

end IGBlueprint
