import IGBlueprint.S64Turn

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A comparison with one boundary target. In the common disk
frame the chord goes FROM the image of 0 TO the image of e.
Before applying the component map, the two walks are recorded
from 0 to infinity in the retargeted outward half-plane. -/

structure TargetFrame where
  K : ℝ
  w : Word
  e : Sph
  g : HField

namespace TargetFrame

def p (d : TargetFrame) := (value d.e).re
def v (d : TargetFrame) := if d.e = pole then d.w else d.w.retarget d.K d.p
def h (d : TargetFrame) := if d.e = pole then d.g else targetField d.K d.p d.g
def f (d : TargetFrame) := if d.e = pole then id else targetMap d.p
def X (d : TargetFrame) := targetBranch d.K d.w d.e d.g

def walks (d : TargetFrame) : BankPair :=
  let k := dual d.K
  fun s => (Outward.result k (d.v.outerSteps d.K) [foreverTurn s.θ s]
    (centeredOut k d.h)).state.past

def ambient (d : TargetFrame) := d.walks.projected (d.f ∘ exchange)
def Z (d : TargetFrame) := d.walks.projected (roundOut Complex.I)
def Y (d : TargetFrame) := (graphPath d.K d.v d.h).map (roundIn Complex.I)
def toParent (d : TargetFrame) := d.f ∘ diskToHalf Complex.I

def surrounds (d : TargetFrame) (C : Chamber) (u : ℂ) :=
  C ∈ d.Z.disks ∧ pt u ∈ d.toParent '' C.U

def toCell (d : TargetFrame) (D₀ : RoundCell) := d.toParent ∘ D₀.f ∘ exchange
def entered (d : TargetFrame) (C : Chamber) := d.X.through {d.toParent C.enter}
def relative (d : TargetFrame) (D₀ : RoundCell) (u : ℂ) :=
  value (InverseOn (d.toCell D₀) half (pt u))

def data (d : TargetFrame) (C : Chamber) (D₀ : RoundCell) :=
  D₀.valid d.K d.v Complex.I d.Z C

def gapField (d : TargetFrame) (D₀ : RoundCell) := D₀.field d.K Complex.I d.h

def reduces (d : TargetFrame) (u : ℂ) (C : Chamber) (D₀ : RoundCell) :=
  let A := d.entered C
  let F := d.toCell D₀
  let q := d.relative D₀ u
  let b := D₀.b.innerWord d.K
  let h := d.gapField D₀
  let D := fusedAt d.K d.w d.g u
  let E := fusedAt d.K b h q
  d.data C D₀ ∧ b.filling d.K ∧
  (d.w.returnRange d.K → criticalDisk d.K D₀) ∧
  D₀.drawn d.K Complex.I C d.Y d.h ∧ q ∈ H ∧
  StripChart F (d.toParent '' C.U) A.finish (d.toParent C.leave) ∧
  A.StrictPrefix D.past ∧ D.past = A.join (E.past.map F) ∧
  D.cell = F '' E.cell ∧ D.side = E.side ∧
  interiorTarget d.K d.w u d.g = A.join ((interiorTarget d.K b q h).map F)

def reduction (d : TargetFrame) (u : ℂ) :=
  d.Z.bandLaw d.K d.Y ∧ d.Y.map d.toParent = d.X ∧
  pt u ∉ d.X.trace ∪ d.ambient.rim ∧
  ∀ C, d.surrounds C u → ∃ D₀, d.reduces u C D₀

end TargetFrame

/-- 64.2. Even when a target is selected from the list after
sampling, the intrinsic graph uses the actual restricted field. -/
theorem n64_2 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    (∀ e ∈ frontier half \ {pt 0}, ∀ᵐ g ∂w.field K,
      (TargetFrame.mk K w e g).reduction u) ∧
    ∀ E : BoundaryList, E.original → ∀ᵐ g ∂w.field K,
      ∃ i, let d := TargetFrame.mk K w (E i) g
           (fusedAt K w g u).witness (E i) ∧ d.reduction u ∧
           ∃ C, d.surrounds C u := by
  sorry

end IGBlueprint
