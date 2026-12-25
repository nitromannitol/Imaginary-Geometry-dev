import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S19Data
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S24WindowData

/-! Copies from `IGBlueprint/Targets.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

namespace Word

def balance (w : Word) (K : ℝ) := K-6-w.total .left-w.total .right

def positiveTarget (w : Word) (K e : ℝ) : Word :=
  let change := fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2)
  let tail := (w.right.filter (fun x => e < x.1)).reverse.map change
  ⟨w.left.map change ++ [(-e,w.balance K)] ++ tail,
    (w.right.filter (fun x => x.1 < e)).map change⟩

def retarget (w : Word) (K e : ℝ) :=
  if 0 < e then w.positiveTarget K e else (w.swap.positiveTarget K (-e)).swap

def branching (w : Word) (K : ℝ) :=
  w.legal ∧ ∀ e r, 0 ≤ r → w.cum e r < K-4

/-- In the disk, w₀=2 arg u and the closing is at angle 2π.
Zero-weight adjacent labels record both geometric extremes. -/
def circular (w : Word) (K : ℝ) (u : ℂ) : CircleWord :=
  let loc := fun x : ℝ => 2*(u-x).arg
  let l := ((0,0) :: w.left).reverse.map fun p => (loc p.1+fullTurn,p.2,(0 : ℤ))
  let r := ((0,0) :: w.right).map fun p => (loc p.1,p.2,(0 : ℤ))
  ⟨loc 0,r ++ [(fullTurn,w.balance K,0)] ++ l⟩

def diskConstant (w : Word) (K : ℝ) (u : ℂ) :=
  let a := w.circular K u
  w.mean K u - chi K*(π/2) - a.harmonic K 0 0

end Word

def targetMap (e : ℝ) (x : Sph) :=
  x.elim (realPt e) (fun z => if z = -e then pole else pt (e*z/(e+z)))

def targetArgument (e : ℝ) (v : ℂ) := -2*((v+e).arg - if e < 0 then π else 0)

def targetField (K e : ℝ) (h : HField) :=
  coordField hWin (localCoord (targetMap e)) (targetArgument e) (chi K) h

def diskToHalf (u : ℂ) (x : Sph) :=
  x.elim (pt (star u)) (fun z => if z = 1 then pole else pt ((u-z*star u)/(1-z)))

def diskTargetField (K : ℝ) (u : ℂ) (h : HField) :=
  coordField dWin (localCoord (diskToHalf u)) (fun z => π/2 - 2*(1-z).arg) (chi K) h

/-- One jointly measurable choice of the field graph, for words that vary with the sample. -/
def jointGraph : (ℝ × Word) × HField → Curve :=
  Classical.epsilon fun G : (ℝ × Word) × HField → Curve =>
    Measurable G ∧ ∀ k w, 0 < k → w.ordered → FieldGraph k w (fun H => G ((k,w),H))

def DiskVersion (q b C : ℝ) (a : CircleWord) (F : DiskField → Radial) :=
  Measurable F ∧ ∀ᵐ x ∂diskK q b C a, F x.2 = x.1

def diskVersion (q b C : ℝ) (a : CircleWord) := Classical.epsilon (DiskVersion q b C a)

def jointDisk (K b : ℝ) : (ℝ × CircleWord) × DiskField → Radial :=
  Classical.epsilon fun G : (ℝ × CircleWord) × DiskField → Radial =>
    Measurable G ∧ ∀ (C : ℝ) (a : CircleWord), a.legal →
      DiskVersion K b C a (fun h => G ((C,a),h))

def radialTarget (K : ℝ) (w : Word) (u : ℂ) (h : HField) :=
  jointDisk K 0 ((w.diskConstant K u,w.circular K u),diskTargetField K u h)

def boundaryTarget (K : ℝ) (w : Word) (e : ℝ) (h : HField) :=
  (graphPath K (w.retarget K e) (targetField K e h)).map (targetMap e)

def interiorTarget (K : ℝ) (w : Word) (u : ℂ) (h : HField) :=
  (radialTarget K w u h).path.map (diskToHalf u)

def interiorGraph (K : ℝ) (w : Word) (u : ℂ) :=
  let a := w.circular K u
  let C := w.diskConstant K u
  a.legal ∧ a.total = K-6 ∧ a.strength K = 0 ∧
  DiskVersion K 0 C a (diskVersion K 0 C a) ∧
  HasLawOn (w.field K) (fun h => (radialTarget K w u h,diskTargetField K u h)) (diskK K 0 C a) ∧
  ∀ᵐ h ∂w.field K, let r := radialTarget K w u h
    r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)

end IGBlueprint

end

end
