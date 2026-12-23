import IGBlueprint.Lib.N63_1FinDefs

/-!
# Node 63.1: the functions of a host which read only the two depths and the field

The band of the closing chord is a function of the parameter `K`, of the two depths `e` and of the field `g`. The functions below are those of
`N63_1FinDefs` for this data, and `*_eq` says that they are the functions of a host for its own data (`rfl`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The word with the two depths `e`. -/
def wd (K : ℝ) (e : Side → ℝ) : Word := ⟨[(e .left,crit K)],[(e .right,crit K)]⟩

/-- The switch on the side `s`. -/
def ft (e : Side → ℝ) (s : Side) : Sph := exchange (realPt (e s.opp))
def olS (e : Side → ℝ) (s : Side) : Curve := (alongRay s).through {ft e s}
def neS (e : Side → ℝ) (s : Side) : Curve := (alongRay s).after (olS e s)
def fr (e : Side → ℝ) (s : Side) : Set Sph := if ft e s = pole then ∅ else (neS e s).openTrace

/-- The field in which the arc of the side `s` is a flow line. -/
def nat (K : ℝ) (g : HField) (s : Side) : HField := shift (centeredOut (dual K) g) (s.θ*chi (dual K))
def pos (e : Side → ℝ) (s : Side) : ℝ := (value (ft e s)).re
def lau (K : ℝ) (e : Side → ℝ) (s : Side) : Word := (((wd K e).outerSteps K).moved (pos e s)).word (dual K) 0 s.θ

/-- The path of the arc before the translation. -/
def pre (K : ℝ) (e : Side → ℝ) (g : HField) (s : Side) : Curve :=
  jointGraph ((dual K, lau K e s), moveField hWin (pos e s) 0 (nat K g s))
def arc (K : ℝ) (e : Side → ℝ) (g : HField) (s : Side) : Curve :=
  if ft e s ≠ pole then (pre K e g s).map (translate (pos e s)) else Curve.const pole

/-- The boundary path of the side `s`: the old shore, then the arc. -/
def outer (K : ℝ) (e : Side → ℝ) (g : HField) (s : Side) : Curve := (olS e s).join (arc K e g s)

/-- The closing chord. -/
def chd (K : ℝ) (e : Side → ℝ) (g : HField) : Curve := jointGraph ((K, wd K e), g)

section Eq
variable (d : Host) (s : Side)

theorem word_eq : word d = wd d.K (depth d) := rfl
theorem foot_eq : foot d s = ft (depth d) s := rfl
theorem oldSide_eq : oldSide d s = olS (depth d) s := rfl
theorem fresh_eq : fresh d s = fr (depth d) s := rfl
theorem native_eq : inNativeD d s = nat d.K (field d) s := rfl
theorem x_eq : x d s = pos (depth d) s := rfl
theorem launch_eq : launch d s = lau d.K (depth d) s := rfl
theorem finalArc_eq : finalArc d s = arc d.K (depth d) (field d) s := if_congr Iff.rfl rfl rfl
theorem closing_eq : closing d = chd d.K (depth d) (field d) := rfl

end Eq

/-- The depths of a common disk. -/
structure Dep (e : Side → ℝ) : Prop where
  left : e .left ≤ 0
  right : 0 ≤ e .right
  lt : e .left < e .right

/-- The visits of the arc of the side `s` to the shores of the side `s'`, in order. -/
def Rec (e : Side → ℝ) (A : Curve) (s' : Side) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, A.run t = realPt x → realPt x ∈ fr e s' →
    ∀ p ∈ Ico (0 : ℝ) t, ∀ y : ℝ, A.run p = realPt y → realPt y ∈ fr e s' → s'.sign * y < s'.sign * x

/-- **The two arcs of the closing chord**, for one field. -/
structure Arcs (K : ℝ) (e : Side → ℝ) (g : HField) : Prop where
  band : frontierOrder (outer K e g .left) (outer K e g .right) ((chd K e g).map exchange)
  start : ∀ s, (arc K e g s).start = ft e s
  finish : ∀ s, (arc K e g s).finish = pole
  non : ∀ s, ft e s ≠ pole → (arc K e g s).Nontrivial
  simple : ∀ s, ft e s ≠ pole → (arc K e g s).Simple
  sub : ∀ s, ft e s ≠ pole → (arc K e g s).trace ⊆ closure half
  miss : ∀ s, ft e s ≠ pole → ∀ s', ft e s' ∉ (arc K e g s).openTrace
  order : ∀ s, ft e s ≠ pole → ∀ s', Rec e (arc K e g s) s'
  read : ∀ s s', boundaryValue (nat K g s) (realPt ⁻¹' fr e s') (nativeHeight (dual K) (s.θ+π) s')

/-- **The two arcs of the closing chord**, for one pair of depths. -/
def ArcStep : Prop := ∀ K e, narrow K → Dep e → ∀ᵐ g ∂(wd K e).field K, Arcs K e g

end IGBlueprint.Lib.N63_1Fin
