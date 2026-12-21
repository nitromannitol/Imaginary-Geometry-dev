import IGBlueprint.S64Records

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Inclusion of the intrinsic cover takes the chosen root access
to the terminal visit. Only the parameter on its boundary is
normalized by reflection. Keep all subsequent points in the
unreflected cover of the ambient domain. -/

def lapArc (a b : ℝ) := Curve.ofFun fun t => lapAt (a+(b-a)*t)

def BankPair.bounds (Z : BankPair) (X : Curve) :=
  (∀ s, (Z s).Simple ∧ (Z s).start = X.finish ∧ (Z s).finish = X.start) ∧
  Z.rim ⊆ X.trace ∧ Z.closed = coverFill X.trace ∧
  frontier Z.closed = Z.rim ∧ IsConnected Z.closedᶜ ∧
  (∀ x ∈ Z.rim, ∃ A : Curve, A.start = x ∧ A.finish = north (-1) ∧
    Disjoint A.openTrace Z.closed) ∧
  (∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts,
    (Z .left).precedes x y ↔ (Z .right).precedes x y) ∧
  (∀ c : Curve, c.Simple → ¬c.trace ⊆ Z.contacts) ∧
  (∀ s, ∀ z ∈ (Z s).trace \ Z.contacts, ∃! C ∈ Z.disks, z ∈ (Z.across C s).openTrace) ∧
  ∀ C ∈ Z.disks, ∀ B ∈ Z.disks, C ≠ B → Disjoint C.U B.U

namespace Fusion

def embeds (d : Fusion) (F : SphereMap) :=
  F (pt 0) = pt 0 ∧ F pole = d.rPlus ∧
  F (d.side.toRight (lapAt (-1))) = d.rMinus ∧
  ContinuousOn F (closure half) ∧ InjOn F (closure half) ∧
  MapsTo F half half ∧ F '' (frontier half \ {pt 0}) = d.Γ ∧
  DifferentiableOn ℂ (localCoord F) H ∧
  EqOn (coverIn d.u ∘ F) (d.chart ∘ coverOut Complex.I) (closure half)

def inclusion (d : Fusion) := Classical.epsilon d.embeds
def up (d : Fusion) := d.inclusion ∘ d.side.toRight

def lap (d : Fusion) := (lapArc 0 (-1)).map d.up
def T (d : Fusion) := (d.oldBanks d.side).after d.lap
def Z (d : Fusion) := d.oldBanks d.side.opp
def q (d : Fusion) := d.up d.foot

def back (d : Fusion) := (lapArc (lapOf d.foot) 0).map d.up
def ahead (d : Fusion) := (lapArc (lapOf d.foot) (-1)).map d.up
def newPart (d : Fusion) (e : Side) :=
  ((d.rootedArm e).part 0 (d.beforeFoot e)).map d.up

def retained (d : Fusion) := d.ahead.join d.T

def joined (d : Fusion) : BankPair :=
  fun s => let e := d.side.orient s
           (d.newPart e).join (e.select d.Z d.retained)

def changed (d : Fusion) : BankPair :=
  fun s => let e := d.side.orient s
           if e = .left then d.newPart e else (d.newPart e).join d.back

def X (d : Fusion) := fullLift d.K d.w d.u d.g
def Y (d : Fusion) := fullLift d.K (d.side.rootWord d.K) Complex.I (rootSigned d.K 0 d.unsigned)

def oldWords (d : Fusion) :=
  ∀ s t, t ∈ Ioo (0 : ℝ) 1 →
    let a := (d.oldBanks s).part t 1
    ∃ c ∈ radialComparisons d.K d.w d.u, d.before c ∧
      (a.map (coverIn d.u)).suffixOf (c.originalArm d.K d.w d.g s)

def glue (d : Fusion) :=
  d.footRecord ∧ d.embeds d.inclusion ∧
    d.oldLap d.side d.lap d.T ∧ d.oldWords ∧
    d.lap = d.back.rev.join d.ahead ∧
    d.X.liftsFrom d.u d.r.path ∧ d.X = d.old.join (d.Y.map d.inclusion) ∧
    d.joined.bounds d.X ∧ d.joined.closed ⊆ closure half ∧
    d.changed.closed ∩ d.oldBanks.closed = d.back.trace ∧
    d.joined.closed = d.changed.closed ∪ d.oldBanks.closed ∧
    d.inclusion '' d.intrinsic.closed ⊆ d.changed.closed

end Fusion

/-- 64.5. The contact has the native zero of 64.4. The
incident path then uses the forward perimeter, including the
complete old word following its earlier birth access. -/
theorem n64_5 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).glue := by
  sorry

end IGBlueprint
