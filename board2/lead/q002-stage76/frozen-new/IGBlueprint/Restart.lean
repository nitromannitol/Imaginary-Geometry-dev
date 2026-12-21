import IGBlueprint.Windows
import IGBlueprint.Pockets
import IGBlueprint.S02Path

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Active half-plane data after a chordal cut. All charts at slit contacts
are resolved using the inverse map and its continuous extension. -/

namespace Stage

def future (a : Stage) (t : ℝ≥0) := a.path.after (a.segment t)

def unzip (a : Stage) (t : ℝ≥0) : ℂ → ℂ :=
  QuantumZipper.fwdMapInv a.toDrive.realDriver t

def zipChart (a : Stage) (t : ℝ≥0) : SphereMap :=
  Classical.epsilon fun f => ContinuousOn f (closure half) ∧
    ∀ z ∈ H, f (pt z) = pt (a.unzip t z)

def liftedFuture (a : Stage) (t : ℝ≥0) : Curve :=
  Classical.epsilon fun c => c.start = pt 0 ∧ c.trace ⊆ closure half ∧
    c.map (a.zipChart t) = a.future t

def reword (a : Stage) (w : Word) (t : ℝ≥0) : Word :=
  ⟨List.ofFn fun i => (a.toDrive.left w i t - a.W t, w.ρL i),
   List.ofFn fun i => (a.toDrive.right w i t - a.W t, w.ρR i)⟩

def active (a : Stage) (q : ℝ) (h : HField) (t : ℝ≥0) : HField :=
  pullAdd hWin (a.unzip t)
    (fun z => chi q * (QuantumZipper.logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im) h

def landingEnd (a : Stage) (w : Word) (s : Side) (v : ℝ) (t : ℝ≥0) : Prop :=
  (t : ℝ≥0∞) < a.life ∧ NewRecord a s t ∧ (a.η t).re ∉ w.marks ∧
  w.cum s |(a.η t).re| = v ∧
    ∃ u, u < t ∧ ∀ r ∈ Ioo u t, (a.η r).im ≠ 0

end Stage

def unobstructed (N : Nest) (w : Word) : Prop :=
  ∀ s, ∀ x ∈ w.sites s, x ∈ N.outer.flat → x = 0

def localTest (N : Nest) (k : ℝ) (G : Fld N.middle.inside → Curve)
    (a : Stage) (h : HField) (t : ℝ≥0) : Prop :=
  G (restrictField N.middle.inside (a.active k h t)) =
    (a.liftedFuture t).through N.inner.edge.trace

def atOpening (N : Nest) (k : ℝ) (w : Word) (G : Fld N.middle.inside → Curve) : Prop :=
  Measurable G ∧ ∀ᵐ p ∂paired k w,
    G (restrictField N.middle.inside p.2) = p.1.through N.inner.edge.trace

def InteriorRecordGraph (N : Nest) (k : ℝ) : Prop :=
  ∃ G, atOpening N k .bare G ∧
  ∀ (w : Word) (S : PrefixStop), w.ready → S.Valid →
    ∀ᵐ p ∂coupled k w, p.1.path ∈ S.hits → ∀ t : ℝ≥0,
      (t : ℝ≥0∞) < p.1.life → p.1.segment t = S.cut p.1.path → p.1.η t ∈ H →
      unobstructed N (p.1.reword w t) → localTest N k G p.1 p.2 t

def BoundaryRecordGraph (N : Nest) (k v : ℝ) (s : Side) : Prop :=
  ∃ G, atOpening N k (.one s 0 v) G ∧
  ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, ∀ t : ℝ≥0,
    p.1.landingEnd w s v t → unobstructed N (p.1.reword w t) →
      (p.1.reword w t).cum s 0 = v ∧ (p.1.reword w t).cum s.opp 0 = 0 ∧
      localTest N k G p.1 p.2 t

/-- A common chart *at the receiving bank*. The opening of the original
chord is elsewhere. The genuine interval has no changes in its interior. -/
structure BankView where
  w : Word
  f : SphereMap
  a : ℂ → ℝ

namespace BankView

def good (A : BankView) (C : Cap) (v : ℝ) (s : Side) : Prop :=
  let U := onSphere C.inside
  A.w.ready ∧ ContinuousOn A.f (closure U) ∧ InjOn A.f (closure U) ∧
  MapsTo A.f U half ∧ pole ∉ A.f '' closure U ∧
  DifferentiableOn ℂ (localCoord A.f) (points C.inside) ∧
  Lift (points C.inside) (localCoord A.f) A.a ∧
  StrictMonoOn (fun x => (value (A.f (realPt x))).re) C.flat ∧
  ∀ x ∈ Ioo C.l C.r, ∃ y ∈ s.ray, A.f (realPt x) = realPt y ∧
    y ∉ A.w.marks ∧ A.w.cum s |y| = v

def neighborhood (A : BankView) (C : Cap) := A.f '' closure (onSphere C.inside)

def read (A : BankView) (C : Cap) (k : ℝ) (h : HField) :=
  coordField C.inside (localCoord A.f) A.a (chi k) h

def piece (A : BankView) (C : Cap) (c : Curve) (u t : ℝ) :=
  (c.part u t).map (InverseOn A.f (closure (onSphere C.inside)))

def clear (A : BankView) (C : Cap) (c : Curve) (u t x : ℝ) : Prop :=
  0 ≤ u ∧ u < t ∧ t < 1 ∧ c.run t = A.f (realPt x) ∧
  c.run '' Icc u t ⊆ A.neighborhood C ∧
  A.f (realPt x) ∉ c.run '' Icc 0 u ∧ (c.part u t).Simple

def agreesPast (C : Cap) (A B : BankView) (c d : Curve) : Prop :=
  ∀ x ∈ Ioo C.l C.r, ∀ u t r s : ℝ,
    A.clear C c u t x → B.clear C d r s x → A.piece C c u t = B.piece C d r s →
    ∃ b e : ℝ, t < b ∧ b ≤ 1 ∧ s < e ∧ e ≤ 1 ∧
      c.run '' Icc t b ⊆ A.neighborhood C ∧ d.run '' Icc s e ⊆ B.neighborhood C ∧
      A.piece C c t b = B.piece C d s e ∧ (A.piece C c t b).Nontrivial

end BankView

end IGBlueprint
