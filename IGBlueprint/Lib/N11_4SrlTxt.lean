import IGBlueprint.Lib.N11_4SqmDefs

/-! # Node 11.4, the second end: the words of `N11_4SqmDefs` with the corrected `Nest`

The members of `edgeK` need not lie in the closed half plane, so `Nest.box` and `Nest.mem₂` ask only for those which do (as `famY` at the first end).
Everything else is word for word the text of `N11_4SqmDefs`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Sqm (off rayTop rayArc rdX rdY nk ReadX ReadY pcY)
open Strand (Based)

/-- **The two sets**: as `N11_4Sqm.Nest`; `box` and `mem₂` speak of the arcs in the closed half plane only. -/
structure Nest (J : Junction) (s : Side) (tw bx : Prop) (N C : Set Sph) (K₁ K₂ : Set Curve) : Prop where
  setup : Setup N C K₁ K₂
  top : ∀ p ∈ closure half, p ∈ J.e.near (11 / 2 * J.L) → p ∈ N
  low : ∀ p ∈ closure half, p ∉ J.e.near (-(6 * J.L)) → p ∈ C
  box : bx → ∀ c ∈ J.edgeK J.h s, c.trace ⊆ closure half → c.finish ∉ J.e.near (-(20 * J.L)) → c.trace ⊆ C
  mid : ∀ c, Uses (J.A.mid J.i) J.e c → (movedTo J.e (off J) ((J.A.mid J.i).B.toV (J.e.outward c))).trace ⊆ N
  edge : tw → ∀ c, Uses (J.A.edge J.h s) J.e c → ((J.A.edge J.h s).B.toV (J.e.outward c)).trace ⊆ N
  ray : ¬tw → ∀ q ∈ closure s.physicalRay, q ∈ J.e.near (rayTop J bx) ∪ extendedLevel J.e (rayTop J bx) → q ∈ N
  mem₁ : ∀ c ∈ J.midK J.i, movedTo J.e (off J) c ∈ K₁
  mem₂ : (tw → {c ∈ J.edgeK J.h s | c.trace ⊆ closure half} ⊆ K₂) ∧ (¬tw → rayArc J s bx ∈ K₂)

/-- **B1. The sets exist.** -/
def NestStep : Prop := ∀ (J : Junction) (s : Side) (tw bx : Prop), J.OK → (∃ c, Uses (J.A.mid J.i) J.e c) →
  (∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → ∃ c, Uses (J.A.edge J.h t) J.e c) → (tw ∨ bx → J.e.wallValue (J.p.wall s) ≠ 0) → ¬(tw ∧ bx) →
    ∃ (N C : Set Sph) (K₁ K₂ : Set Curve), Nest J s tw bx N C K₁ K₂

/-- What is given of a strand with its sets at the end `b`. -/
structure At {A : Scheme} (Φ : Strand A) (N C : Set Sph) (K₁ K₂ : Set Curve) : Prop where
  geo : N11_4Sdj.Geo Φ
  based : Based Φ.p Φ.L A Φ.b Φ.J₁
  ok : Φ.OK (80 * Φ.L)
  nest : Nest Φ.J₁ Φ.s (Twin Φ.i Φ.b Φ.u) (Boxed Φ.i Φ.b Φ.u) N C K₁ K₂

/-- **B2. The middle.** -/
def ReadXStep : Prop := (∀ J : Junction, J.OK → Measurable (rdX J)) ∧ ∀ {A : Scheme} (Φ : Strand A) (N C : Set Sph) (K₁ K₂ : Set Curve), At Φ N C K₁ K₂ →
  (∀ x ∈ Φ.mids false, ReadX Φ N C K₁ x) ∧ ∀ x ∈ Φ.mids false, ∀ x' ∈ Φ.mids false, Φ.C.middle Φ.L Φ.D false x = Φ.C.middle Φ.L Φ.D false x' →
    rdX Φ.J₁ (nk Φ x) = rdX Φ.J₁ (nk Φ x')

/-- **B3. The flank.** -/
def ReadYStep : Prop := (∀ (J : Junction) (s : Side) (tw bx : Prop), J.OK → (tw → J.e.wallValue (J.p.wall s) ≠ 0) → Measurable (rdY J s tw bx)) ∧
  ∀ {A : Scheme} (Φ : Strand A) (N C : Set Sph) (K₁ K₂ : Set Curve), At Φ N C K₁ K₂ → (∀ x y, N11_4Sdj.Before Φ y → ReadY Φ N C K₂ y (flk Φ x y Φ.s) (pcY Φ x y)) ∧
    ∀ x x' y y', N11_4Sdj.Before Φ y → N11_4Sdj.Before Φ y' → (Φ.seen y).1 = (Φ.seen y').1 → pcY Φ x y = pcY Φ x' y'

end IGBlueprint.Lib.N11_4Srl
