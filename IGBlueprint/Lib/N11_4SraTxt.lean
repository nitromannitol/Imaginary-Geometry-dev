import IGBlueprint.Lib.N11_4SqgA

/-! # Node 11.4, `HullStepA`: the text with the corrected clause `cen`

`HullB` is `N11_4Sqg.HullA` word for word, but for the clause `cen`; `HullStepB` is `N11_4Sqg.HullStepA` with it. (The old clause is false for an arc of `edgeK` which
touches the edge `re = -4` of the box: `outer` is an interior.) -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sra
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Sde

/-- **`HullA` with the corrected `cen`: what the sets `N` and `C` of the first end have.** Coordinates of the shields; `N` holds what the records do not see, `C` all strokes. -/
structure HullB (J : Junction) (i : Bool) (s : Side) (N C : Set Sph) : Prop where
  pair : Pair N C
  deep : closure half ∩ closure (J.e.near (11 / 2 * J.L)) ⊆ N
  far : closure half \ J.e.near (-(6 * J.L)) ⊆ C
  /-- the middle up to its last visit of `v` -/
  mid : ∀ x, Uses (J.A.mid J.i) J.e x → (movedTo J.e (offs J) ((J.A.mid J.i).B.toV (J.e.outward x))).trace ⊆ N
  /-- a walk with a box up to its last visit of `v` before the first `w` -/
  front : Boxed i J.e (J.p.wall s) → ∀ c : Curve, c.trace ⊆ closure half → (J.edge J.h s).front c →
    ((J.edge J.h s).box.toV c).trace ⊆ N
  /-- the box and the strokes -/
  box : Boxed i J.e (J.p.wall s) → inner (J.edge J.h s) ⊆ C
  /-- the strokes: a member of the family from a point of the inner part of the box up to a point beyond `-20L`, as long as it keeps off the part where the crossings are -/
  cen : Boxed i J.e (J.p.wall s) → ∀ c ∈ J.edgeK J.h s, c.start ∈ (J.edge J.h s).box.v → ∀ r₀ ∈ unitInterval, ∀ t ∈ Icc r₀ 1, c.run r₀ ∈ inner (J.edge J.h s) →
    c.run t ∉ J.e.near (-(20 * J.L)) → (∀ r ∈ Icc r₀ t, c.run r ∈ closure half \ outer (J.edge J.h s)) → c.run '' Icc r₀ t ⊆ C
  /-- the first walk, where the second one follows it: up to its last visit of `v`, and as long as it has not come below the level `0` -/
  twin : Twin i J.e (J.p.wall s) → (∀ y, Uses (J.A.edge J.h s) J.e y → ((J.A.edge J.h s).B.toV (J.e.outward y)).trace ⊆ N) ∧
    ∀ c ∈ J.edgeK J.h s, c.start ∈ (J.edge J.h s).box.v → ∀ t ∈ unitInterval, (∀ r ∈ Icc 0 t, c.run r ∈ closure half ∩ closure (J.e.near 0)) → c.run t ∈ N
  /-- the wall, where the walk runs along it, up to the level `0` -/
  flat : Flat i J.e (J.p.wall s) → closure s.physicalRay ∩ closure (J.e.near 0) ⊆ N

/-- **A1. The two sets**, with the corrected clause. Labels only: `Models`, `Central`. -/
def HullStepB : Prop := ∀ (J : Junction) (i : Bool) (s : Side), J.OK → J.e = endA i → (∃ c, Uses (J.A.mid J.i) J.e c) →
  (∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → ∃ c, Uses (J.A.edge J.h t) J.e c) →
    ∃ N C, HullB J i s N C ∧ ∀ j : Fin 3, j ≠ 2 → Setup N C (fam₁ J i s j) (famY J i s)

end IGBlueprint.Lib.N11_4Sra
