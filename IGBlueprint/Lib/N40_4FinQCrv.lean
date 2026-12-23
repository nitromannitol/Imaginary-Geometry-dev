import IGBlueprint.Lib.N42_4FinSnc
import IGBlueprint.Lib.N47_2FinEdg
import IGBlueprint.Lib.N7_4FinC

/-!
# Node 40.4: the pieces of a line in the chart of a gap

`piece`: the piece of the line from the entry to the arc time `V`, in the chart, is a simple curve with the trace `Gam [S, V]`.
`piece_eq`: it is the only simple curve with these data. `traversal_eq`: lines which agree up to the exit have the same crossing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc between_eq precedes_iff)
open IGBlueprint.Lib.N42_4Fin (Crs Gam gam_start gam_eq)

variable {l : Lens} {S S' V : ℝ}

/-- What is used of a piece. -/
structure Pie (c : Curve) (Γ : ℝ → Sph) (S V : ℝ) : Prop where
  simple : c.Simple
  start : c.start = Γ S
  finish : c.finish = Γ V
  trace : c.trace = Γ '' Icc S V

theorem Pie.eq {c c' : Curve} {Γ Γ' : ℝ → Sph} (h : Pie c Γ S V) (h' : Pie c' Γ' S V) (hSV : S ≤ V) (he : EqOn Γ Γ' (Icc S V)) : c = c' :=
  N9_4Fin.simple_eq h.simple h'.simple (by rw [h.trace, h'.trace, he.image_eq])
    (by rw [h.start, h'.start, he ⟨le_rfl, hSV⟩]) (by rw [h.finish, h'.finish, he ⟨hSV, le_rfl⟩])

theorem piece (hv : l.valid) {b : Passage} (hb : ProperLine b.pos) (C : Crs l b.pos S S') (hV : V ∈ Ioc S S') :
    Pie ((b.packedLine.between l.entry (pt (lineArc b.pos V))).map (InverseOn l.chart (closure half))) (Gam l b.pos) S V := by
  have hV1 : V ∈ Icc (0 : ℝ) 1 := C.sub ⟨hV.1.le, hV.2⟩
  have h1 := (between_eq hb C.hS hV1 hV.1).1
  have hne : pt (lineArc b.pos S) ≠ pt (lineArc b.pos V) := fun h =>
    hV.1.ne (N29_5Fin.lineArc_injOn hb C.hS hV1 (OnePoint.coe_injective h))
  have A := N47_2Fin.between_arc (N29_5Fin.packed_simple hb) ((precedes_iff hb C.hS hV1).2 hV.1.le) hne
  have hsub : (b.packedLine.between (pt (lineArc b.pos S)) (pt (lineArc b.pos V))).trace ⊆ closure l.room := by
    rw [h1]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (C.mem x ⟨C.hS.1.trans hx.1, hx.2.trans hV1.2⟩).2 ⟨hx.1, hx.2.trans hV.2⟩
  have hf : ContinuousOn (InverseOn l.chart (closure half)) (b.packedLine.between (pt (lineArc b.pos S)) (pt (lineArc b.pos V))).trace :=
    (N29_8Prop.continuousOn_inverse hv).mono hsub
  have hi : InjOn (InverseOn l.chart (closure half)) (b.packedLine.between (pt (lineArc b.pos S)) (pt (lineArc b.pos V))).trace := by
    rw [h1]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ he
    rw [C.inj hv hb ⟨hx.1, hx.2.trans hV.2⟩ ⟨hy.1, hy.2.trans hV.2⟩ he]
  obtain ⟨m1, m2, m3⟩ := N7_4Fin.map_facts' hf
  rw [C.entry]
  refine ⟨N7_4Fin.simple_map' A.simple hf hi, ?_, ?_, ?_⟩
  · exact m1.trans (congrArg _ A.start)
  · exact m2.trans (congrArg _ A.finish)
  · rw [m3, h1, image_image, image_image]; rfl

/-- **Lines which agree up to the exit have the same crossing.** -/
theorem traversal_eq (hv : l.valid) {b b' : Passage} (hb : ProperLine b.pos) (hb' : ProperLine b'.pos) (C : Crs l b.pos S S')
    (C' : Crs l b'.pos S S') (h : ∀ V ∈ Icc (0 : ℝ) S', lineArc b'.pos V = lineArc b.pos V) :
    l.traversal b'.packedLine = l.traversal b.packedLine := by
  have h1 := piece hv hb C ⟨C.lt, le_rfl⟩
  have h2 := piece hv hb' C' ⟨C.lt, le_rfl⟩
  rw [← C.exit] at h1
  rw [← C'.exit] at h2
  exact h2.eq h1 C.lt.le (gam_eq C.hS.1 h).symm

end IGBlueprint.Lib.N40_4Fin
