import IGBlueprint.Lib.N42_4FinTop
import IGBlueprint.Lib.N29_8PropCross
import IGBlueprint.Lib.N54_1FinHit

/-!
# Node 42.4: the piece of a line in a lens

`Gam l q U`: the point of the line `q` at the arc time `U`, in the half-plane chart of the lens. `Crs l q S S'`: the line enters
the lens at `S` and leaves it at `S'`; the ends may be the ends of the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc pk lineArc_injOn lineArc_continuousOn packed_trace packed_point precedes_iff between_eq lineArc_mid)

variable {l : Lens} {q : ℝ → ℂ} {S S' : ℝ}

/-- The point of the line in the chart. -/
def Gam (l : Lens) (q : ℝ → ℂ) (U : ℝ) : Sph := InverseOn l.chart (closure half) (pt (lineArc q U))

structure Crs (l : Lens) (q : ℝ → ℂ) (S S' : ℝ) : Prop where
  hS : S ∈ Icc (0 : ℝ) 1
  hS' : S' ∈ Icc (0 : ℝ) 1
  lt : S < S'
  entry : l.entry = pt (lineArc q S)
  exit : l.exit = pt (lineArc q S')
  mem : ∀ U ∈ Icc (0 : ℝ) 1, pt (lineArc q U) ∈ closure l.room ↔ U ∈ Icc S S'

/-- **A crossing of a line.** -/
theorem crs_of (hv : l.valid) {b : Passage} (hb : ProperLine b.pos) (h : l.crosses b.packedLine) : ∃ S S', Crs l b.pos S S' := by
  obtain ⟨hp, htr, -⟩ := h
  obtain ⟨S, hS, hSe⟩ := packed_point hb hp.1
  obtain ⟨S', hS', hSe'⟩ := packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe, hSe'] at hp; exact (precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => N29_7Fin.entry_ne_exit hv (by rw [hSe, hSe', h])
  refine ⟨S, S', hS, hS', hlt, hSe, hSe', fun U hU => ?_⟩
  have h2 : pt (lineArc b.pos U) ∈ b.packedLine.trace := by
    rw [packed_trace hb]; exact ⟨_, ⟨U, hU, rfl⟩, rfl⟩
  have h3 : pt (lineArc b.pos U) ∈ closure l.room ↔ pt (lineArc b.pos U) ∈ (b.packedLine.between l.entry l.exit).trace := by
    rw [htr]; exact ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩
  rw [h3, hSe, hSe', (between_eq hb hS hS' hlt).1]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
    rw [← lineArc_injOn hb ⟨hS.1.trans hx.1, hx.2.trans hS'.2⟩ hU (OnePoint.coe_injective he)]; exact hx
  · exact fun h => ⟨_, ⟨U, h, rfl⟩, rfl⟩

namespace Crs

theorem sub (C : Crs l q S S') {U : ℝ} (h : U ∈ Icc S S') : U ∈ Icc (0 : ℝ) 1 := ⟨C.hS.1.trans h.1, h.2.trans C.hS'.2⟩

theorem spec (hv : l.valid) (C : Crs l q S S') {U : ℝ} (h : U ∈ Icc S S') :
    Gam l q U ∈ closure half ∧ l.chart (Gam l q U) = pt (lineArc q U) := by
  obtain ⟨x, hx, he⟩ := hv.2.2.2.1.surjOn ((C.mem U (C.sub h)).2 h)
  exact Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ l.chart z = pt (lineArc q U)) ⟨x, hx, he⟩

theorem cont (hv : l.valid) (hq : ProperLine q) (C : Crs l q S S') : ContinuousOn (Gam l q) (Icc S S') :=
  (N29_8Prop.continuousOn_inverse hv).comp
    (OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn hq).mono fun _ h => C.sub h)) fun U h => (C.mem U (C.sub h)).2 h

theorem inj (hv : l.valid) (hq : ProperLine q) (C : Crs l q S S') : InjOn (Gam l q) (Icc S S') := fun U hU V hV h => by
  have h1 := (C.spec hv hU).2.symm.trans ((congrArg l.chart h).trans (C.spec hv hV).2)
  exact lineArc_injOn hq (C.sub hU) (C.sub hV) (OnePoint.coe_injective h1)

/-- The point of the chart at a point of the line. -/
theorem eq_gam (hv : l.valid) (C : Crs l q S S') {U : ℝ} (hU : U ∈ Icc (0 : ℝ) 1) {z : Sph} (hz : z ∈ closure half)
    (h : l.chart z = pt (lineArc q U)) : U ∈ Icc S S' ∧ z = Gam l q U := by
  have h1 : U ∈ Icc S S' := (C.mem U hU).1 (h ▸ hv.2.2.2.1.mapsTo hz)
  exact ⟨h1, hv.2.2.2.1.injOn hz (C.spec hv h1).1 (h.trans (C.spec hv h1).2.symm)⟩

/-- The trace of a first part of the crossing. -/
theorem part (hv : l.valid) {b : Passage} (hb : ProperLine b.pos) (C : Crs l b.pos S S') {U : ℝ} (hU : U ∈ Ioc S S') :
    ((b.packedLine.between l.entry (pt (lineArc b.pos U))).map (InverseOn l.chart (closure half))).trace = Gam l b.pos '' Icc S U := by
  have hU1 : U ∈ Icc (0 : ℝ) 1 := C.sub ⟨hU.1.le, hU.2⟩
  have h1 := (between_eq hb C.hS hU1 hU.1).1
  rw [C.entry]
  rw [N54_1Fin.trace_map_on ((N29_8Prop.continuousOn_inverse hv).mono ?_), h1, image_image, image_image]
  · rfl
  · rw [h1]
    rintro _ ⟨_, ⟨V, hV, rfl⟩, rfl⟩
    exact (C.mem V ⟨C.hS.1.trans hV.1, hV.2.trans hU1.2⟩).2 ⟨hV.1, hV.2.trans hU.2⟩

theorem whole (hv : l.valid) {b : Passage} (hb : ProperLine b.pos) (C : Crs l b.pos S S') :
    (l.traversal b.packedLine).trace = Gam l b.pos '' Icc S S' := by
  have := C.part hv hb ⟨C.lt, le_rfl⟩
  rw [← C.exit] at this
  exact this

end Crs

end IGBlueprint.Lib.N42_4Fin
