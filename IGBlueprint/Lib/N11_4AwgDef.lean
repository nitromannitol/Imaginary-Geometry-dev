import IGBlueprint.Lib.N11_4ArbDefs

/-!
# Node 11.4, the arrival at the shapes `redraw` and `walk s`: corrected text for the gates (B7)

TEXT CHANGE. `N11_4Arb.GateStepB` cannot hold as written when a side has a shield: `P` occurs in no hypothesis about
the key, and `ApartA` says only that the near flank is disjoint from the slit. A flank which runs very close beside the slit, from the hull to
the far levels, leaves no room for a gate with constants chosen before the key. `GateStepC` has one hypothesis more, `KeyP`: up to the
level `14L` the near flanks lie in `P`. A chord with `FlanksA J P Z x` gives it (`keyP_of_flanks`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit twin)

/-- Up to the level `14L` the near flanks with a shield lie in the fixed set `P`. -/
def KeyP (J : Junction) (P : Set Sph) (k : Key) : Prop :=
  ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → bar J k t ∩ J.e.near (-(14 * J.L)) ⊆ P

/-- **B7, corrected.** The two gates, with constants which do not depend on the key. -/
def GateStepC : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z S : Set Sph, SeatA J P Z → HullS J Z S →
  ∀ r : Side → ℝ, ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧
  ∀ (k : Key) (U : Set Sph) (a : ChordData) (b ℓ m : Side → ℝ), SlitA J k → ApartA J k → KeyP J P k → DomB J S k U →
    ChartB J Z r k U a b ℓ m →
    ∃ (core : SphereMap) (gate : Fin 2 → Gate),
      (∀ N B, a.bounded N B → Partition.validW ⟨a, core, gate⟩ N B δ) ∧ PlacedB J Z S ℓ m ⟨a, core, gate⟩ ∧
      ∀ i, |level (a.f (gate i rCenter))| ≤ H

/-- The new hypothesis holds for the key of a chord. -/
theorem keyP_of_flanks {J : Junction} {P Z : Set Sph} {x : ArrChord} (F : FlanksA J P Z x) : KeyP J P (x.key J .redraw) :=
  fun t h _ hp => F.facts.inP t ⟨(F.facts.sub t h).1 hp.1, hp.2⟩

theorem gateStepC_of (h : GateStepB) : GateStepC := fun J hJ hA P Z S hP hS r => by
  obtain ⟨δ, H, hδ, hH, h1⟩ := h J hJ hA P Z S hP hS r
  exact ⟨δ, H, hδ, hH, fun k U a b ℓ m hk hap _ hd C => h1 k U a b ℓ m hk hap hd C⟩

end Lib.N11_4Awg
end IGBlueprint
