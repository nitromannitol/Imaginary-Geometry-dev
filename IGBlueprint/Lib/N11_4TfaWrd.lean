import IGBlueprint.Lib.N11_4TfaDefs

/-! # Node 11.4, the third gate: corrected texts

TEXT CHANGE. `Reads.boxOff` (`N11_4TfaDefs`) and `FarGate.seat` (`N11_4TfgDefs`) say that no flank meets the box of the middle at the other end. The labels
say this only when there is a central arc of that middle label (`Central.mixed` speaks of pairs of arcs): if no chord uses the label, `midK` may be empty
and a flank may run through the box. So `SetStep`, `ReadStep` and `FarGateStep` are false as typed for such labels. Changed:
* `boxOff` is asked only if the chord has an arc (`ReadsW`, `FarGateW`);
* `Inner` and `seat` speak only of the points of the box which lie in the domain of the chord (`InnerW`, `FarGateW`); there is one by `meets₁`.
All other words are those of the old texts. `ChartStep`, `RoomStep`, `PickStep`, `Fat`, `Flk`, `Meet`, `Cht`, `Test` do not change. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- **`Reads`, corrected**: only `boxOff` is changed. -/
structure ReadsW (J₀ J₁ : Junction) (κ : Shape) (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ) (x : MidChord) : Prop where
  flk : Flk J₁ N Q ε (keyArcs J₁ x)
  record : Alike J₁ N (keyArcs J₁ x) (recArcs J₁ (trim J₀ J₁ κ x))
  trimmed : ∀ t, up J₁ x.D₁ '' front J₁ (keyArcs J₁ x t) ⊆ ((trim J₀ J₁ κ x).2.1 t).trace
  hull : ∃ O : Set Sph, IsOpen O ∧ hull J₁ κ x.D₁ ⊆ O ∧ O ∩ closure half ⊆ up J₁ x.D₁ '' N
  late : ∀ t, ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace ⊆ N11_4Tfg.hull J₁ κ x.D₁
  arcs : ∀ m, x.Arc J₀ J₁ κ m → m.trace ∩ up J₁ x.D₁ '' lev J₁ 15 ⊆ up J₁ x.D₁ '' str J₁ N ε (keyArcs J₁ x)
  /-- what the key does not see of a flank -/
  back : ∀ t, (x.c t).trace ∩ up J₁ x.D₁ '' lev J₁ 15 ⊆
    up J₁ x.D₁ '' ((keyArcs J₁ x t).trace ∪ str J₁ N ε (keyArcs J₁ x) \ lev J₁ 6)
  boxNear : midArea J₁ κ x ⊆ up J₁ x.D₁ '' lev J₁ 2
  /-- if the chord has an arc -/
  boxOff : ∀ m, x.Arc J₀ J₁ κ m → ∀ t, Disjoint (midArea J₁ κ x) (x.c t).trace

/-- **`Inner`, corrected**: only for the points of the box in the domain of the chord. -/
def InnerW (J₁ : Junction) (κ : Shape) (x : MidChord) : Prop :=
  ∀ b ∈ midArea J₁ κ x ∩ x.d.region, connectedComponentIn (half \ ⋃ t, (x.c t).trace) b ∩ up J₁ x.D₁ '' lev J₁ 6 ⊆
    up J₁ x.D₁ '' dom J₁ ∅ (keyArcs J₁ x)

/-- **P1, the labels**, corrected. -/
def SetStepW (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∃ (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ), Fat J₁ N Q ∧ 0 < ε ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → ReadsW J₀ J₁ κ N Q ε x

/-- **P2, the two sides of a chord**, corrected. -/
def SideStepW (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ), Fat J₁ N Q → 0 < ε →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → ReadsW J₀ J₁ κ N Q ε x →
      Meet J₁ (keyArcs J₁ x) ∧ InnerW J₁ κ x

/-- **`FarGate`, corrected**: `seat` is changed and `boxOff` is new. -/
structure FarGateW (J₀ J₁ : Junction) (κ : Shape) (x : MidChord) (G : ℂ → Sph) : Prop where
  cont : ContinuousOn G withRails
  inj : InjOn G withRails
  inside : G '' rect ⊆ half \ ⋃ t, (x.c t).trace
  rails : ∀ w ∈ withRails \ rect, ∃ t, G w ∈ ((trim J₀ J₁ κ x).2.1 t).trace
  level : G '' withRails ⊆ window J₁ x.D₁
  off : Disjoint (G '' withRails) (hull J₁ κ x.D₁)
  closes : Disjoint (closure (connectedComponentIn (offGate x G) (G ⟨-2, 1/2⟩))) (hull J₁ κ x.D₁)
  cap : connectedComponentIn (offGate x G) (G ⟨2, 1/2⟩) ⊆ window J₁ x.D₁
  /-- the part of the box in the domain of the chord is seen from the gate in the window -/
  seat : midArea J₁ κ x ∩ x.d.region ⊆ connectedComponentIn ((half \ ⋃ t, (x.c t).trace) ∩ window J₁ x.D₁) (G ⟨-2, 1/2⟩)
  /-- if the chord has an arc -/
  boxOff : ∀ m, x.Arc J₀ J₁ κ m → ∀ t, Disjoint (midArea J₁ κ x) (x.c t).trace
  late : ∀ t, ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace ⊆ hull J₁ κ x.D₁
  arcs : ∀ m, x.Arc J₀ J₁ κ m → Disjoint m.trace (G '' withRails)

/-- **P6, the clauses of `FarGateW`**, corrected. -/
def ReadStepW (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ), Fat J₁ N Q → 0 < ε →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → ReadsW J₀ J₁ κ N Q ε x → Meet J₁ (keyArcs J₁ x) → InnerW J₁ κ x →
      ∀ (f : SphereMap) (p q : Side → ℝ), Cht J₁ N ε (keyArcs J₁ x) f p q →
        ∀ (δ H : ℝ) (γ : Gate) (a b : ℝ → ℝ), 0 < δ → Arch γ a b → Test J₁ N ε δ H (keyArcs J₁ x) f γ a b →
          FarGateW J₀ J₁ κ x (up J₁ x.D₁ ∘ f ∘ γ)

/-- **The third gate**, corrected. -/
def FarGateStepW (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∃ (G : (ℝ × ℝ) × Key × Key → ℂ → Sph) (pic : (ℝ × ℝ) × Key → ℂ → Sph),
    Measurable (fun p : ((ℝ × ℝ) × Key) × ℂ => pic p.1 p.2) ∧
    GateBounds (fun k (_ : Fin 1) => G k) (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ (fun k (_ : Fin 1) => G k) (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      EqOn (pic (trim J₀ J₁ κ x)) (G (x.key J₀ J₁ κ)) withRails ∧ FarGateW J₀ J₁ κ x (G (x.key J₀ J₁ κ))

/-- `OneChord` with the corrected third gate. -/
def OneChordW (κ : Shape) (P : Junction → Junction → ((ℝ × ℝ) × Key → ChordData) → ((ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) →
    ((ℝ × ℝ) × Key → Fin 2 → Gate) → ((ℝ × ℝ) × Key × Key → ℂ → Sph) → MidChord → ℕ → ℝ → Prop) : Prop :=
  MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => ∀ (N : ℕ) (B : ℝ) (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (g₀ : MidChord → Fin 2 → Gate) (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate)
    (G : (ℝ × ℝ) × Key × Key → ℂ → Sph) (x : MidChord), x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    FirstAtF J₀ J₁ κ alt phys g₀ g₁ x N B → FarGateW J₀ J₁ κ x (G (x.key J₀ J₁ κ)) → P J₀ J₁ alt phys g₁ G x N B

/-- `RailStep` with the corrected third gate. -/
def RailStepW (κ : Shape) : Prop := OneChordW κ fun J₀ J₁ alt _ g₁ G x _ _ =>
  (∃ g, Lifts (alt (trim J₀ J₁ κ x)).f (G (x.key J₀ J₁ κ)) g) ∧
  ∀ γ, Lifts (alt (trim J₀ J₁ κ x)).f (G (x.key J₀ J₁ κ)) γ → Cross3 (trio (g₁ (trim J₀ J₁ κ x)) γ)

/-- `FrameStep` with the corrected third gate. -/
def FrameStepW (κ : Shape) : Prop := OneChordW κ fun J₀ J₁ alt phys g₁ G x N B =>
  ∀ (core : (ℝ × ℝ) × Key → SphereMap) (γ : (ℝ × ℝ) × Key → Gate),
    Lifts (alt (trim J₀ J₁ κ x)).f (G (x.key J₀ J₁ κ)) (γ (trim J₀ J₁ κ x)) →
    Cross3 (trio (g₁ (trim J₀ J₁ κ x)) (γ (trim J₀ J₁ κ x))) →
    StripChart (core (trim J₀ J₁ κ x)) (commOf (trio (g₁ (trim J₀ J₁ κ x)) (γ (trim J₀ J₁ κ x)))) (pt 0) (core (trim J₀ J₁ κ x) pole) →
    ∃ (c₀ : SphereMap) (h₀ : Fin 3 → Gate), TrimFrameAt J₀ J₁ κ
      ⟨alt, core, fun z => trio (g₁ z) (γ z), fun _ => c₀, fun _ => h₀, fun k => trio (phys k) (G k)⟩ x N B

/-- The old `Inner` gives the new one. -/
theorem Inner.toW {J₁ : Junction} {κ : Shape} {x : MidChord} (h : Inner J₁ κ x) : InnerW J₁ κ x := fun b hb => h b hb.1

end IGBlueprint.Lib.N11_4Tfa
