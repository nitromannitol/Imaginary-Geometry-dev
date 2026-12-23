import IGBlueprint.Lib.N50_2FinBdo
import IGBlueprint.Lib.N50_2FinStb

/-!
# Node 50.2: the explicit form of the band

`BandForm`: the band `Z` of `BandStep` is explicit. Its disks in the common disk are the images of the gaps of the closing chord, and each bank is the
image of the bank of the closing chord together with the lift `Φ` of the wall of `u` from its end at `u` up to the entry of the lower disk `V`.
This is the form in which the step `LawStep` uses the band. The common disk, its chart `F` and the disk `C` are those of `BandStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (gaps)
open IGBlueprint.Lib.N29_5Fin (lineArc)

/-- The two walls of the label `u` which bound its lower disks. -/
abbrev wal (d : Host) (s : Side) : Passage :=
  wl (incidentPair d.k (d.b.walls d.j) .left).1 (incidentPair d.k (d.b.walls d.j) .left).2 s

/-- The wall `s` of `u`, in the packed logarithmic plane, from its end over `u` up to the entry of the lower disk. -/
def wallTo (d : Host) (s : Side) : Set Sph :=
  {p | ∃ y y₁ : ℝ, 0 ≤ y ∧ y ≤ y₁ ∧ y₁ ≤ 1 ∧ p = pt (lineArc (wal d s).pos y) ∧ pt (lineArc (wal d s).pos y₁) = d.V.entry}

/-- `Φ` lifts the two walls up to the entry of the lower disk to the cover at the target. -/
structure Lft (d : Host) (C : Chamber) (Φ : SphereMap) : Prop where
  mem : ∀ s, d.V.entry ∈ wallTo d s
  cont : ∀ s, ContinuousOn Φ (wallTo d s)
  maps : ∀ s, MapsTo Φ (wallTo d s) (closure half)
  eq : ∀ s, ∀ p ∈ wallTo d s, (d.inC ∘ coverIn d.q) (Φ p) = translate d.u (expPacked p)
  entry : Φ d.V.entry = C.leave

/-- **The explicit band.** -/
structure BandEq (d : Host) (F : SphereMap) (C : Chamber) (Z : BankPair) : Prop where
  bnd : Bnd d C Z
  ins : ∀ T ∈ Z.disks, T.U ⊆ C.U → ∃ B ∈ gaps (bnk d), T = B.image (F ∘ exchange)
  tr : ∃ Φ, Lft d C Φ ∧ ∀ s, (Z s).trace = ((bnk d s).map (F ∘ exchange)).trace ∪ Φ '' wallTo d s

/-- **The explicit form of `BandStep`.** -/
def BandForm : Prop := Inp → Every fun d => ∀ F C, Fra d F C → Chd d F C → ∃ Z, BandEq d F C Z

theorem BandForm.band (h : BandForm) : BandStep := fun I K z L R hK hR => by
  filter_upwards [h I K z L R hK hR] with x h1 i j hc F C hF hC
  obtain ⟨Z, hZ⟩ := h1 i j hc F C hF hC
  exact ⟨Z, hZ.bnd⟩

end IGBlueprint.Lib.N50_2Fin
