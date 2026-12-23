import IGBlueprint.Lib.S2_N11_4FrJoin
import IGBlueprint.Lib.S2_N11_4FrJoinLoc

/-!
# Node 11.4: the free half of `DepartureStmt`

In the words of `N11_4Frames`: `N11_4FrJoinLoc` with `Rt = Tube.beyond`. Each shape can be proved on its own.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Fre

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

/-- What `DepartureLocalStmt` asks for the junction `J` and the shape `κ`. -/
def LocalStmtAt (J : Junction) (κ : Shape) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop :=
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 1 → ℂ → Sph), Measurable alt ∧
        ∀ x : DepChord, x.OK J κ r N₀ B₀ →
          ∃ A : Comparison 1, departureW (J.box κ).F A r N B δ H ∧
            A.before.d = x.zoomed J κ ∧ A.alt.d = alt (x.key J) ∧
            A.alt.d.launch = (J.box κ).F.point ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box κ).F.K, (longerBox (J.box κ)).openRoute A r δ c) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J) i) withRails

theorem departureLocalStmt_iff : DepartureLocalStmt ↔ ∀ (J : Junction), J.OK → ∀ κ, J.allows κ →
    (∃ c, Uses (J.box κ).X J.e c) → ∀ (r : Side → ℝ), (∀ s, -2 < r s) → ∀ (N₀ : ℕ) (B₀ : ℝ),
      LocalStmtAt J κ r N₀ B₀ := Iff.rfl

/-- One shape at a time: the design gives the local departure comparison. -/
theorem local_of_design {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (h : DesignAt J κ r N₀ B₀) : LocalStmtAt J κ r N₀ B₀ :=
  local_of_designR (Rt := Tube.beyond) hJ hκ h

/-! ### The free half -/

/-- **`DepartureLocalStmt` at `κ = .free`**, from the two room statements. -/
theorem departureLocalStmt_free (P5 : FrontRoomStep) (P6 : RearRoomStep) :
    ∀ (J : Junction), J.OK → (∃ c, Uses (J.box .free).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box .free).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 1 → ℂ → Sph), Measurable alt ∧
        ∀ x : DepChord, x.OK J .free r N₀ B₀ →
          ∃ A : Comparison 1, departureW (J.box .free).F A r N B δ H ∧
            A.before.d = x.zoomed J .free ∧ A.alt.d = alt (x.key J) ∧
            A.alt.d.launch = (J.box .free).F.point ∧
            (Shape.free = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box .free).F.K, (longerBox (J.box .free)).openRoute A r δ c) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J) i) withRails :=
  fun J hJ hU r hr N₀ B₀ => local_of_design hJ (show J.allows .free from trivial) (design_free P5 P6 J hJ hU r hr N₀ B₀)

/-- **`DepartureStmt` at `κ = .free`**, from the two room statements. -/
theorem departureStmt_free (P5 : FrontRoomStep) (P6 : RearRoomStep) :
    ∀ (J : Junction), J.OK → (∃ c, Uses (J.box .free).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box .free).F N H ∧
      ∀ x : DepChord, x.OK J .free r N₀ B₀ →
        ∃ A : Comparison 1, departureW (J.box .free).F A r N B δ H ∧ A.before.d = x.zoomed J .free ∧
          A.alt.d.launch = (J.box .free).F.point ∧
          (Shape.free = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            ∀ c ∈ (J.box .free).F.K, (longerBox (J.box .free)).openRoute A r δ c) := by
  intro J hJ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, -, hx⟩ := departureLocalStmt_free P5 P6 J hJ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, hv, fun x ok => ?_⟩
  obtain ⟨A, h1, h2, -, h3, h4, -⟩ := hx x ok
  exact ⟨A, h1, h2, h3, h4⟩

/-- `DepartureStmt` at one shape. -/
def DepartureStmtAt (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∀ x : DepChord, x.OK J κ r N₀ B₀ →
        ∃ A : Comparison 1, departureW (J.box κ).F A r N B δ H ∧ A.before.d = x.zoomed J κ ∧
          A.alt.d.launch = (J.box κ).F.point ∧
          (κ = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            ∀ c ∈ (J.box κ).F.K, (longerBox (J.box κ)).openRoute A r δ c)

theorem departureStmt_iff : DepartureStmt ↔ ∀ κ, DepartureStmtAt κ :=
  ⟨fun h κ J hJ hκ => h J hJ κ hκ, fun h J hJ κ hκ => h κ J hJ hκ⟩

theorem departureStmtAt_free (P5 : FrontRoomStep) (P6 : RearRoomStep) : DepartureStmtAt .free :=
  fun J hJ _ hU => departureStmt_free P5 P6 J hJ hU

/-! ### What the other two shapes still have to give -/

/-- The design of the departure of the redrawn chord, between the two shields. OPEN. -/
def RedrawDesign : Prop :=
  ∀ (J : Junction), J.OK → (∃ c, Uses (J.box .redraw).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) → ∀ (N₀ : ℕ) (B₀ : ℝ), DesignAt J .redraw r N₀ B₀

/-- The design of the departure of a walk on the side `s`. OPEN. -/
def WalkDesign : Prop :=
  ∀ (J : Junction), J.OK → ∀ s, J.allows (.walk s) → (∃ c, Uses (J.box (.walk s)).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) → ∀ (N₀ : ℕ) (B₀ : ℝ), DesignAt J (.walk s) r N₀ B₀

/-- The whole departure design: the two room statements and the designs of the other two shapes. -/
theorem departureDesign_of_shapes (P5 : FrontRoomStep) (P6 : RearRoomStep) (hR : RedrawDesign) (hW : WalkDesign) :
    DepartureDesign := by
  intro J hJ κ hκ hU r hr N₀ B₀
  cases κ with
  | redraw => exact hR J hJ hU r hr N₀ B₀
  | walk s => exact hW J hJ s hκ hU r hr N₀ B₀
  | free => exact design_free P5 P6 J hJ hU r hr N₀ B₀

theorem departureLocalStmt_of_shapes (P5 : FrontRoomStep) (P6 : RearRoomStep) (hR : RedrawDesign)
    (hW : WalkDesign) : DepartureLocalStmt :=
  departureStmt_of_design (departureDesign_of_shapes P5 P6 hR hW)

theorem departureStmt_of_shapes (P5 : FrontRoomStep) (P6 : RearRoomStep) (hR : RedrawDesign)
    (hW : WalkDesign) : DepartureStmt :=
  departure_of_local (departureLocalStmt_of_shapes P5 P6 hR hW)

end Lib.N11_4Fre
end IGBlueprint
