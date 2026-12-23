import IGBlueprint.Lib.N11_3RmuDef
import IGBlueprint.Lib.S2_N11_4FrWUse

/-!
# Node 11.4: the departure comparison with the repaired clause, and its walk-free part

`DepartureStmtU`, `DepartureLocalStmtU`: `DepartureStmt`, `DepartureLocalStmt` (`S2_N11_4Frames`) with `openRouteR beyondU` in
place of `BoxData.openRoute`. `departureStmtU_free`, `departureLocalStmtU_free`: both at the shape `free`, without hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N11_3Rmu

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N14_1FinTrcRom (beyondU)

/-- `openRoute_mono` with `openRouteR beyondU`. -/
theorem openRouteU_mono {F : BoxData} {A : Comparison 1} {r : Side → ℝ} {δ δ' : ℝ} {c : Curve} (hδ : δ' ≤ δ)
    (h : openRouteR beyondU F A r δ c) : openRouteR beyondU F A r δ' c :=
  fun u h1 h2 => N11_4FrW.shrinks_beyondU _ _ _ _ _ _ (h u h1 h2) hδ

/-- `DepartureStmt` with the repaired clause. -/
def DepartureStmtU : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∀ x : DepChord, x.OK J κ r N₀ B₀ →
        ∃ A : Comparison 1, departureW (J.box κ).F A r N B δ H ∧ A.before.d = x.zoomed J κ ∧
          A.alt.d.launch = (J.box κ).F.point ∧
          (κ = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            ∀ c ∈ (J.box κ).F.K, openRouteR beyondU (longerBox (J.box κ)) A r δ c)

/-- `DepartureLocalStmt` with the repaired clause. -/
def DepartureLocalStmtU : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 1 → ℂ → Sph), Measurable alt ∧
        ∀ x : DepChord, x.OK J κ r N₀ B₀ →
          ∃ A : Comparison 1, departureW (J.box κ).F A r N B δ H ∧
            A.before.d = x.zoomed J κ ∧ A.alt.d = alt (x.key J) ∧
            A.alt.d.launch = (J.box κ).F.point ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box κ).F.K, openRouteR beyondU (longerBox (J.box κ)) A r δ c) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J) i) withRails

theorem departureU_of_local (h : DepartureLocalStmtU) : DepartureStmtU := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, -, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, hv, fun x ok => ?_⟩
  obtain ⟨A, h1, h2, -, h3, h4, -⟩ := hx x ok
  exact ⟨A, h1, h2, h3, h4⟩

/-- One shape at a time. -/
theorem departureStmtU_iff : DepartureStmtU ↔ ∀ κ, DepartureStmtAtR beyondU κ :=
  ⟨fun h κ J hJ hκ => h J hJ κ hκ, fun h J hJ κ hκ => h κ J hJ hκ⟩

/-- The old statement gives the repaired one. -/
theorem departureStmtU_of (h : DepartureStmt) : DepartureStmtU := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, hv, fun x ok => ?_⟩
  obtain ⟨A, h1, h2, h3, h4⟩ := hx x ok
  exact ⟨A, h1, h2, h3, fun e hs c hc u h5 h6 => beyondU_of_beyond _ _ _ _ _ (h4 e hs c hc u h5 h6)⟩

/-- **`DepartureLocalStmtU` at `κ = .free`.** No hypotheses. -/
theorem departureLocalStmtU_free (J : Junction) (hJ : J.OK) (hU : ∃ c, Uses (J.box .free).X J.e c) (r : Side → ℝ)
    (hr : ∀ s, -2 < r s) (N₀ : ℕ) (B₀ : ℝ) : LocalStmtAtR beyondU J .free r N₀ B₀ :=
  local_of_designR hJ (show J.allows .free from trivial)
    (design_freeR N11_4FrW.shrinks_beyondU N11_4FrW.frontRoom N11_4FrW.rearRoomR_U J hJ hU r hr N₀ B₀)

/-- **`DepartureStmtU` at `κ = .free`.** No hypotheses. -/
theorem departureStmtU_free :
    ∀ (J : Junction), J.OK → (∃ c, Uses (J.box .free).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box .free).F N H ∧
      ∀ x : DepChord, x.OK J .free r N₀ B₀ →
        ∃ A : Comparison 1, departureW (J.box .free).F A r N B δ H ∧ A.before.d = x.zoomed J .free ∧
          A.alt.d.launch = (J.box .free).F.point ∧
          (Shape.free = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            ∀ c ∈ (J.box .free).F.K, openRouteR beyondU (longerBox (J.box .free)) A r δ c) :=
  fun J hJ hU => N11_4FrW.departureStmtAt_free_U J hJ trivial hU

/-- What is left of `DepartureStmtU`: the other two shapes. Their last clause is empty. -/
theorem departureStmtU_of_shapes (hR : DepartureStmtAtR beyondU .redraw) (hW : ∀ s, DepartureStmtAtR beyondU (.walk s)) :
    DepartureStmtU :=
  departureStmtU_iff.2 fun κ => match κ with
    | .redraw => hR
    | .walk s => hW s
    | .free => N11_4FrW.departureStmtAt_free_U

end IGBlueprint.Lib.N11_3Rmu
