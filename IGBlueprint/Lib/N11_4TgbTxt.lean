import IGBlueprint.Lib.N11_4TrimAltParts

/-! # Node 11.4: the names of the corrected parts of the alternative chord

The corrected texts (`near` in the completion, `IsOpen Z` in the locality clause, the room of the junctions for the word, the region, the locality clause and the readings) are now the texts of
`N11_4TrimAltParts`. This module keeps the names of `N11_4Tgb`, so that the files written over them go on to compile: each is an abbreviation of the name in `N11_4`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4BorelChart

section
variable (J₀ J₁ : Junction) (κ : Shape)

abbrev NearCompleted (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x₀ : MidChord) (R : MidRec → Curve) (x : MidChord) : Prop :=
  TrimCompleted J₀ J₁ κ phys x₀ R x

abbrev NearSetup (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph)
    (x₀ : MidChord) (R : MidRec → Curve) (Φ : MidRec → SphereMap) : Prop :=
  TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ
end

section
variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph}
  {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ : MidChord} {R : MidRec → Curve} {Φ : MidRec → SphereMap}

theorem NearCompleted.toTrimCompleted {x : MidChord} (h : NearCompleted J₀ J₁ κ phys x₀ R x) : TrimCompleted J₀ J₁ κ phys x₀ R x := h

theorem NearSetup.toTrimAltSetup (h : NearSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ := h

/-- The completions stay near the first end. -/
theorem NearSetup.near (h : NearSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) :
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → (R (trim J₀ J₁ κ x)).trace ⊆ J₀.e.near (-(5 * J₀.L)) :=
  fun x ok hs => (h.done x ok hs).near
end

abbrev TrimAltChoiceStep (κ : Shape) : Prop := N11_4.TrimAltChoiceStep κ
abbrev TrimAltWordStep (κ : Shape) : Prop := N11_4.TrimAltWordStep κ
abbrev TrimAltRegionStep (κ : Shape) : Prop := N11_4.TrimAltRegionStep κ
abbrev TrimAltAgreeStep (κ : Shape) : Prop := N11_4.TrimAltAgreeStep κ
abbrev TrimAltOrderStep (κ : Shape) : Prop := N11_4.TrimAltOrderStep κ
abbrev TrimAltReadStep (κ : Shape) : Prop := N11_4.TrimAltReadStep κ

theorem word_of_old {κ : Shape} (h : N11_4.TrimAltWordStep κ) : TrimAltWordStep κ := h
theorem region_of_old {κ : Shape} (h : N11_4.TrimAltRegionStep κ) : TrimAltRegionStep κ := h
theorem read_of_old {κ : Shape} (h : N11_4.TrimAltReadStep κ) : TrimAltReadStep κ := h

/-- **`TrimAltStmt` from the six statements.** -/
theorem trimAltStmt_ofNear {κ : Shape} (hC : TrimAltChoiceStep κ) (hG : TrimAltRegionStep κ)
    (hW : TrimAltWordStep κ) (hA : TrimAltAgreeStep κ) (hO : TrimAltOrderStep κ) (hR : TrimAltReadStep κ) :
    TrimAltStmt κ := trimAltStmt_of_parts hC hG hW hA hO hR

end IGBlueprint.Lib.N11_4Tgb
