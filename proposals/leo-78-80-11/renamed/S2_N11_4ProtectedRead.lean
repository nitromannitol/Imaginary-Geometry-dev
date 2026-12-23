import IGBlueprint.Lib.S2_N11_4ProtectedStroke
import IGBlueprint.Lib.S2_N11_4MiddleMeas

/-!
# Node 11.4: the measurability part of `ReadPieces`

The test of the middle arc of a copy is measurable, because the labels are valid and the set of chords
`Middle` is measurable.  What is left of `ReadPieces` are the two readings `ReadUp` and `ReadDown`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4ProtectedStroke

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected

/-- The test of the middle arc is measurable, for a copy whose two labels are those of the junctions. -/
theorem measurable_mTest {A : Scheme} (C : Copy A) {L D : ℝ} {out : Bool} {J₀ J₁ : Junction}
    (ok₀ : J₀.OK) (ok₁ : J₁.OK) (he₀ : J₀.e = .bottom) (he₁ : J₁.e = .top)
    (h₀lab : C.label out .bottom = J₀.A.mid J₀.i) (h₁lab : C.label out .top = J₁.A.mid J₁.i) :
    MeasurableSet (C.mTest L D out false) := by
  have huses : ∀ e, MeasurableSet {c : Curve | (C.label out e).uses e false c} := by
    intro e
    cases e
    · rw [h₀lab, ← he₀]
      exact (ok₀.valid.1 J₀.i).2.2.2.2.1.1
    · rw [h₁lab, ← he₁]
      exact (ok₁.valid.1 J₁.i).2.2.2.2.1.1
  have e : C.mTest L D out false = {c : Curve | Middle c} ∩
      (zoomEnd .bottom (C.height L D out .bottom) ⁻¹' {c : Curve | (C.label out .bottom).uses .bottom false c} ∩
        zoomEnd .top (C.height L D out .top) ⁻¹' {c : Curve | (C.label out .top).uses .top false c}) := by
    ext c
    constructor
    · rintro ⟨hm, hf⟩
      exact ⟨hm, hf .bottom, hf .top⟩
    · rintro ⟨hm, hb, ht⟩
      refine ⟨hm, fun e => ?_⟩
      cases e
      · exact hb
      · exact ht
  rw [e]
  exact measurableSet_middle.inter
    (((huses .bottom).preimage (meas_zoom _ _)).inter ((huses .top).preimage (meas_zoom _ _)))

/-- NAMED STATEMENT: the two readings, for the copies whose labels are those of the junctions.  Nothing is
asked of the copy of labels: the readings use the two middle labels only, through `J.OK`. -/
def Readings (k : ℝ) (p : Profile) : Prop :=
  ∀ (c : Side → Curve), ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
        ReadUp k J₀ J₁ (base k p) c D₀ D₁ (p.reference k) (C.mTest L D out false) (C.middle L D out) ∧
        ReadDown k J₀ J₁ (base k p) c D₀ D₁ (J₀.A.mid J₀.i).longer (J₁.A.mid J₁.i).longer (p.reference k)
          (C.mTest L D out false) (C.mTest L D out true) (C.middle L D out)

/-- **`ReadPieces` from the two readings.** -/
theorem readPieces_of {k : ℝ} {p : Profile} (h : Readings k p) : ReadPieces k p := by
  intro c
  filter_upwards [h c] with L hL
  intro A _ J₀ J₁ hE he₀ he₁ hp hJL hA₀ hA₁
  obtain ⟨Dmin, hD⟩ := hL A J₀ J₁ hE he₀ he₁ hp hJL hA₀ hA₁
  refine ⟨Dmin, fun C hC D hD' out D₀ D₁ h0 h1 l0 l1 e0 e1 => ?_⟩
  exact ⟨measurable_mTest C hE.ok₀ hE.ok₁ he₀ he₁ l0 l1,
    hD C hC D hD' out D₀ D₁ h0 h1 l0 l1 e0 e1⟩

/-- **The two readings for any copy of labels**: `ReadPieces` without the admissibility of the copy. -/
theorem readPieces_all {k : ℝ} {p : Profile} (h : Readings k p) (c : Side → Curve) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
        ReadUp k J₀ J₁ (base k p) c D₀ D₁ (p.reference k) (C.mTest L D out false) (C.middle L D out) ∧
        ReadDown k J₀ J₁ (base k p) c D₀ D₁ (J₀.A.mid J₀.i).longer (J₁.A.mid J₁.i).longer (p.reference k)
          (C.mTest L D out false) (C.mTest L D out true) (C.middle L D out) :=
  h c

/-- NAMED STATEMENT, OPEN: the first reading alone, for the copies whose labels are those of the junctions. -/
def ReadingsUp (k : ℝ) (p : Profile) : Prop :=
  ∀ (c : Side → Curve), ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
        ReadUp k J₀ J₁ (base k p) c D₀ D₁ (p.reference k) (C.mTest L D out false) (C.middle L D out)

/-- NAMED STATEMENT, OPEN: the converse reading alone. -/
def ReadingsDown (k : ℝ) (p : Profile) : Prop :=
  ∀ (c : Side → Curve), ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
        ReadDown k J₀ J₁ (base k p) c D₀ D₁ (J₀.A.mid J₀.i).longer (J₁.A.mid J₁.i).longer (p.reference k)
          (C.mTest L D out false) (C.mTest L D out true) (C.middle L D out)

/-- The two readings may be proved apart. -/
theorem readings_of_up_down {k : ℝ} {p : Profile} (up : ReadingsUp k p) (down : ReadingsDown k p) :
    Readings k p := by
  intro c
  filter_upwards [up c, down c] with L hu hd
  intro A J₀ J₁ hE he₀ he₁ hp hJL hA₀ hA₁
  obtain ⟨Du, hDu⟩ := hu A J₀ J₁ hE he₀ he₁ hp hJL hA₀ hA₁
  obtain ⟨Dd, hDd⟩ := hd A J₀ J₁ hE he₀ he₁ hp hJL hA₀ hA₁
  refine ⟨max Du Dd, fun C hC D hD out D₀ D₁ h0 h1 l0 l1 e0 e1 => ?_⟩
  exact ⟨hDu C hC D hD out D₀ D₁ (le_of_max_le_left h0) (le_of_max_le_left h1) l0 l1 e0 e1,
    hDd C hC D hD out D₀ D₁ (le_of_max_le_right h0) (le_of_max_le_right h1) l0 l1 e0 e1⟩

end IGBlueprint.Lib.N11_4ProtectedStroke

end
