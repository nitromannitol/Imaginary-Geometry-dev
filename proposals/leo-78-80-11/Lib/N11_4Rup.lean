import IGBlueprint.Lib.N11_4RupMain
import IGBlueprint.Lib.S2_N11_4ProtectedRead
import IGBlueprint.Lib.S2_N11_4ProtectedDepart

/-!
# Node 11.4: `ReadingsUp`

The proof of the other group (branch group-a/open-pieces, a9b74882, `ReadUp/ReadingsUp.lean`).
The box of a junction is the same for the shapes `free` and `redraw`, and the clauses of an arc of the middle see the shape only
through the box. So an arc for `redraw` is an arc for `free`, and the reading is that of `read_up_full`.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Rup

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Cut
open IGBlueprint.R11w.Redrawn

noncomputable section

/-- An arc of the middle for the shape `redraw` is one for the shape `free`. -/
theorem arc_free_of_redraw {J₀ J₁ : Junction} {x : MidChord} {m : Curve} (h : x.Arc J₀ J₁ .redraw m) :
    x.Arc J₀ J₁ .free m :=
  ⟨h.simple, h.start, h.inside, h.finish, h.first, h.central₀, h.central₁, h.crossing₁, h.center₀,
    h.center₁⟩

/-- **`ReadingsUp`.** -/
theorem readingsUp {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) : ReadingsUp k p := by
  intro c
  refine Eventually.of_forall fun L => ?_
  intro A J₀ J₁ hE he₀ he₁ _ _ _ _
  obtain ⟨hg, hl, -⟩ := depart_ok hp hk
  obtain ⟨Dmin, h'⟩ := read_up_full hk hE.ok₀ hE.ok₁ he₀ he₁
  have h := h' (base k p) hg hl rfl rfl
  refine ⟨Dmin, fun C _ D _ out D₀ D₁ h0 h1 l0 l1 e0 e1 => ?_⟩
  have hT : C.mTest L D out false = testE_up J₀ J₁ D₀ D₁ := by
    ext x
    constructor
    · rintro ⟨m, f⟩
      refine ⟨m, ?_, ?_⟩
      · rw [he₀, ← l0, ← e0]; exact f .bottom
      · rw [he₁, ← l1, ← e1]; exact f .top
    · rintro ⟨m, f0, f1⟩
      refine ⟨m, fun e => ?_⟩
      cases e
      · rw [he₀, ← l0, ← e0] at f0; exact f0
      · rw [he₁, ← l1, ← e1] at f1; exact f1
  have hR : C.middle L D out = fun x => x.betweenCuts (gates_up J₀ J₁ D₀ D₁) := by
    have : C.mCut L D out = gates_up J₀ J₁ D₀ D₁ := by
      funext e
      cases e
      · show (C.label out .bottom).gate .bottom (C.height L D out .bottom) = _
        rw [l0, e0]; rfl
      · show (C.label out .top).gate .top (C.height L D out .top) = _
        rw [l1, e1]; rfl
    funext x
    show x.betweenCuts (C.mCut L D out) = _
    rw [this]
  rw [hT, hR, ← base_law k p]
  have hop : ∀ᵐ x ∂(base k p).law k, x ∈ testE_up J₀ J₁ D₀ D₁ → x.openTrace ⊆ (base k p).region := by
    refine Eventually.of_forall fun x hx => ?_
    show x.openTrace ⊆ id '' half
    rw [image_id]
    exact hx.1.2.2
  filter_upwards [h D₀ D₁ h0 h1 c hop] with x hx hxE
  obtain ⟨⟨hw, m, hm, hpre, hRx⟩, hf⟩ := hx hxE
  exact ⟨hw, m, arc_free_of_redraw hm, hpre, hf, hRx⟩

end

end IGBlueprint.R11w.Rup
