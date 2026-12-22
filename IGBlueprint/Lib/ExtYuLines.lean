import IGBlueprint.Lib.ExtYuExist
import IGBlueprint.Lib.N7_1Check

/-!
# The joint law of two flow lines, for a given pair of words
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open QuantumZipper (chiC)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.YuWays
open InteractingSLE

theorem cum_tilde (w : Word) (b : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (tildeWord w b).cum s r = s.select (b + 2) (-b - 2) + w.cum s r := by
  rw [N14_1.cum_list', N14_1.cum_list']
  cases s <;> simp [tildeWord, Word.atSide, Side.select, hr]

theorem ordered_tilde {w : Word} (hw : w.ordered) (b : ℝ) : (tildeWord w b).ordered := by
  rw [N7_1K.ordered_iff] at hw ⊢
  obtain ⟨⟨hl, hL⟩, hr, hR⟩ := hw
  refine ⟨⟨List.pairwise_cons.2 ⟨hL, hl⟩, ?_⟩, List.pairwise_cons.2 ⟨hR, hr⟩, ?_⟩
  · rintro m hm
    rcases List.mem_cons.1 hm with rfl | h
    · exact le_rfl
    · exact hL m h
  · rintro m hm
    rcases List.mem_cons.1 hm with rfl | h
    · exact le_rfl
    · exact hR m h

theorem holderDraw_congr {k b : ℝ} {w w' : Word} {σ : Side} {c : Curve} (h : ∀ s r, 0 ≤ r → w.cum s r = w'.cum s r) :
    holderDraw k w σ b c = holderDraw k w' σ b c := by
  unfold holderDraw
  congr 1
  funext Q
  exact propext (N5_3Fin.holder_congr h)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The joint law of two flow lines of one field.** -/
theorem lines_joint {κ ρ θ₁ θ₂ : ℝ} {b : Steps} {h : Ω → HField} {ηR ηL : Ω → ℝ≥0 → ℂ} {ζR ζL : Ω → ℝ≥0∞} {w : Word}
    (hκ : 0 < κ) (hκ4 : κ < 4) (hb : b.valid) (hρ : -2 < ρ) (hθ : (θ₂ - θ₁) * chiC κ = lam κ * (ρ + 2))
    (hw : w.legal) (ht : (tildeWord w ρ).legal) (cL : ∀ s r, 0 ≤ r → (b.word κ 0 θ₂).cum s r = w.cum s r)
    (cR : ∀ s r, 0 ≤ r → (b.word κ 0 θ₁).cum s r = (tildeWord w ρ).cum s r)
    (hh : IsGFFWithBoundaryData P h b.value b.changes) (hR : IsFlowLine κ b.value b.changes 0 θ₁ P h ηR ζR)
    (hL : IsFlowLine κ b.value b.changes 0 θ₂ P h ηL ζL) {B : Set Curve} (hB : MeasurableSet B) :
    AEMeasurable (fun c => holderDraw κ (tildeWord w ρ) .right ρ c B) (chordal κ w) ∧
    ∀ S, MeasurableSet S → P {ω | completedTrace (ηL ω) (ζL ω) ∈ S ∧ completedTrace (ηR ω) (ζR ω) ∈ B} =
        ∫⁻ c in S, holderDraw κ (tildeWord w ρ) .right ρ c B ∂chordal κ w := by
  have lL : (b.word κ 0 θ₂).legal := ⟨N5_2.word_ordered b κ 0 θ₂, fun s r hr => by rw [cL s r hr]; exact hw.2 s r hr⟩
  have lR : (b.word κ 0 θ₁).legal := ⟨N5_2.word_ordered b κ 0 θ₁, fun s r hr => by rw [cR s r hr]; exact ht.2 s r hr⟩
  have cT : ∀ s r, 0 ≤ r → (tildeWord (b.word κ 0 θ₂) ρ).cum s r = (tildeWord w ρ).cum s r := fun s r hr => by
    rw [cum_tilde _ _ _ hr, cum_tilde _ _ _ hr, cL s r hr]
  have lT : (tildeWord (b.word κ 0 θ₂) ρ).legal := ⟨ordered_tilde lL.1 ρ, fun s r hr => by rw [cT s r hr]; exact ht.2 s r hr⟩
  obtain ⟨h', u, 𝓕, W, VL, VR, Bm, ζ, L, R, M, A, hae⟩ := lines_arms hκ hκ4 hb hρ hθ lR lL hh hR hL
  have key := A.joint ⟨hκ, hκ4.le⟩ lL lT hρ (N5_2.flowLineXL_ord _ _ _).2 (N5_2.flowLineXR_ord _ _ _).2 hB
  have e1 : chordal κ (b.word κ 0 θ₂) = chordal κ w := N14_1.chordal_eq_of_cum hκ lL.1 hw.1 cL
  have e2 : ∀ c, holderDraw κ (tildeWord (b.word κ 0 θ₂) ρ) .right ρ c = holderDraw κ (tildeWord w ρ) .right ρ c :=
    fun c => holderDraw_congr cT
  simp only [e1, e2] at key
  refine ⟨key.1, fun S hS => ?_⟩
  rw [← key.2 S hS]
  refine measure_congr ?_
  filter_upwards [hae] with ω ⟨h1, h2⟩
  apply propext
  show completedTrace (ηL ω) (ζL ω) ∈ S ∧ completedTrace (ηR ω) (ζR ω) ∈ B ↔ codeCurve (L ω) ∈ S ∧ codeCurve (R ω) ∈ B
  rw [h1, h2]

end IGBlueprint.Lib.ExtYu
