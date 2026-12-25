import MoT.S03S1
import MoT.AncItems
import MoT.Sk15Join

/-!
# Section 3, the join: each numbered result and each statement of the running text, exactly as in the numbered statements

DMS 1.2 and 1.3 are statements of
Section 15: they come from the numbered statements `anc_15_4` and `anc_15_text_fan`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk03

/-! ## DMS 1.1 to 1.3 -/

/-- **DMS 1.1**, proved (3.S1). -/
theorem dms1_1 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2),
    (∀ (U V W : Window) (f g : ℂ → ℂ), Conf f V U → Conf g W V → ∀ h : Fld U,
      chg γ W g (chg γ V f h) = chg γ W (f ∘ g) h) ∧
    (∀ n : ℕ, Equivalence fun S T : {S : Srf n // S.Valid} => SameSrf γ S.1 T.1) ∧
    (∀ (n : ℕ) (S : Srf n) (V : Window) (ψ : ℂ → ℂ), S.Valid → ConfOnto ψ V S.dom →
      (S.pull γ V ψ).Valid) ∧
    ConfOnto (fun z => z ^ 2) halfDisk slitDisk ∧
    ∃ F G : Filter ℂ, F ≠ G ∧ IsMark slitDisk F ∧ IsMark slitDisk G ∧
      F ≤ 𝓝 (1 / 4) ∧ G ≤ 𝓝 (1 / 4) ∧
      F.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (1 / 2) ∧
      G.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (-1 / 2) := @S03S1.item1_1

/-- **DMS 1.2**, from Theorem 15.4. -/
theorem dms1_2 : ∀ (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂),
    HasLawOn (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r))
      ((wedge γ W₁).prod (wedge γ W₂)) := @Anc.item1_2_of

/-- **DMS 1.3**, first part, from the fan of Section 15. -/
theorem dms1_3 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i),
    HasLawOn (rawDecorated γ (∑ i, w i) (fanLaw γ w)) (fun r i => sector γ i r)
      (Measure.pi fun i => wedge γ (w i)) := fun γ hγ n w hw => (MoT.Sk15.join_15_text_fan γ hγ n w hw).1

end MoT.Sk03
