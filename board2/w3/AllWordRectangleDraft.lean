import IGBlueprint.Lib.N5_3NormalizedHolder
import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N3_2Orders

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib YuWays

/-- The zero-power rectangle for strict lists extends to all legal finite
words by normalizing coincident and passive marks. -/
theorem all_word_rectangle_of {k d : ℝ} (hk : flowing k) (hd : 0 < d)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    (hrect : ∀ {u : Word}, u.legal →
      u.left.Pairwise (fun a b => b.1 < a.1) → u.right.Pairwise (fun a b => a.1 < b.1) →
      (tildeWord u (d/lam k-2)).legal →
      ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
        (∫⁻ c in A, holderDraw k (tildeWord u (d/lam k-2)) .right (d/lam k-2) c B ∂chordal k u) =
          ∫⁻ y in B, holderDraw k u .left (d/lam k-2) y A ∂chordal k (tildeWord u (d/lam k-2)))
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k v .right (d/lam k-2) c B ∂chordal k w) =
      ∫⁻ y in B, holderDraw k w .left (d/lam k-2) y A ∂chordal k v := by
  obtain ⟨u,hu,hcum,hl,hr⟩ := strict_word hk.1 hw
  have hcum' : ∀ s r, 0 ≤ r → (tildeWord u (d/lam k-2)).cum s r = v.cum s r := by
    intro s r hrad
    rw [N3_2.cum_add_root _ _ _ hrad,hcum]
    obtain ⟨hR,hL⟩ := cum_of_diffBy hk.1 hw.1 hv.1 h hrad
    cases s <;> simp [Side.select,hR,hL] <;> ring
  have ho := N3_2.ordered_add_root hu.1 (d/lam k-2)
  have ht : (tildeWord u (d/lam k-2)).legal :=
    ⟨ho,fun s r hr => (hcum' s r hr).symm ▸ hv.2 _ _ hr⟩
  have h₁ := N14_1.chordal_eq_of_cum hk.1 hu.1 hw.1 (fun s r _ => hcum s r)
  have h₂ := N14_1.chordal_eq_of_cum hk.1 ho hv.1 hcum'
  have he₁ (c : Curve) := holderDraw_congr hcum' k .right (d/lam k-2) c
  have he₂ (c : Curve) := holderDraw_congr (fun s r _ => hcum s r) k .left (d/lam k-2) c
  simpa only [h₁,h₂,he₁,he₂] using hrect hu hl hr ht hA hB

/-- Exact zero-power Yu rectangle for the frozen arbitrary-word inputs.
This wrapper uses the existing named external External.Yu.prop_2_1
through N3_2.rectangle, with no added external assumption. -/
theorem all_word_rectangle {k d : ℝ} (hk : flowing k) (hd : 0 < d)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k v .right (d/lam k-2) c B ∂chordal k w) =
      ∫⁻ y in B, holderDraw k w .left (d/lam k-2) y A ∂chordal k v :=
  all_word_rectangle_of hk hd hw hv h (fun {u} hu hl hr ht {A B} hA hB =>
    N3_2.rectangle hk hu hl hr (sep_weight_gt hk.1 hd) ht hA hB) hA hB

end IGBlueprint.Lib.N5_3
