import IGBlueprint.Lib.N5_3RandomHolderPaste
import IGBlueprint.Lib.N5_3PairOrder

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- Both actual sampling orders exist with the prescribed conditional
second-path and shifted-field laws. -/
theorem sampled_both {k d : ℝ} (hk : ordinary k) (hd : 0 < d)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v) :
    ∃ F G : Curve × HField → Curve, Measurable F ∧ Measurable G ∧
      Conditional (paired k w) Prod.fst (fun z => (F z,shift z.2 (-d)))
        (ReadsSecond k .right v (d/lam k-2)) ∧
      Given (paired k w) Prod.fst F (holderDraw k v .right (d/lam k-2)) ∧
      Conditional (paired k v) Prod.fst (fun z => (G z,shift z.2 d))
        (ReadsSecond k .left w (d/lam k-2)) ∧
      Given (paired k v) Prod.fst G (holderDraw k w .left (d/lam k-2)) := by
  let b := d/lam k-2
  have hlam := lam_pos hk.1
  have hb : -2 < b := by dsimp [b]; linarith [div_pos hd hlam]
  have hsepR : Side.right.sign*lam k-d = -Side.right.sign*lam k*(1+b) := by
    change 1*lam k-d = -(1:ℝ)*lam k*(1+(d/lam k-2))
    field_simp [hlam.ne']; ring
  have hsepL : Side.left.sign*lam k-(-d) = -Side.left.sign*lam k*(1+b) := by
    change (-1)*lam k-(-d) = -(-1:ℝ)*lam k*(1+(d/lam k-2))
    field_simp [hlam.ne']; ring
  have hrev : DiffBy k (-d) v w := by
    intro x hx
    have he := h x (by rwa [union_comm])
    linarith
  obtain ⟨F,hFm,hF⟩ := exists_random_holder_graph k d b w .right
  obtain ⟨G,hGm,hG⟩ := exists_random_holder_graph k (-d) b v .left
  obtain ⟨hFc,hFg⟩ := sampled_order_of hk hw hv h hb hsepR hFm
    (fun hc hm hP => hF hk hw hv h hc hm hb hsepR hP)
  obtain ⟨hGc,hGg⟩ := sampled_order_of hk hv hw hrev hb hsepL hGm
    (fun hc hm hP => hG hk hv hw hrev hc hm hb hsepL hP)
  exact ⟨F,G,hFm,hGm,hFc,hFg,by simpa only [neg_neg] using hGc,hGg⟩

end IGBlueprint.Lib.N5_3
