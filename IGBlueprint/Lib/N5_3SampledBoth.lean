import IGBlueprint.Lib.N5_3RandomHolderPaste
import IGBlueprint.Lib.N5_3PairOrder

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- Exact branch read under each fixed good holder's actual field law. -/
def ReadsBranches (k d b : ℝ) (w : Word) (side : Side) (F : Curve × HField → Curve) : Prop :=
  ∀ {c : Curve} {P : Measure HField} [IsProbabilityMeasure P],
    (c.Simple ∧ halfChord c) → SideThin side c → PocketFields k w c P →
    ∀ p : Pocket, p.ofChord c → p.side = side →
      secondPocketPath k d b w p =ᵐ[P] fun H => p.branch (F (c,H))

/-- Both actual sampling orders exist with the prescribed conditional
second-path and shifted-field laws. -/
theorem sampled_both_explicit {k d : ℝ} (hk : ordinary k) (hd : 0 < d)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v) :
    ∃ F G : Curve × HField → Curve, Measurable F ∧ Measurable G ∧
      Conditional (paired k w) Prod.fst (fun z => (F z,shift z.2 (-d)))
        (ReadsSecond k .right v (d/lam k-2)) ∧
      Given (paired k w) Prod.fst F (holderDraw k v .right (d/lam k-2)) ∧
      Conditional (paired k v) Prod.fst (fun z => (G z,shift z.2 d))
        (ReadsSecond k .left w (d/lam k-2)) ∧
      Given (paired k v) Prod.fst G (holderDraw k w .left (d/lam k-2)) ∧
      ReadsBranches k d (d/lam k-2) w .right F ∧
      ReadsBranches k (-d) (d/lam k-2) v .left G := by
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
  obtain ⟨F,hFm,hF⟩ := exists_random_holder_graph_explicit k d b w .right
  obtain ⟨G,hGm,hG⟩ := exists_random_holder_graph_explicit k (-d) b v .left
  obtain ⟨hFc,hFg⟩ := sampled_order_of hk hw hv h hb hsepR hFm
    (fun hc hm hP => (hF hk hw hv h hc hm hb hsepR hP).1)
  obtain ⟨hGc,hGg⟩ := sampled_order_of hk hv hw hrev hb hsepL hGm
    (fun hc hm hP => (hG hk hv hw hrev hc hm hb hsepL hP).1)
  refine ⟨F,G,hFm,hGm,hFc,hFg,by simpa only [neg_neg] using hGc,hGg,?_,?_⟩
  · intro c P _ hc hm hP
    exact (hF hk hw hv h hc hm hb hsepR hP).2
  · intro c P _ hc hm hP
    exact (hG hk hv hw hrev hc hm hb hsepL hP).2

theorem sampled_both {k d : ℝ} (hk : ordinary k) (hd : 0 < d)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v) :
    ∃ F G : Curve × HField → Curve, Measurable F ∧ Measurable G ∧
      Conditional (paired k w) Prod.fst (fun z => (F z,shift z.2 (-d)))
        (ReadsSecond k .right v (d/lam k-2)) ∧
      Given (paired k w) Prod.fst F (holderDraw k v .right (d/lam k-2)) ∧
      Conditional (paired k v) Prod.fst (fun z => (G z,shift z.2 d))
        (ReadsSecond k .left w (d/lam k-2)) ∧
      Given (paired k v) Prod.fst G (holderDraw k w .left (d/lam k-2)) := by
  obtain ⟨F,G,hF,hG,hFc,hFg,hGc,hGg,_,_⟩ := sampled_both_explicit hk hd hw hv h
  exact ⟨F,G,hF,hG,hFc,hFg,hGc,hGg⟩

end IGBlueprint.Lib.N5_3
