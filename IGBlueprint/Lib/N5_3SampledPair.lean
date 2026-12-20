import IGBlueprint.Lib.N5_3SampledBoth
import IGBlueprint.Lib.N5_3YuRectangle
import IGBlueprint.Lib.N5_3LevelRectangle

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- Both actual sampling orders have the same pair marginal, by the reviewed
Yu rectangle below four and the reviewed Wang--Wu level-line rectangle at four. -/
theorem sampled_pair_explicit {k d : ℝ} (hk : ordinary k) (hd : 0 < d)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    (h4 : k = 4 → Raywise w ∧ Raywise v) :
    ∃ F G : Curve × HField → Curve, Measurable F ∧ Measurable G ∧
      Conditional (paired k w) Prod.fst (fun z => (F z,shift z.2 (-d)))
        (ReadsSecond k .right v (d/lam k-2)) ∧
      Conditional (paired k v) Prod.fst (fun z => (G z,shift z.2 d))
        (ReadsSecond k .left w (d/lam k-2)) ∧
      (paired k w).map (fun z => (z.1,F z)) = (paired k v).map (fun z => (G z,z.1)) ∧
      ReadsBranches k d (d/lam k-2) w .right F ∧
      ReadsBranches k (-d) (d/lam k-2) v .left G := by
  obtain ⟨F,G,hF,hG,hFc,hFg,hGc,hGg,hFb,hGb⟩ := sampled_both_explicit hk hd hw hv h
  refine ⟨F,G,hF,hG,hFc,hGc,sampled_pair_eq_of hk hw hv hFg hGg ?_,hFb,hGb⟩
  intro A B hA hB
  rcases hk.2.lt_or_eq with hlt | heq
  · exact all_word_rectangle ⟨hk.1,hlt⟩ hd hw hv h hA hB
  · subst k
    exact level_rectangle hd hw hv (h4 rfl).1 (h4 rfl).2 h hA hB

theorem sampled_pair {k d : ℝ} (hk : ordinary k) (hd : 0 < d)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    (h4 : k = 4 → Raywise w ∧ Raywise v) :
    ∃ F G : Curve × HField → Curve, Measurable F ∧ Measurable G ∧
      Conditional (paired k w) Prod.fst (fun z => (F z,shift z.2 (-d)))
        (ReadsSecond k .right v (d/lam k-2)) ∧
      Conditional (paired k v) Prod.fst (fun z => (G z,shift z.2 d))
        (ReadsSecond k .left w (d/lam k-2)) ∧
      (paired k w).map (fun z => (z.1,F z)) = (paired k v).map (fun z => (G z,z.1)) := by
  obtain ⟨F,G,hF,hG,hFc,hGc,hEq,_,_⟩ := sampled_pair_explicit hk hd hw hv h h4
  exact ⟨F,G,hF,hG,hFc,hGc,hEq⟩

end IGBlueprint.Lib.N5_3
