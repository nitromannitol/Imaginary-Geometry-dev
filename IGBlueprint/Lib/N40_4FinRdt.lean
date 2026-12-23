import IGBlueprint.Lib.N40_4FinOwn
import IGBlueprint.Lib.N40_1FinFamily
import IGBlueprint.Lib.N42_1FinSame

/-!
# Node 40.4: the curve determines the reading

`read_same`: two regular stages with the same word whose curves up to two times have the same image and end agree in everything
which an own test may read, and the times agree.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg left_img right_img)
open InteractingSLE

variable {w : Word} {a b : Stage} {t t' : ℝ≥0}

theorem marks_same (ha : Reg w a) (hb : Reg w b) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) (hs' : (s : ℝ≥0∞) < b.life)
    (h : ∀ r ≤ s, a.W r = b.W r) (e : Side) (i : ℕ) : a.V e i s = b.V e i s := by
  have hd : ∀ r ∈ Icc (0 : ℝ) s, a.toDrive.realDriver r = b.toDrive.realDriver r := fun r hr =>
    h _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  by_cases hi : (w.atSide e).length ≤ i
  · rw [ha.fr.2.2.1 e i hi, hb.fr.2.2.1 e i hi]
  · rcases e with _ | _
    · have h1 := left_img ha.fr.1 ha.tr hs ⟨i, not_le.1 hi⟩
      have h2 := left_img hb.fr.1 hb.tr hs' ⟨i, not_le.1 hi⟩
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact congrArg Neg.neg (Sec7.Lemma71B.rightImg_congr (hb.fr.1.comp continuous_real_toNNReal).neg s.coe_nonneg
        (fun r hr => congrArg Neg.neg (hd r hr)) _)
    · have h1 := right_img ha.fr.1 ha.zero ha.tr hs ⟨i, not_le.1 hi⟩
      have h2 := right_img hb.fr.1 hb.zero hb.tr hs' ⟨i, not_le.1 hi⟩
      exact h1.trans (Eq.trans (Sec7.Lemma71B.rightImg_congr (hb.fr.1.comp continuous_real_toNNReal) s.coe_nonneg hd _) h2.symm)

/-- **The curve determines the reading.** -/
theorem read_same (ha : Reg w a) (hb : Reg w b) (ht : 0 < t) (ht' : 0 < t') (hl : (t : ℝ≥0∞) < a.life) (hl' : (t' : ℝ≥0∞) < b.life)
    (h : a.η '' Icc 0 t = b.η '' Icc 0 t') (he : a.η t = b.η t') : t = t' ∧ a.readAt t = b.readAt t := by
  obtain ⟨a', g, gW, gη⟩ := reg_full ha
  obtain ⟨b', f, fW, fη⟩ := reg_full hb
  have ga : ∀ u ∈ Icc 0 t, a'.η u = a.η u := fun u hu => gη u ((ENNReal.coe_le_coe.2 hu.2).trans hl.le)
  have fa : ∀ u ∈ Icc 0 t', b'.η u = b.η u := fun u hu => fη u ((ENNReal.coe_le_coe.2 hu.2).trans hl'.le)
  obtain ⟨e, h1, -⟩ := same_past g f ht ht' (fun u hu v hv e => by
      rw [ga u hu, ga v hv] at e
      exact ha.inj ((ENNReal.coe_le_coe.2 hu.2).trans hl.le) ((ENNReal.coe_le_coe.2 hv.2).trans hl.le) e)
    (fun u hu v hv e => by
      rw [fa u hu, fa v hv] at e
      exact hb.inj ((ENNReal.coe_le_coe.2 hu.2).trans hl'.le) ((ENNReal.coe_le_coe.2 hv.2).trans hl'.le) e)
    (by rw [image_congr ga, image_congr fa, h]) (by rw [ga t ⟨zero_le, le_rfl⟩, fa t' ⟨zero_le, le_rfl⟩, he])
  subst e
  have hW : ∀ r ≤ t, a.W r = b.W r := fun r hr => by
    have := h1 ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hr⟩
    unfold Drive.realDriver at this
    rwa [Real.toNNReal_coe, gW, fW] at this
  have hη := trace_of_driver g f (t := t) fun r hr => by rw [gW, fW]; exact hW r hr.le
  refine ⟨rfl, ?_⟩
  unfold Stage.readAt
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext v; exact hW _ (min_le_left _ _)
  · funext s i v
    exact marks_same ha hb (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) hl)
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) hl') (fun r hr => hW r (hr.trans (min_le_left _ _))) s i
  · funext v
    show a.η (min t v) = b.η (min t v)
    rw [← ga _ ⟨zero_le, min_le_left _ _⟩, ← fa _ ⟨zero_le, min_le_left _ _⟩, hη _ (min_le_left _ _)]
  · show (if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤) = if b.life ≤ (t : ℝ≥0∞) then b.life else ⊤
    rw [ite_eq_right (not_le.2 hl), ite_eq_right (not_le.2 hl')]

/-- The stopped stage is part of the reading. -/
theorem stopped_same (h : a.readAt t = b.readAt t) : RootData.stopped a t = RootData.stopped b t := by
  unfold Stage.readAt at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  have e : ∀ u v : Stage, u.W ∘ min t = v.W ∘ min t → (fun s i => u.V s i ∘ min t) = (fun s i => v.V s i ∘ min t) →
      u.η ∘ min t = v.η ∘ min t → RootData.stopped u t = RootData.stopped v t := fun u v h1 h2 h3 => by
    show (⟨⟨u.W ∘ min t, fun s i => u.V s i ∘ min t, t⟩, u.η ∘ min t⟩ : Stage) = ⟨⟨v.W ∘ min t, fun s i => v.V s i ∘ min t, t⟩, v.η ∘ min t⟩
    rw [h1, h2, h3]
  exact e a b h1 h2 h3

end IGBlueprint.Lib.N40_4Fin
