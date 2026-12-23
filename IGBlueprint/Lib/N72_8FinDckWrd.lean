import IGBlueprint.Lib.N42_4FinRlb
import IGBlueprint.Lib.N72_5FinLow

/-!
# Node 72.8, the deck lemma: words with the same positions and the same sums

`SimW w w'`: the words have the same positions, in the same order, and the same total weight at each position. So the heights, the sums and the next word after a walk are the
same (`heights`, `cum`, `ready`, `root`), a turn and a cut keep the relation (`turn`, `reword`), and regular strands with the same driver and trace are equal (`stage`).
General form of `N42_4Fin.TieW`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW Reg left_img right_img)

/-- Lists with the same positions and the same sums. -/
def SimL (l l' : Marks) : Prop := l'.map Prod.fst = l.map Prod.fst ∧ ∀ f : ℝ → ℝ, (l'.map fun m => f m.1 * m.2).sum = (l.map fun m => f m.1 * m.2).sum

def SimW (w w' : Word) : Prop := SimL w.left w'.left ∧ SimL w.right w'.right

variable {l l' : Marks} {w w' : Word} {k : ℝ}

namespace SimL

theorem refl (l : Marks) : SimL l l := ⟨rfl, fun _ => rfl⟩

theorem len (h : SimL l l') : l'.length = l.length := by simpa using congrArg List.length h.1

theorem pos (h : SimL l l') {i : ℕ} (hi : i < l.length) (hi' : i < l'.length) : l'[i].1 = l[i].1 := by
  have h1 := List.getElem_of_eq h.1 (i := i) (by simpa using hi')
  simpa using h1

theorem ite (h : SimL l l') (P : ℝ → Prop) [DecidablePred P] : (l'.map fun m => if P m.1 then m.2 else 0).sum = (l.map fun m => if P m.1 then m.2 else 0).sum := by
  have h1 := h.2 fun x => if P x then 1 else 0
  simpa only [ite_mul, one_mul, zero_mul] using h1

theorem cons (h : SimL l l') (m : ℝ × ℝ) : SimL (m :: l) (m :: l') :=
  ⟨by simp only [List.map_cons, h.1], fun f => by simp only [List.map_cons, List.sum_cons, h.2 f]⟩

/-- The same total weight at `0` in two entries. -/
theorem two (l : Marks) {a b a' b' : ℝ} (h : a + b = a' + b') : SimL ((0, a) :: (0, b) :: l) ((0, a') :: (0, b') :: l) :=
  ⟨rfl, fun f => by
    simp only [List.map_cons, List.sum_cons]
    have : f 0 * a + f 0 * b = f 0 * a' + f 0 * b' := by rw [← mul_add, ← mul_add, h]
    linarith⟩

theorem mem (h : SimL l l') (x : ℝ) : (∃ b, (x, b) ∈ l') ↔ ∃ b, (x, b) ∈ l := by
  have h1 : x ∈ l'.map Prod.fst ↔ x ∈ l.map Prod.fst := by rw [h.1]
  simpa using h1

theorem ofFn_eq (l : Marks) (φ : ℕ → ℝ) (g : ℝ → ℝ) (h : ∀ i (hi : i < l.length), φ i = g l[i].1) :
    (List.ofFn fun i : Fin l.length => (φ i, (l.get i).2)) = l.map fun m => (g m.1, m.2) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have h3 : i < l.length := by simpa using h2
  simp [h i h3]

/-- New positions which depend on the old ones only. -/
theorem move (h : SimL l l') {φ : ℕ → ℝ} (hφ : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i].1 = l[j].1 → φ i = φ j) :
    SimL (List.ofFn fun i : Fin l.length => (φ i, (l.get i).2)) (List.ofFn fun i : Fin l'.length => (φ i, (l'.get i).2)) := by
  classical
  set g : ℝ → ℝ := fun x => if q : ∃ i, ∃ hi : i < l.length, l[i].1 = x then φ q.choose else 0 with hg
  have e : ∀ i (hi : i < l.length), φ i = g l[i].1 := fun i hi => by
    have q : ∃ j, ∃ hj : j < l.length, l[j].1 = l[i].1 := ⟨i, hi, rfl⟩
    rw [hg]
    simp only [dite_eq_left q]
    exact hφ _ _ hi q.choose_spec.1 q.choose_spec.2.symm
  rw [ofFn_eq l φ g e, ofFn_eq l' φ g fun i hi => by rw [h.pos (h.len ▸ hi) hi]; exact e i _]
  refine ⟨?_, fun f => ?_⟩
  · have h1 := congrArg (List.map g) h.1
    simpa [List.map_map, Function.comp_def] using h1
  · have h1 := h.2 (f ∘ g)
    simpa [List.map_map, Function.comp_def] using h1

end SimL

namespace SimW

theorem refl (w : Word) : SimW w w := ⟨.refl _, .refl _⟩

theorem heights (h : SimW w w') (k : ℝ) : w'.heights k = w.heights k := by
  funext x
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  congr 3
  · exact h.1.ite (fun y => x < y)
  · exact h.2.ite (fun y => y ≤ x)

theorem cum (h : SimW w w') (s : Side) (r : ℝ) : w'.cum s r = w.cum s r := by
  rw [N14_1.cum_list', N14_1.cum_list']
  cases s
  · exact h.1.ite (fun y => |y| ≤ r)
  · exact h.2.ite (fun y => |y| ≤ r)

theorem sites (h : SimW w w') (s : Side) : w'.sites s = w.sites s := by
  ext x
  cases s
  · exact h.1.mem x
  · exact h.2.mem x

theorem ordered (h : SimW w w') : w'.ordered ↔ w.ordered := by
  have h1 : ∀ i : Fin w'.left.length, w'.xL i = w.xL (Fin.cast h.1.len i) := fun i => h.1.pos (h.1.len ▸ i.2) i.2
  have h2 : ∀ i : Fin w'.right.length, w'.xR i = w.xR (Fin.cast h.2.len i) := fun i => h.2.pos (h.2.len ▸ i.2) i.2
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨fun i j hij => by
        have := a1 (show Fin.cast h.1.len.symm i ≤ Fin.cast h.1.len.symm j from hij)
        rwa [h1, h1] at this, fun i => by have := a2 (Fin.cast h.1.len.symm i); rwa [h1] at this,
      fun i j hij => by
        have := a3 (show Fin.cast h.2.len.symm i ≤ Fin.cast h.2.len.symm j from hij)
        rwa [h2, h2] at this, fun i => by have := a4 (Fin.cast h.2.len.symm i); rwa [h2] at this⟩
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨fun i j hij => by rw [h1, h1]; exact a1 hij, fun i => by rw [h1]; exact a2 _, fun i j hij => by rw [h2, h2]; exact a3 hij, fun i => by rw [h2]; exact a4 _⟩

theorem ready (h : SimW w w') : w'.ready ↔ w.ready := by
  rw [N42_1Fin.ready_iff, N42_1Fin.ready_iff, h.ordered]
  simp only [h.cum]

theorem root (h : SimW w w') (k y : ℝ) : w'.atNewRoot k y = w.atNewRoot k y := by
  unfold Word.atNewRoot
  rw [h.heights]
  have : w'.breaks = w.breaks := by
    unfold Word.breaks
    rw [List.map_append, List.map_append, h.1.1, h.2.1]
  rw [this]

theorem turn (h : SimW w w') (k δ : ℝ) : SimW (turnW k w δ) (turnW k w' δ) := ⟨h.1.cons _, h.2.cons _⟩

theorem forward (h : SimW w w') (s : Side) : Outward.forward w' s = Outward.forward w s := by unfold Outward.forward; rw [h.cum]

theorem vertex (h : SimW w w') (s : Side) : Outward.lengthToVertex w' s = Outward.lengthToVertex w s := by unfold Outward.lengthToVertex; rw [h.sites]

/-- **Regular strands of the two words with the same driver and trace are equal.** (Copy of `N42_4Fin.stage_eq`.) -/
theorem stage (hw : SimW w w') {a a' : Stage} (h : Reg w a) (h' : Reg w' a') (hs : N8_3Fin.Same a a') (hl : 0 < a.life) : a = a' := by
  obtain ⟨e1, e2, e3⟩ := hs
  have hd : a.toDrive.realDriver = a'.toDrive.realDriver := by unfold Drive.realDriver; rw [e3]
  have key : ∀ s i, (∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.V s i t = a'.V s i t) → a.V s i = a'.V s i := fun s i h1 => by
    have h2 : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → 0 < t → a.V s i t = a'.V s i t := fun t ht ht0 =>
      N42_1Fin.eq_upto (h.fr.2.1 s i) (h'.fr.2.1 s i) h1 ht0 ht
    funext t
    rcases lt_or_ge (t : ℝ≥0∞) a.life with ht | ht
    · exact h1 t ht
    · have hne : a.life ≠ ⊤ := fun h => by rw [h] at ht; exact absurd ht (not_le.2 ENNReal.coe_lt_top)
      rw [(h.fr.2.2.2 t ht).2, (h'.fr.2.2.2 t (e1 ▸ ht)).2, ← e1]
      exact h2 _ (ENNReal.coe_toNNReal hne).le (ENNReal.toNNReal_pos hl.ne' hne)
  have hV : a.V = a'.V := by
    funext s i
    refine key s i fun t ht => ?_
    have ht' : (t : ℝ≥0∞) < a'.life := e1 ▸ ht
    cases s
    · by_cases hi : i < w.left.length
      · have h1 := left_img h.fr.1 h.tr ht ⟨i, hi⟩
        have h2 := left_img h'.fr.1 h'.tr ht' ⟨i, hw.1.len.symm ▸ hi⟩
        rw [show w'.xL ⟨i, hw.1.len.symm ▸ hi⟩ = w.xL ⟨i, hi⟩ from hw.1.pos _ _, ← hd] at h2
        exact h1.trans h2.symm
      · rw [h.fr.2.2.1 .left i (not_lt.1 hi), h'.fr.2.2.1 .left i (by
          show w'.left.length ≤ i; rw [hw.1.len]; exact not_lt.1 hi)]
    · by_cases hi : i < w.right.length
      · have h1 := right_img h.fr.1 h.zero h.tr ht ⟨i, hi⟩
        have h2 := right_img h'.fr.1 h'.zero h'.tr ht' ⟨i, hw.2.len.symm ▸ hi⟩
        rw [show w'.xR ⟨i, hw.2.len.symm ▸ hi⟩ = w.xR ⟨i, hi⟩ from hw.2.pos _ _, ← hd] at h2
        exact h1.trans h2.symm
      · rw [h.fr.2.2.1 .right i (not_lt.1 hi), h'.fr.2.2.1 .right i (by
          show w'.right.length ≤ i; rw [hw.2.len]; exact not_lt.1 hi)]
  obtain ⟨⟨W, V, L⟩, η⟩ := a
  obtain ⟨⟨W', V', L'⟩, η'⟩ := a'
  simp only at e1 e2 e3 hV
  subst e1 e2 e3 hV
  rfl

/-- **A cut keeps the relation.** -/
theorem reword (h : SimW w w') {a : Stage} (hr : Reg w a) (hl : 0 < a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) : SimW (a.reword w t) (a.reword w' t) := by
  have hV : 0 < t → ∀ (i j : ℕ) (s : Side), (∀ r : ℝ≥0, (r : ℝ≥0∞) < a.life → a.V s i r = a.V s j r) → a.V s i t = a.V s j t := fun ht0 i j s h1 =>
    N42_1Fin.eq_upto (hr.fr.2.1 s i) (hr.fr.2.1 s j) h1 ht0 ht
  have h0 := N42_1Fin.reword_zero hr hl
  refine ⟨h.1.move (φ := fun i => a.V .left i t - a.W t) fun i j hi hj e => ?_, h.2.move (φ := fun i => a.V .right i t - a.W t) fun i j hi hj e => ?_⟩
  · rcases eq_or_ne t 0 with rfl | ht0
    · have hx : ∀ (j : ℕ) (hj : j < w.left.length), a.V .left j 0 - a.W 0 = (w.left[j]).1 := fun j hj => by
        have h2 := congrArg (fun w : Word => (w.left[j]?).map Prod.fst) h0
        simp only [Stage.reword, List.getElem?_ofFn, hj, dite_true, List.getElem?_eq_getElem hj, Option.map_some, Option.some_inj] at h2
        exact h2
      rw [hx i hi, hx j hj, e]
    · rw [hV (pos_iff_ne_zero.2 ht0) i j .left fun r hr' => ?_]
      have e1 := left_img hr.fr.1 hr.tr hr' ⟨i, hi⟩
      have e2 := left_img hr.fr.1 hr.tr hr' ⟨j, hj⟩
      rw [show w.xL ⟨i, hi⟩ = w.xL ⟨j, hj⟩ from e, ← e2] at e1
      exact e1
  · rcases eq_or_ne t 0 with rfl | ht0
    · have hx : ∀ (j : ℕ) (hj : j < w.right.length), a.V .right j 0 - a.W 0 = (w.right[j]).1 := fun j hj => by
        have h2 := congrArg (fun w : Word => (w.right[j]?).map Prod.fst) h0
        simp only [Stage.reword, List.getElem?_ofFn, hj, dite_true, List.getElem?_eq_getElem hj, Option.map_some, Option.some_inj] at h2
        exact h2
      rw [hx i hi, hx j hj, e]
    · rw [hV (pos_iff_ne_zero.2 ht0) i j .right fun r hr' => ?_]
      have e1 := right_img hr.fr.1 hr.zero hr.tr hr' ⟨i, hi⟩
      have e2 := right_img hr.fr.1 hr.zero hr.tr hr' ⟨j, hj⟩
      rw [show w.xR ⟨i, hi⟩ = w.xR ⟨j, hj⟩ from e, ← e2] at e1
      exact e1

end SimW

end IGBlueprint.Lib.N72_8Fin.Dck
