import IGBlueprint.Lib.N42_4FinDefs
import IGBlueprint.Lib.N42_1FinFine
import IGBlueprint.Lib.N42_1FinFit
import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Lib.N8_3FinFini

/-!
# Node 42.4: words which differ by a constant in the last two labels

The run in a gap reads the field `g` with the angles in `(π/2, 3π/2)`; the run of node 42.2 reads `g + π χ` with the angles lowered
by `π`. The words of the two runs have the same positions, and the weights differ by `c` and `-c` in the last two labels, which stay
at one position (`LR`). Hence the heights are the same (`LW.heights`), and the relation is kept by a cut (`LW.reword`).
`stage_eq`: regular strands of two such words with the same driver and trace are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW Reg left_img right_img)

/-- The difference of the weights at the index `i` of a list of length `L`. -/
def dw (c : ℝ) (L i : ℕ) : ℝ := (if i + 2 = L then c else 0) - (if i + 1 = L then c else 0)

/-- The list with the changed weights. -/
def Gm (c : ℝ) (l : Marks) : Marks := l.mapIdx fun i m => (m.1, m.2 + dw c l.length i)

/-- The last two labels are at one position. -/
def Tie (l : Marks) : Prop := ∃ (p : Marks) (x α β : ℝ), l = p ++ [(x, α), (x, β)]

variable {c : ℝ} {l : Marks}

theorem gm_len : (Gm c l).length = l.length := List.length_mapIdx

theorem gm_get {i : ℕ} (hi : i < l.length) : (Gm c l)[i]'(by rwa [gm_len]) = (l[i].1, l[i].2 + dw c l.length i) := by
  unfold Gm; rw [List.getElem_mapIdx]

theorem gm_tie (p : Marks) (x α β : ℝ) : Gm c (p ++ [(x, α), (x, β)]) = p ++ [(x, α + c), (x, β - c)] := by
  refine List.ext_getElem (by simp [gm_len]) fun i h1 h2 => ?_
  have h3 : i < (p ++ [(x, α), (x, β)]).length := by rwa [gm_len] at h1
  rw [gm_get h3]
  have hL : (p ++ [(x, α), (x, β)]).length = p.length + 2 := by simp
  rw [hL] at h3 ⊢
  unfold dw
  rcases lt_trichotomy i p.length with h | h | h
  · rw [List.getElem_append_left h, List.getElem_append_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · subst h
    simp
  · obtain rfl : i = p.length + 1 := by omega
    simp [sub_eq_add_neg]

theorem Tie.cons (h : Tie l) (m : ℝ × ℝ) : Tie (m :: l) ∧ Gm c (m :: l) = m :: Gm c l := by
  obtain ⟨p, x, α, β, rfl⟩ := h
  refine ⟨⟨m :: p, x, α, β, rfl⟩, ?_⟩
  rw [← List.cons_append, gm_tie, gm_tie]; rfl

/-- Sums that are linear in the weights do not see the change. -/
theorem Tie.sum (h : Tie l) (f : ℝ → ℝ) : ((Gm c l).map fun m => f m.1 * m.2).sum = (l.map fun m => f m.1 * m.2).sum := by
  obtain ⟨p, x, α, β, rfl⟩ := h
  rw [gm_tie]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem Tie.sum_ite (h : Tie l) (P : ℝ → Prop) [DecidablePred P] :
    ((Gm c l).map fun m => if P m.1 then m.2 else 0).sum = (l.map fun m => if P m.1 then m.2 else 0).sum := by
  have h1 := h.sum (c := c) fun x => if P x then 1 else 0
  simpa only [ite_mul, one_mul, zero_mul] using h1

/-- The last two entries of a tie. -/
theorem Tie.of_get (h2 : 2 ≤ l.length) (h : (l[l.length - 2]'(by omega)).1 = (l[l.length - 1]'(by omega)).1) : Tie l := by
  refine ⟨l.take (l.length - 2), (l[l.length - 2]'(by omega)).1, (l[l.length - 2]'(by omega)).2, (l[l.length - 1]'(by omega)).2, ?_⟩
  refine List.ext_getElem (by simp; omega) fun i h1 h3 => ?_
  by_cases hi : i < l.length - 2
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [List.getElem_append_right (by simp; omega)]
    have hl : (l.take (l.length - 2)).length = l.length - 2 := by simp
    simp only [hl]
    obtain rfl | rfl : i = l.length - 2 ∨ i = l.length - 1 := by omega
    · simp
    · have e : l.length - 1 - (l.length - 2) = 1 := by omega
      simp only [e, List.getElem_cons_succ, List.getElem_cons_zero]
      exact Prod.ext h.symm rfl

theorem Tie.get (h : Tie l) : ∃ h2 : 2 ≤ l.length, (l[l.length - 2]'(by omega)).1 = (l[l.length - 1]'(by omega)).1 := by
  obtain ⟨p, x, α, β, rfl⟩ := h
  refine ⟨by simp, ?_⟩
  simp

/-! ### Words -/

/-- The word with the changed weights, with opposite signs at the two sides. -/
def Gw (c : ℝ) (w : Word) : Word := ⟨Gm c w.left, Gm (-c) w.right⟩

/-- The last two labels of each side are at one position. -/
def TieW (w : Word) : Prop := Tie w.left ∧ Tie w.right

variable {w : Word} {k : ℝ}

theorem TieW.heights (h : TieW w) (k : ℝ) : (Gw c w).heights k = w.heights k := by
  funext x
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  congr 3
  · exact h.1.sum_ite (fun y => x < y)
  · exact h.2.sum_ite (fun y => y ≤ x)

theorem TieW.cum (h : TieW w) (s : Side) (r : ℝ) : (Gw c w).cum s r = w.cum s r := by
  rw [N14_1.cum_list', N14_1.cum_list']
  cases s
  · exact h.1.sum_ite (fun y => |y| ≤ r)
  · exact h.2.sum_ite (fun y => |y| ≤ r)

theorem gw_xL (i : Fin w.left.length) : (Gw c w).xL (Fin.cast gm_len.symm i) = w.xL i := by
  show ((Gm c w.left)[(i : ℕ)]'(by rw [gm_len]; exact i.2)).1 = (w.left[(i : ℕ)]).1
  rw [gm_get i.2]

theorem gw_xR (i : Fin w.right.length) : (Gw c w).xR (Fin.cast gm_len.symm i) = w.xR i := by
  show ((Gm (-c) w.right)[(i : ℕ)]'(by rw [gm_len]; exact i.2)).1 = (w.right[(i : ℕ)]).1
  rw [gm_get i.2]

theorem gw_ordered : (Gw c w).ordered ↔ w.ordered := by
  have h1 : ∀ i : Fin (Gw c w).left.length, (Gw c w).xL i = w.xL (Fin.cast gm_len i) := fun i => gw_xL (Fin.cast gm_len i)
  have h2 : ∀ i : Fin (Gw c w).right.length, (Gw c w).xR i = w.xR (Fin.cast gm_len i) := fun i => gw_xR (Fin.cast gm_len i)
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨fun i j hij => by
        exact (gw_xL (c := c) j).symm.le.trans ((a1 (show Fin.cast gm_len.symm i ≤ Fin.cast gm_len.symm j from hij)).trans
          (gw_xL (c := c) i).le), fun i => by rw [← gw_xL (c := c)]; exact a2 _,
      fun i j hij => by
        exact (gw_xR (c := c) i).symm.le.trans ((a3 (show Fin.cast gm_len.symm i ≤ Fin.cast gm_len.symm j from hij)).trans
          (gw_xR (c := c) j).le), fun i => by rw [← gw_xR (c := c)]; exact a4 _⟩
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨fun i j hij => by rw [h1, h1]; exact a1 hij, fun i => by rw [h1]; exact a2 _,
      fun i j hij => by rw [h2, h2]; exact a3 hij, fun i => by rw [h2]; exact a4 _⟩

theorem TieW.ready (h : TieW w) : (Gw c w).ready ↔ w.ready := by
  rw [N42_1Fin.ready_iff, N42_1Fin.ready_iff, gw_ordered]
  simp only [h.cum]

theorem TieW.turn (h : TieW w) (k δ : ℝ) : TieW (turnW k w δ) ∧ Gw c (turnW k w δ) = turnW k (Gw c w) δ :=
  ⟨⟨(h.1.cons (c := c) _).1, (h.2.cons (c := c) _).1⟩, by
    unfold Gw turnW
    rw [(h.1.cons _).2, (h.2.cons _).2]⟩

/-! ### Strands -/

/-- **Regular strands of the two words with the same driver and trace are equal.** -/
theorem stage_eq {a a' : Stage} (h : Reg w a) (h' : Reg (Gw c w) a') (hs : N8_3Fin.Same a a') (hl : 0 < a.life) : a = a' := by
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
        have h2 := left_img h'.fr.1 h'.tr ht' (Fin.cast gm_len.symm ⟨i, hi⟩)
        rw [gw_xL, ← hd] at h2
        exact h1.trans h2.symm
      · rw [h.fr.2.2.1 .left i (not_lt.1 hi), h'.fr.2.2.1 .left i (by
          show (Gm c w.left).length ≤ i; rw [gm_len]; exact not_lt.1 hi)]
    · by_cases hi : i < w.right.length
      · have h1 := right_img h.fr.1 h.zero h.tr ht ⟨i, hi⟩
        have h2 := right_img h'.fr.1 h'.zero h'.tr ht' (Fin.cast gm_len.symm ⟨i, hi⟩)
        rw [gw_xR, ← hd] at h2
        exact h1.trans h2.symm
      · rw [h.fr.2.2.1 .right i (not_lt.1 hi), h'.fr.2.2.1 .right i (by
          show (Gm (-c) w.right).length ≤ i; rw [gm_len]; exact not_lt.1 hi)]
  obtain ⟨⟨W, V, L⟩, η⟩ := a
  obtain ⟨⟨W', V', L'⟩, η'⟩ := a'
  simp only at e1 e2 e3 hV
  subst e1 e2 e3 hV
  rfl

/-- **A cut keeps the relation.** -/
theorem TieW.reword (h : TieW w) {a : Stage} (hr : Reg w a) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    TieW (a.reword w t) ∧ a.reword (Gw c w) t = Gw c (a.reword w t) := by
  have hV : ∀ (i j : ℕ) (s : Side), (∀ r : ℝ≥0, (r : ℝ≥0∞) < a.life → a.V s i r = a.V s j r) → a.V s i t = a.V s j t := fun i j s h1 =>
    N42_1Fin.eq_upto (hr.fr.2.1 s i) (hr.fr.2.1 s j) h1 ht0 ht
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨h2, h3⟩ := h.1.get
    have hL : (a.reword w t).left.length = w.left.length := List.length_ofFn
    refine Tie.of_get (by rw [hL]; exact h2) ?_
    simp only [Stage.reword, List.length_ofFn, List.getElem_ofFn]
    congr 1
    refine hV _ _ .left fun r hr' => ?_
    have e1 := left_img hr.fr.1 hr.tr hr' ⟨w.left.length - 2, by omega⟩
    have e2 := left_img hr.fr.1 hr.tr hr' ⟨w.left.length - 1, by omega⟩
    have e3 : w.xL ⟨w.left.length - 2, by omega⟩ = w.xL ⟨w.left.length - 1, by omega⟩ := h3
    rw [e3, ← e2] at e1
    exact e1
  · obtain ⟨h2, h3⟩ := h.2.get
    have hL : (a.reword w t).right.length = w.right.length := List.length_ofFn
    refine Tie.of_get (by rw [hL]; exact h2) ?_
    simp only [Stage.reword, List.length_ofFn, List.getElem_ofFn]
    congr 1
    refine hV _ _ .right fun r hr' => ?_
    have e1 := right_img hr.fr.1 hr.zero hr.tr hr' ⟨w.right.length - 2, by omega⟩
    have e2 := right_img hr.fr.1 hr.zero hr.tr hr' ⟨w.right.length - 1, by omega⟩
    have e3 : w.xR ⟨w.right.length - 2, by omega⟩ = w.xR ⟨w.right.length - 1, by omega⟩ := h3
    rw [e3, ← e2] at e1
    exact e1
  · have aux : ∀ (c : ℝ) (l : Marks) (φ : ℕ → ℝ), (List.ofFn fun i : Fin (Gm c l).length => (φ i, ((Gm c l).get i).2)) =
        Gm c (List.ofFn fun i : Fin l.length => (φ i, (l.get i).2)) := fun c l φ => by
      refine List.ext_getElem (by simp [gm_len]) fun i h1 h2 => ?_
      have h3 : i < l.length := by simpa [gm_len] using h1
      rw [gm_get (by simpa using h3), List.getElem_ofFn, List.getElem_ofFn]
      refine Prod.ext rfl ?_
      show ((Gm c l)[i]'(by rwa [gm_len])).2 = l[i].2 + dw c (List.ofFn fun i : Fin l.length => (φ i, (l.get i).2)).length i
      rw [gm_get h3, List.length_ofFn]
    show Word.mk _ _ = Word.mk _ _
    congr 1
    · exact aux c w.left fun i => a.V .left i t - a.W t
    · exact aux (-c) w.right fun i => a.V .right i t - a.W t

end IGBlueprint.Lib.N42_4Fin
