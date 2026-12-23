import IGBlueprint.Lib.N61_2FinWrs
import IGBlueprint.Lib.N61_3FinKer

/-!
# Node 61.3: a chordal word for a word on the circle and a pole

`wordPair`: a word `b` of a class with all gaps in `(0, 2π)` and a pole at the gap `g`, which is not the gap of a mark, come from a chordal
word `w` and the target `up g`: without three marks of weight zero the circular word is the turned word `b`. The proof is the one of
`N61_2Fin.wordStep`; here the embedding of the marks is kept.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_3 (circular35 circ_ordered)
open IGBlueprint.Lib.N35_2Fin (Cls)
open IGBlueprint.Lib.N61_2Fin
open IGBlueprint.Lib.N40_2Rep (tw)

variable {K g : ℝ} {b : CircleWord}

/-- The words of the rest of the path: no offsets, no mark at the driver, all sums above `-2`. -/
structure Wd (K : ℝ) (b : CircleWord) : Prop where
  off : ∀ i, b.offset i = 0
  gap : ∀ i, b.gap i ∈ Ioo 0 (2 * π)
  tot : b.total = K - 6
  cls : ∃ ε, 0 < ε ∧ Cls b ε b

/-- The target in the half-plane when the pole is at the gap `g`. -/
def up (g : ℝ) : ℂ := cis (π - g / 2)

theorem up_mem (hg : g ∈ Ioo 0 (2 * π)) : up g ∈ H :=
  (N36_2Fin.Rad.cis_half (α := π - g / 2) ⟨by linarith [hg.2], by linarith [hg.1]⟩).1

theorem up_arg (hg : g ∈ Ioo 0 (2 * π)) : (up g).arg = π - g / 2 :=
  (N36_2Fin.Rad.cis_half (α := π - g / 2) ⟨by linarith [hg.2], by linarith [hg.1]⟩).2

/-- The turn which puts the pole at `2π`. -/
def spin (b : CircleWord) (g : ℝ) : ℝ := 2 * π - g - b.w

/-- `b` is `a` without some marks of weight zero. -/
def Dr (a b : CircleWord) : Prop := ∃ e : b.Idx → a.Idx, Drop e

/-- One mark of weight zero is left out. -/
theorem drop_one (w v : ℝ) (l₁ l₂ : List (ℝ × ℝ × ℤ)) : Dr ⟨w, l₁ ++ (v, 0, 0) :: l₂⟩ ⟨w, l₁ ++ l₂⟩ := by
  have hlen : (l₁ ++ (v, (0 : ℝ), (0 : ℤ)) :: l₂).length = (l₁ ++ l₂).length + 1 := by simp; omega
  let e : (⟨w, l₁ ++ l₂⟩ : CircleWord).Idx → (⟨w, l₁ ++ (v, 0, 0) :: l₂⟩ : CircleWord).Idx := fun i =>
    ⟨if i.val < l₁.length then i.val else i.val + 1, by
      have := i.2
      show _ < (l₁ ++ (v, (0 : ℝ), (0 : ℤ)) :: l₂).length
      rw [hlen]; split_ifs <;> simp only [] at * <;> omega⟩
  refine ⟨e, fun i j hij => ?_, rfl, fun i => ?_, fun j hj => ?_⟩
  · show (if i.val < l₁.length then i.val else i.val + 1) < if j.val < l₁.length then j.val else j.val + 1
    have : i.val < j.val := hij
    split_ifs <;> omega
  · show (l₁ ++ l₂)[i.val] = (l₁ ++ (v, (0 : ℝ), (0 : ℤ)) :: l₂)[if i.val < l₁.length then i.val else i.val + 1]'_
    by_cases h1 : i.val < l₁.length
    · simp only [h1, ite_true]
      rw [List.getElem_append_left h1, List.getElem_append_left h1]
    · simp only [h1, ite_false]
      rw [List.getElem_append_right (not_lt.1 h1), List.getElem_append_right (by omega)]
      simp only [show i.val + 1 - l₁.length = (i.val - l₁.length) + 1 by omega, List.getElem_cons_succ]
  · have hj' : j.val = l₁.length := by
      by_contra hn
      refine hj ?_
      have h2 : j.val < (l₁ ++ l₂).length + 1 := by rw [← hlen]; exact j.2
      rcases lt_or_gt_of_ne hn with h1 | h1
      · exact ⟨⟨j.val, by show _ < (l₁ ++ l₂).length; simp; omega⟩, Fin.ext (by show (if j.val < l₁.length then _ else _) = _; rw [ite_eq_left h1])⟩
      · exact ⟨⟨j.val - 1, by show _ < (l₁ ++ l₂).length; omega⟩, Fin.ext (by
          show (if j.val - 1 < l₁.length then _ else _) = _; rw [ite_eq_right (by omega)]; show j.val - 1 + 1 = _; omega)⟩
    show ((l₁ ++ (v, (0 : ℝ), (0 : ℤ)) :: l₂)[j.val]'_).2.1 = 0
    simp [hj']

theorem Dr.comp {a b c : CircleWord} (h1 : Dr a b) (h2 : Dr b c) : Dr a c := by
  obtain ⟨e, h⟩ := h1
  obtain ⟨f, h'⟩ := h2
  refine ⟨e ∘ f, h.mono.comp h'.mono, h'.w.trans h.w, fun i => (h'.data i).trans (h.data _), fun j hj => ?_⟩
  by_cases hr : j ∈ range e
  · obtain ⟨k, rfl⟩ := hr
    rw [← h.ρ]
    exact h'.zero k fun ⟨i, hi⟩ => hj ⟨i, by rw [← hi]; rfl⟩
  · exact h.zero j hr

/-- **A word in the half-plane for a word on the circle and a pole.** -/
theorem wordPair (hK : narrow K) (hb : Wd K b) (hg : g ∈ Ioo 0 (2 * π)) (hne : ∀ i, b.gap i ≠ g) :
    ∃ w : Word, w.branching K ∧
      ((∀ i, ∃ k, g < b.gap k ∧ w.xL i = pos (up g) (b.gap k - g)) ∧ ∀ i, ∃ k, b.gap k < g ∧ w.xR i = pos (up g) (b.gap k + 2 * π - g)) ∧
      Dr (w.circular K (up g)) (tw (spin b g) b) ∧
      ∃ j : (w.circular K (up g)).Idx, (w.circular K (up g)).v j = 2 * π := by
  obtain ⟨h0, hi, ht, ε, hε, hb'⟩ := hb
  have hpi := Real.pi_pos
  have hK4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have huH := up_mem hg
  have harg : 2 * (up g).arg = fullTurn - g := by rw [up_arg hg]; unfold fullTurn; ring
  have hgap : ∀ i, b.gap i = (b.data.get i).1 - b.w := fun i => by
    have : b.gap i = b.v i - b.w := by unfold CircleWord.gap; rw [h0]; ring
    rw [this]; rfl
  have hmem : ∀ d ∈ b.data, ∃ i : b.Idx, b.data.get i = d := fun d hd => List.mem_iff_get.1 hd
  have hpw : b.data.Pairwise fun x y => x.1 - b.w ≤ y.1 - b.w :=
    List.pairwise_iff_get.2 fun i j hij => by rw [← hgap, ← hgap]; exact hb'.ord.1 hij.le
  have hio : ∀ d ∈ b.data, d.1 - b.w ∈ Ioo 0 fullTurn := fun d hd => by
    obtain ⟨i, rfl⟩ := hmem d hd; rw [← hgap]; exact hi i
  have hnn : ∀ d ∈ b.data, d.1 - b.w ≠ g := fun d hd => by
    obtain ⟨i, rfl⟩ := hmem d hd; rw [← hgap]; exact hne i
  have hz : ∀ d ∈ b.data, d.2.2 = 0 := fun d hd => by
    obtain ⟨i, rfl⟩ := hmem d hd
    have h1 : 2 * π * ((b.data.get i).2.2 : ℝ) = 0 := h0 i
    have h2 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    exact_mod_cast h2
  obtain ⟨R, L, hRL, hR, hL⟩ := split_at b.w g b.data hpw hnn
  set u := up g
  set c := spin b g with hc
  have hcu : c = 2 * u.arg - b.w := by rw [harg, hc]; unfold spin fullTurn; ring
  have h : Two u g b.w c R L := by
    refine ⟨huH, harg, hg, hcu, fun d hd => ⟨(hio d ?_).1, hR d hd⟩, fun d hd => ⟨hL d hd, (hio d ?_).2⟩, hRL ▸ hpw, hRL ▸ hz⟩
    · rw [hRL]; exact List.mem_append_left _ hd
    · rw [hRL]; exact List.mem_append_right _ hd
  have hlow : ∀ x, -2 + ε ≤ cw b.w b.data fun y => y ≤ x := fun x => by
    rw [← sum_cw h0]; exact hb'.low x
  have hhigh : ∀ x, -2 + ε ≤ cw b.w b.data fun y => x ≤ y := fun x => by
    rw [← sum_cw h0]; exact hb'.high x
  have htot : (b.data.map fun d => d.2.1).sum = K - 6 := by
    rw [← ht]
    exact (Fin.sum_univ_fun_getElem b.data (fun d : ℝ × ℝ × ℤ => d.2.1)).symm
  have hbal : (wordOf u c R L).balance K = 0 := by
    have h1 := word_total (wordOf u c R L)
    have h2 : ((wordOf u c R L).left.map Prod.snd).sum = (L.map fun d => d.2.1).sum := by
      show (((L.map fun d => (pos u (d.1 + c - fullTurn), d.2.1)).reverse).map Prod.snd).sum = _
      rw [List.map_reverse, List.sum_reverse, List.map_map]; rfl
    have h3 : ((wordOf u c R L).right.map Prod.snd).sum = (R.map fun d => d.2.1).sum := by
      show ((R.map fun d => (pos u (d.1 + c), d.2.1)).map Prod.snd).sum = _
      rw [List.map_map]; rfl
    rw [hRL, List.map_append, List.sum_append] at htot
    unfold Word.balance
    linarith
  have hbr : (wordOf u c R L).branching K := by
    have up1 : ∀ X, cw b.w b.data (fun y => y ≤ X) < K - 4 := fun X => by
      obtain ⟨X', h1, h2⟩ := above (fun d => d.1 - b.w) X b.data
      have h3 := cw_not b.w b.data fun y => y ≤ X
      have h4 : cw b.w b.data (fun y => ¬ y ≤ X) = cw b.w b.data fun y => X' ≤ y :=
        cw_congr fun d hd => ⟨fun h => h2 d hd (not_le.1 h), fun h => not_le.2 (h1.trans_le h)⟩
      rw [htot, h4] at h3
      linarith [hhigh X']
    have up2 : ∀ X, cw b.w b.data (fun y => X ≤ y) < K - 4 := fun X => by
      obtain ⟨X', h1, h2⟩ := above (fun d => -(d.1 - b.w)) (-X) b.data
      have h3 := cw_not b.w b.data fun y => X ≤ y
      have h4 : cw b.w b.data (fun y => ¬ X ≤ y) = cw b.w b.data fun y => y ≤ -X' :=
        cw_congr fun d hd => ⟨fun h => by have := h2 d hd (by linarith [not_le.1 h]); linarith, fun h => not_le.2 (by linarith)⟩
      rw [htot, h4] at h3
      linarith [hlow (-X')]
    refine ⟨⟨h.ordered, fun s r _ => ?_⟩, fun s r _ => ?_⟩
    · cases s with
      | left => rw [h.cum_left, ← hRL]; linarith [hhigh (ang u (-r) + g)]
      | right => rw [h.cum_right, ← hRL]; linarith [hlow (ang u r - 2 * u.arg)]
    · cases s with
      | left => rw [h.cum_left, ← hRL]; exact up2 _
      | right => rw [h.cum_right, ← hRL]; exact up1 _
  refine ⟨wordOf u c R L, hbr, ⟨fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
  · have hm : (wordOf u c R L).left.get i ∈ (wordOf u c R L).left := List.get_mem _ _
    obtain ⟨d, hd, he⟩ := List.mem_map.1 (List.mem_reverse.1 hm)
    obtain ⟨k, rfl⟩ := hmem d (by rw [hRL]; exact List.mem_append_right _ hd)
    refine ⟨k, by rw [hgap]; exact hL _ hd, ?_⟩
    unfold Word.xL
    rw [← he]
    show pos u _ = _
    congr 1; rw [hgap, hc]; unfold spin fullTurn; ring
  · have hm : (wordOf u c R L).right.get i ∈ (wordOf u c R L).right := List.get_mem _ _
    obtain ⟨d, hd, he⟩ := List.mem_map.1 hm
    obtain ⟨k, rfl⟩ := hmem d (by rw [hRL]; exact List.mem_append_left _ hd)
    refine ⟨k, by rw [hgap]; exact hR _ hd, ?_⟩
    unfold Word.xR
    rw [← he]
    show pos u _ = _
    congr 1; rw [hgap, hc]; unfold spin; ring
  · rw [h.data hbal]
    have k1 := drop_one (2 * u.arg) (2 * u.arg) [] ((R.map fun d => (d.1 + c, d.2)) ++ (fullTurn, 0, 0) ::
      ((L.map fun d => (d.1 + c, d.2)) ++ (2 * u.arg + fullTurn, 0, 0) :: []))
    have k2 := drop_one (2 * u.arg) fullTurn (R.map fun d => (d.1 + c, d.2)) ((L.map fun d => (d.1 + c, d.2)) ++ (2 * u.arg + fullTurn, 0, 0) :: [])
    have k3 := drop_one (2 * u.arg) (2 * u.arg + fullTurn) ((R.map fun d => (d.1 + c, d.2)) ++ L.map fun d => (d.1 + c, d.2)) []
    have e4 : tw c b = ⟨2 * u.arg, ((R.map fun d => (d.1 + c, d.2)) ++ L.map fun d => (d.1 + c, d.2)) ++ []⟩ := by
      unfold N40_2Rep.tw; rw [hcu, hRL]; simp
    rw [List.append_assoc] at k3
    rw [e4]
    exact k1.comp (k2.comp k3)
  · have hv : (fullTurn, (0 : ℝ), (0 : ℤ)) ∈ ((wordOf u c R L).circular K u).data := by rw [h.data hbal]; simp
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hv
    exact ⟨j, by unfold CircleWord.v; rw [hj]; rfl⟩

end IGBlueprint.Lib.N61_3Fin
