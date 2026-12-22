import IGBlueprint.Lib.N61_2FinWrd

/-!
# Node 61.2: `WordStep`
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_3 (circular35 circ_ordered)

theorem word_total (w : Word) : w.total .left + w.total .right = (w.left.map Prod.snd).sum + (w.right.map Prod.snd).sum := by
  rw [N7_1H.total_eq, N7_1H.total_eq]; rfl

theorem not_killed {a : CircleWord} (h : a.legal) : ¬ a.killed := by
  have hpi := Real.pi_pos
  have h0 := (h.2 0 ⟨le_rfl, by unfold fullTurn; linarith⟩).1
  have h1 := (h.2 fullTurn ⟨by unfold fullTurn; linarith, le_rfl⟩).2
  rintro (hk | hk)
  · refine absurd h0 (not_lt.2 ((le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans hk))
    exact N35_3.ite_iff ⟨fun h2 => le_antisymm h2 (h.1.2 i).1, le_of_eq⟩ _ _
  · refine absurd h1 (not_lt.2 ((le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans hk))
    exact N35_3.ite_iff ⟨fun h2 => le_antisymm (h.1.2 i).2 h2, fun h2 => ge_of_eq h2⟩ _ _

/-- **`WordStep`.** -/
theorem wordStep : WordStep := by
  intro K ε a b g hK hε hb ht h0 hi hg hne
  have hpi := Real.pi_pos
  have hK4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have hgm := hg
  unfold fullTurn at hgm
  obtain ⟨u, huH, harg⟩ : ∃ u : ℂ, u ∈ H ∧ 2 * u.arg = fullTurn - g := by
    have hga : π - g / 2 ∈ Ioo 0 π := ⟨by linarith [hgm.2], by linarith [hgm.1]⟩
    refine ⟨cis (π - g / 2), ?_, ?_⟩
    · show 0 < (cis (π - g / 2)).im
      have : (cis (π - g / 2)).im = Real.sin (π - g / 2) := by unfold cis; rw [Complex.exp_ofReal_mul_I_im]
      rw [this]; exact Real.sin_pos_of_pos_of_lt_pi hga.1 hga.2
    · rw [show cis (π - g / 2) = Complex.cos ((π - g / 2 : ℝ) : ℂ) + Complex.sin ((π - g / 2 : ℝ) : ℂ) * Complex.I from Complex.exp_mul_I _,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [hga.1], hga.2.le⟩]
      unfold fullTurn; ring
  have hgap : ∀ i, b.gap i = (b.data.get i).1 - b.w := fun i => by
    have : b.gap i = b.v i - b.w := by unfold CircleWord.gap; rw [h0]; ring
    rw [this]; rfl
  have hmem : ∀ d ∈ b.data, ∃ i : b.Idx, b.data.get i = d := fun d hd => List.mem_iff_get.1 hd
  have hpw : b.data.Pairwise fun x y => x.1 - b.w ≤ y.1 - b.w :=
    List.pairwise_iff_get.2 fun i j hij => by rw [← hgap, ← hgap]; exact hb.ord.1 hij.le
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
  set c := 2 * u.arg - b.w with hc
  have h : Two u g b.w c R L := by
    refine ⟨huH, harg, hg, rfl, fun d hd => ⟨(hio d ?_).1, hR d hd⟩, fun d hd => ⟨hL d hd, (hio d ?_).2⟩, hRL ▸ hpw, hRL ▸ hz⟩
    · rw [hRL]; exact List.mem_append_left _ hd
    · rw [hRL]; exact List.mem_append_right _ hd
  -- sums
  have hlow : ∀ x, -2 + ε ≤ cw b.w b.data fun y => y ≤ x := fun x => by
    rw [← sum_cw h0]; exact hb.low x
  have hhigh : ∀ x, -2 + ε ≤ cw b.w b.data fun y => x ≤ y := fun x => by
    rw [← sum_cw h0]; exact hb.high x
  have htot : (b.data.map fun d => d.2.1).sum = K - 6 := by
    rw [← ht, ← hb.sib.total_eq]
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
  refine ⟨wordOf u c R L, u, hbr, huH, harg, fun x hx hx0 => ?_, ?_⟩
  · obtain ⟨d, hd, he⟩ := h.marks hx hx0
    rw [← hRL] at hd
    obtain ⟨i, rfl⟩ := hmem d hd
    exact ⟨i, he⟩
  · have ho := circ_ordered hbr.1.1 K huH
    have hk := not_killed (circular35 K _ hK4 hbr u huH).1
    rw [h.data hbal] at ho hk ⊢
    obtain ⟨o1, k1, l1⟩ := law_one (μ := 0) hK0 ho hk
    obtain ⟨o2, k2, l2⟩ := law_one (μ := 0) (l₁ := [] ++ R.map fun d => (d.1 + c, d.2)) hK0 (by rw [List.append_assoc]; exact o1) (by rw [List.append_assoc]; exact k1)
    rw [List.append_assoc] at l2
    have e3 : ([] ++ R.map fun d => (d.1 + c, d.2)) ++ ((L.map fun d => (d.1 + c, d.2)) ++ (2 * u.arg + fullTurn, 0, 0) :: []) =
      (R.map (fun d => (d.1 + c, d.2)) ++ L.map fun d => (d.1 + c, d.2)) ++ (2 * u.arg + fullTurn, (0 : ℝ), (0 : ℤ)) :: [] := by simp
    rw [e3] at o2 k2 l2
    obtain ⟨-, -, l3⟩ := law_one (μ := 0) hK0 o2 k2
    rw [l1, l2, l3, List.append_nil, ← List.map_append, ← hRL]
    have e4 : (⟨2 * u.arg, b.data.map fun d => (d.1 + c, d.2)⟩ : CircleWord) = N40_2Rep.tw c b := by
      unfold N40_2Rep.tw; rw [hc]; congr 1; ring
    rw [e4, N40_2Rep.radial_tw hK0 hb.ord, Measure.map_map measurable_drv (N40_2Rep.measurable_turnA _ _)]
    rfl

end IGBlueprint.Lib.N61_2Fin
