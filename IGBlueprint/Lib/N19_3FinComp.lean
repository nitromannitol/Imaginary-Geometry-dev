import IGBlueprint.Lib.N19_3FinDefs

/-!
# Node 19.3: the complement word is the mate

`comp_cum`: off the reciprocals of the marks, the cumulative of the complement at `r` is `crit K` minus the cumulative of
the word at `1/r`. `compStep`: the complement is the mate, up to the exchange of the sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N14_1 (cum_list')

variable {K : ℝ} {w : Word}

theorem total_list (w : Word) (s : Side) : w.total s = ((w.atSide s).map Prod.snd).sum := by
  unfold Word.total
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (w.atSide s) Prod.snd

/-- The far marks and the near marks give the total. -/
theorem far_near (l : Marks) {r : ℝ} (hr : 0 < r) (h : ∀ m ∈ l, |m.1| ≠ r⁻¹) :
    ((l.filter fun m => m.1 ≠ 0).map fun m => if |(m.1)⁻¹| ≤ r then m.2 else 0).sum +
      (l.map fun m => if |m.1| ≤ r⁻¹ then m.2 else 0).sum = (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons m l ih =>
    have h1 := ih fun n hn => h n (List.mem_cons_of_mem _ hn)
    have h2 := h m List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    rw [← h1]
    by_cases h0 : m.1 = 0
    · rw [List.filter_cons_of_neg (by simp [h0]), h0, abs_zero, ite_eq_left (inv_pos.2 hr).le]; ring
    · rw [List.filter_cons_of_pos (by simp [h0]), List.map_cons, List.sum_cons, abs_inv]
      have h3 : 0 < |m.1| := abs_pos.2 h0
      rcases lt_or_gt_of_ne h2 with h4 | h4
      · rw [ite_eq_right (not_le.2 ((lt_inv_comm₀ hr h3).2 h4)), ite_eq_left h4.le]; ring
      · rw [ite_eq_left ((inv_lt_comm₀ h3 hr).2 h4).le, ite_eq_right (not_le.2 h4)]; ring

theorem comp_side (w : Word) (K : ℝ) (s : Side) :
    (w.complement K).swap.atSide s = (w.complementSide K s).map fun m => (-m.1, m.2) := by
  cases s <;> rfl

/-- **The cumulatives of the complement.** -/
theorem comp_cum (w : Word) (K : ℝ) (s : Side) {r : ℝ} (hr : 0 < r) (h : ∀ m ∈ w.atSide s, |m.1| ≠ r⁻¹) :
    (w.complement K).swap.cum s r = crit K - w.cum s r⁻¹ := by
  have h1 := far_near (w.atSide s) hr h
  rw [cum_list', comp_side, List.map_map, Word.complementSide, List.map_cons, List.sum_cons, List.map_map,
    List.map_reverse, List.sum_reverse, cum_list', total_list, ← h1]
  have e : ((w.atSide s).filter fun m => m.1 ≠ 0).map (((fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0) ∘
      fun m : ℝ × ℝ => (-m.1, m.2)) ∘ fun m : ℝ × ℝ => (-(m.1)⁻¹, m.2)) =
      ((w.atSide s).filter fun m => m.1 ≠ 0).map fun m => if |(m.1)⁻¹| ≤ r then m.2 else 0 := by
    refine List.map_congr_left fun m _ => ?_
    show (if |-(-(m.1)⁻¹)| ≤ r then m.2 else 0) = _
    rw [neg_neg]
  rw [e]
  show (if |-(0 : ℝ)| ≤ r then _ else _) + _ = _
  rw [neg_zero, abs_zero, ite_eq_left hr.le]; ring

/-- The complement is ordered. -/
theorem comp_ordered (hw : w.ordered) : (w.complement K).ordered := by
  rw [N7_1K.ordered_iff] at hw ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine List.pairwise_cons.2 ⟨fun m hm => ?_, ?_⟩
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      have := h4 n (List.mem_of_mem_filter (List.mem_reverse.1 hn))
      exact neg_nonpos.2 (inv_nonneg.2 this)
    · rw [List.pairwise_map, List.pairwise_reverse]
      refine (h3.filter _).imp_of_mem fun {a b} ha _ hab => ?_
      have h5 : a.1 ≠ 0 := by simpa using (List.mem_filter.1 ha).2
      have h6 : 0 < a.1 := lt_of_le_of_ne (h4 a (List.mem_of_mem_filter ha)) (Ne.symm h5)
      exact neg_le_neg (inv_anti₀ h6 hab)
  · intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact le_rfl
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      exact neg_nonpos.2 (inv_nonneg.2 (h4 n (List.mem_of_mem_filter (List.mem_reverse.1 hn))))
  · refine List.pairwise_cons.2 ⟨fun m hm => ?_, ?_⟩
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      have := h2 n (List.mem_of_mem_filter (List.mem_reverse.1 hn))
      exact neg_nonneg.2 (inv_nonpos.2 this)
    · rw [List.pairwise_map, List.pairwise_reverse]
      refine (h1.filter _).imp_of_mem fun {a b} ha _ hab => ?_
      have h5 : a.1 ≠ 0 := by simpa using (List.mem_filter.1 ha).2
      have h6 : a.1 < 0 := lt_of_le_of_ne (h2 a (List.mem_of_mem_filter ha)) h5
      show -(b.1)⁻¹ ≤ -(a.1)⁻¹
      rw [← inv_neg, ← inv_neg]
      exact inv_anti₀ (neg_pos.2 h6) (neg_le_neg hab)
  · intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact le_rfl
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      exact neg_nonneg.2 (inv_nonpos.2 (h2 n (List.mem_of_mem_filter (List.mem_reverse.1 hn))))

/-- The reciprocal distances of the marks. -/
def recip (w : Word) : Set ℝ := {r | ∃ s : Side, ∃ m ∈ w.atSide s, |m.1| = r⁻¹}

theorem recip_finite (w : Word) : (recip w).Finite := by
  have h : (((w.left ++ w.right).map fun m => |m.1|⁻¹).toFinset : Set ℝ).Finite := Finset.finite_toSet _
  refine h.subset ?_
  rintro r ⟨s, m, hm, he⟩
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_append]
  refine ⟨m, ?_, by rw [he, inv_inv]⟩
  cases s
  · exact Or.inl hm
  · exact Or.inr hm

/-- **The complement is the mate, up to the exchange of the sides.** -/
theorem compStep : CompStep := by
  intro K _ w hw hn
  have ho : (w.complement K).swap.ordered := N15_3.ordered_swap (comp_ordered hw.1.1)
  have hr : ∀ s : Side, ∀ r > 0, r ∉ recip w → (w.complement K).swap.cum s r = crit K - w.cum s r⁻¹ :=
    fun s r hr0 hJ => comp_cum w K s hr0 fun m hm he => hJ ⟨s, m, hm, he⟩
  -- all cumulatives lie between `0` and `crit K`
  have hb : ∀ s r, 0 ≤ r → 0 ≤ (w.complement K).swap.cum s r ∧ (w.complement K).swap.cum s r ≤ crit K := by
    intro s r hr0
    obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (N7_3Fin.cum_right_cont ho s r)
    obtain ⟨z, hz, hzJ⟩ := (Ioo_infinite (show r < b from hb)).exists_notMem_finset (recip_finite w).toFinset
    rw [Finite.mem_toFinset] at hzJ
    have hz0 : 0 < z := hr0.trans_lt hz.1
    have e : (w.complement K).swap.cum s z = (w.complement K).swap.cum s r := hI hz
    rw [← e, hr s z hz0 hzJ]
    have h1 := hn s z⁻¹ (inv_pos.2 hz0).le
    have h2 := hw.2 s z⁻¹ (inv_pos.2 hz0).le
    constructor <;> linarith
  exact ⟨hw, hn, ⟨⟨ho, fun s r h0 => by linarith [(hb s r h0).1]⟩, fun s r h0 => (hb s r h0).2⟩,
    fun s r h0 => (hb s r h0).1, recip w, recip_finite w, hr⟩

end IGBlueprint.Lib.N19_3Fin
