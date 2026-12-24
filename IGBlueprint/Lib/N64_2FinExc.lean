import IGBlueprint.Lib.N64_2FinDefs
import IGBlueprint.Lib.N35_3Sums
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N8_4FinMir

/-!
# Node 64.2: the excluded targets are among the marks

`unfilled`: for a target which is no mark of the word, the word in the frame of the target is not filling: the two totals add to `K - 6`.
`exists_free`: an interval contains a point of the list which is not excluded.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_3

variable {K : ℝ} {w : Word}

/-- The whole weight of a side is a cumulative weight. -/
theorem exists_total (w : Word) (s : Side) : ∃ r, 0 ≤ r ∧ w.cum s r = w.total s := by
  obtain ⟨R, hR⟩ := ((w.atSide s).map fun m => |m.1|).toFinset.finite_toSet.bddAbove
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  rw [cum_wt, N7_1H.total_eq]
  exact wt_true fun m hm => (hR (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩))).trans (le_max_left _ _)

theorem total_le (hw : w.filling K) (s : Side) : w.total s ≤ crit K := by
  obtain ⟨r, h1, h2⟩ := exists_total w s
  exact h2 ▸ hw.2 s r h1

theorem positive_unfilled {e : ℝ} (hm : ∀ m ∈ w.right, m.1 ≠ e) : ¬ (w.positiveTarget K e).filling K := by
  intro hf
  have h1 := total_le hf .left
  have h2 := total_le hf .right
  have e1 : (w.positiveTarget K e).total .left = w.total .left + w.balance K + wt w.right (fun x => e < x) := by
    rw [N7_1H.total_eq, N7_1H.total_eq]
    have h3 := wt_new_left w K e fun _ => True
    rw [ite_yes trivial] at h3
    simp only [and_true] at h3
    have h4 : ∀ l : Marks, (l.map Prod.snd).sum = wt l fun _ => True := fun l => (wt_true fun _ _ => trivial).symm
    show ((w.positiveTarget K e).left.map Prod.snd).sum = (w.left.map Prod.snd).sum + _ + _
    rw [h4, h4, h3]
  have e2 : (w.positiveTarget K e).total .right = wt w.right (fun x => x < e) := by
    rw [N7_1H.total_eq]
    have h3 := wt_new_right w K e fun _ => True
    simp only [and_true] at h3
    have h4 : ∀ l : Marks, (l.map Prod.snd).sum = wt l fun _ => True := fun l => (wt_true fun _ _ => trivial).symm
    show ((w.positiveTarget K e).right.map Prod.snd).sum = _
    rw [h4, h3]
  have e3 : wt w.right (fun x => x < e) + wt w.right (fun x => e < x) = w.total .right := by
    have h3 := wt_not w.right (fun x => x < e)
    have h4 : (w.right.map Prod.snd).sum = w.total .right := (N7_1H.total_eq w .right).symm
    have h5 : wt w.right (fun x => ¬ x < e) = wt w.right (fun x => e < x) := wt_congr fun m hm' =>
      ⟨fun h => lt_of_le_of_ne (not_lt.1 h) (hm m hm').symm, fun h => not_lt.2 h.le⟩
    linarith
  rw [e1] at h1
  rw [e2] at h2
  have h6 : w.balance K = K-6-w.total .left-w.total .right := rfl
  unfold crit at h1 h2
  linarith

/-- **The word in the frame of a target is filling only for the pole and for marks.** -/
theorem unfilled {e : ℝ} (he : e ≠ 0) (hm : e ∉ w.marks) : ¬ (w.retarget K e).filling K := by
  rw [N7_1H.mem_marks] at hm
  push Not at hm
  unfold Word.retarget
  split_ifs with h
  · exact positive_unfilled fun m h1 h2 => hm.2.2 m h1 h2
  · intro hf
    refine positive_unfilled (w := w.swap) (K := K) (e := -e) (fun m h1 h2 => ?_)
      ⟨N8_4Fin.swap_twice (w.swap.positiveTarget K (-e)) ▸ legal_swap hf.1, fun s r hr => ?_⟩
    · obtain ⟨m', h3, rfl⟩ := List.mem_map.1 h1
      exact hm.2.1 m' h3 (neg_injective h2)
    · have := hf.2 s.opp r hr
      rwa [N5_4.cum_swap, show s.opp.opp = s by cases s <;> rfl] at this

/-- **An interval contains a point of the list which is not excluded.** -/
theorem exists_free {E : BoundaryList} (hE : E.original) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, ∃ i, E i = realPt x ∧ E i ≠ pt 0 ∧ ¬ (wordAt K w (E i)).filling K := by
  have hfin : (w.marks ∪ {0}).Finite := by
    refine Set.Finite.union ?_ (finite_singleton _)
    rw [← N7_1H.coe_marksF]; exact Finset.finite_toSet _
  have hO : IsOpen (Ioo a b \ (w.marks ∪ {0})) := isOpen_Ioo.sdiff hfin.isClosed
  obtain ⟨y, hy⟩ : (Ioo a b \ (w.marks ∪ {0})).Nonempty := ((Ioo_infinite hab).sdiff hfin).nonempty
  have hV : IsOpen (pt '' {z : ℂ | z.re ∈ Ioo a b \ (w.marks ∪ {0})}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (hO.preimage Complex.continuous_re)
  have hyf : realPt y ∈ frontier half := by
    rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N9_8.realPt_mem_closure_half y, N7_3Fin.realPt_not_half y⟩
  obtain ⟨_, ⟨z, hz, e⟩, i, rfl⟩ := mem_closure_iff.1 (hE.2 hyf) _ hV ⟨(y : ℂ), by simpa using hy, rfl⟩
  have hf : E i ∈ frontier half := hE.1 (mem_range_self i)
  have e1 : E i = realPt z.re := by
    rw [N1_1.isOpen_half.frontier_eq] at hf
    rcases N7_3Fin.closed_cases hf.1 with h | h | ⟨x, h⟩
    · exact absurd h hf.2
    · exact absurd (e.trans h) (OnePoint.coe_ne_infty _)
    · have h1 : z = (x : ℂ) := OnePoint.coe_injective (e.trans h)
      rw [h, h1, Complex.ofReal_re]
  have h0 : z.re ≠ 0 := fun h => hz.2 (Or.inr h)
  refine ⟨z.re, hz.1, i, e1, fun h => h0 (N7_3Fin.realPt_inj ((e1.symm.trans h).trans N7_3Fin.realPt_zero.symm)), ?_⟩
  unfold wordAt
  rw [ite_eq_right (by rw [e1]; exact OnePoint.coe_ne_infty _), e1]
  exact unfilled h0 fun h => hz.2 (Or.inl h)

end IGBlueprint.Lib.N64_2Fin
