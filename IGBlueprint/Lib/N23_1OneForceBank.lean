import IGBlueprint.Lib.N23_1UnforcedBank
import IGBlueprint.Lib.N23_1Polarity
import IGBlueprint.Lib.N15_3Mirror

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.N1_1

/-- If the right force list is empty, the whole positive real line
is unforced and is almost surely avoided. -/
theorem ae_unforced_right_ray {k : ℝ} {w : Word} (hk : flowing k) (hw : w.legal)
    (h : w.right = []) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace (Ioi (0 : ℝ)) := by
  have hall := ae_all_iff.2 fun n : ℕ => ae_unforced_right_interval (b := n) hk hw
    (fun i => False.elim (by rw [h,List.length_nil] at i; exact Fin.elim0 i))
  filter_upwards [hall] with c hc
  rw [disjoint_left]
  intro y hy hpos
  obtain ⟨n,hn⟩ := exists_nat_gt y
  exact disjoint_left.1 (hc n) hy ⟨hpos,hn⟩

/-- A one-force chord launched with its force at a nonnegative real
point has no original real contacts on the unforced side or between
the seed and the force. The force point itself is polar if nonzero. -/
theorem ae_right_bank_beyond_force {q ρ x : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hx : 0 ≤ x) :
    ∀ᵐ c ∂chordal q (.one .right x ρ),
      ∀ y ∈ c.realTrace, y = 0 ∨ x < y := by
  let w := Word.one .right x ρ
  have hw : w.legal := legal_one_of_side (by
    by_cases he : x = 0
    · exact mem_insert_iff.2 (Or.inl he)
    · exact mem_insert_iff.2 (Or.inr (by simpa [Side.ray,Side.sign,Side.select] using lt_of_le_of_ne hx (Ne.symm he)))) hρ
  have hfirst : ∀ i : Fin w.right.length, x ≤ w.xR i := by
    intro i
    change x ≤ (([(x,ρ)] : List (ℝ × ℝ)).get i).1
    fin_cases i
    exact le_rfl
  have hsmall := ae_unforced_right_interval hq hw hfirst
  have hforce : ∀ᵐ c ∂chordal q w, x ≠ 0 → x ∉ c.realTrace := by
    by_cases he : x = 0
    · exact ae_of_all _ fun _ h => (h he).elim
    · exact (ae_chordal_real_point_polar hq hw he).mono fun _ h _ => h
  have hswap : w.swap = Word.one .left (-x) ρ := rfl
  have hsw : w.swap.legal := by
    rw [hswap]
    apply legal_one_of_side _ hρ
    by_cases he : x = 0
    · simp [he]
    · apply mem_insert_of_mem
      change 0 < (-1 : ℝ)*(-x)
      nlinarith [lt_of_le_of_ne hx (Ne.symm he)]
  have hleft : ∀ᵐ c ∂chordal q w, Disjoint c.realTrace (Iio (0 : ℝ)) := by
    have h := ae_unforced_right_ray hq hsw (by rw [hswap]; rfl)
    rw [N15_3.chordal_swap hq.1 hw.1] at h
    have h' := ae_of_ae_map (N1_1.measurable_cmap iso_mirror).aemeasurable h
    filter_upwards [h'] with c hc
    rw [disjoint_left]
    intro y hy hyneg
    have hm : -y ∈ (cmap iso_mirror c).realTrace :=
      N15_3.realTrace_cmap (I := {y}) (singleton_subset_iff.2 hy) (by simp)
    exact disjoint_left.1 hc hm (mem_Ioi.2 (neg_pos.2 hyneg))
  filter_upwards [hsmall,hforce,hleft] with c hs hf hl y hy
  by_cases he : y = 0
  · exact Or.inl he
  · right
    have hypos : 0 < y := lt_of_le_of_ne (le_of_not_gt fun h => disjoint_left.1 hl hy h) (Ne.symm he)
    rcases lt_trichotomy y x with hlt | hEq | hgt
    · exact False.elim (disjoint_left.1 hs hy ⟨hypos,hlt⟩)
    · exact False.elim (hf (by rw [← hEq]; exact he) (hEq ▸ hy))
    · exact hgt

end IGBlueprint.Lib.N23_1
