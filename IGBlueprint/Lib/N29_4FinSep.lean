import IGBlueprint.Lib.N29_4FinClk
import IGBlueprint.Lib.N29_4FinShift

/-! # Node 29.4: stopping before the separated marks are approached -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ}

/-- A lower bound for the distances of the separated marks. -/
theorem exists_sep (w : Word) : ∃ m > 0, ∀ i, xx w i ≠ 0 → m ≤ |xx w i| := by
  by_cases h : ∃ i, xx w i ≠ 0
  · obtain ⟨i₀, hi₀⟩ := h
    obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun i => xx w i ≠ 0).exists_min_image
      (fun i => |xx w i|) ⟨i₀, by simp [hi₀]⟩
    refine ⟨|xx w i|, abs_pos.2 (Finset.mem_filter.1 hi).2, fun j hj => hmin j (by simp [hj])⟩
  · push Not at h
    exact ⟨1, one_pos, fun i hi => absurd (h i) hi⟩

/-- Penalty for separated marks close to the driver. -/
def Dq (X : Ω → HalfPath) (w : Word) (G : Set Ω) (Wb : Ω → ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then ∑ i, max 0 (3 / 4 * |xx w i| - |VV (X ω) w t i - Wb ω t|) else 0

theorem Pre.DqA (h : Pre P F X w G Wb e) (hw : w.legal) (t : ℝ≥0) :
    Measurable[nullAugmented F P t] (Dq X w G Wb t) := by
  have e1 : Dq X w G Wb t = fun ω => ∑ i, (if ω ∈ G then max 0 (3 / 4 * |xx w i| -
      |(if ω ∈ G then VV (X ω) w t i else 0) - (if ω ∈ G then Wb ω t else 0)|) else (0 : ℝ)) := by
    funext ω
    unfold Dq
    by_cases hω : ω ∈ G <;> simp [hω]
  rw [e1]
  refine Finset.measurable_sum (m := nullAugmented F P t) _ fun i _ => ?_
  refine Measurable.ite (m := nullAugmented F P t) (h.Gt t) ?_ measurable_const
  exact measurable_const.max (measurable_const.sub
    (continuous_abs.measurable.comp ((h.mVV hw t i).sub (h.Wa t))))

theorem Pre.DqC (h : Pre P F X w G Wb e) (hw : w.legal) (ω : Ω) : Continuous (Dq X w G Wb · ω) := by
  unfold Dq
  by_cases hω : ω ∈ G
  · simp only [hω, if_true]
    exact continuous_finsetSum _ fun i _ => continuous_const.max (continuous_const.sub
      ((VV_cont (h.val ω hω) hw i).sub (h.Wc ω hω)).abs)
  · simp only [hω, if_false]; exact continuous_const

theorem Pre.Dq_flat (h : Pre P F X w G Wb e) (hf : FlatW X G Wb) (hw : w.legal) {t : ℝ≥0}
    (ht : (X ω).cap t = 0) : Dq X w G Wb t ω = 0 := by
  unfold Dq
  split_ifs with hω
  · have ha := h.val ω hω
    have hc : (X ω).cap t = (X ω).cap 0 := by rw [ht, cap_zero ha]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : VV (X ω) w 0 i = xx w i := (((n29_3 _ ha).2.2.2.2.2.1 (sd w i)).2.2.2 _ (sign_xx hw i)).1
    rw [VV_fl ha hw i _ _ hc, hf ω hω _ _ hc, h1, h.W0 hω, sub_zero]
    exact max_eq_left (by linarith [abs_nonneg (xx w i)])
  · rfl

/-- The exit time, stopped also when a separated mark is approached. -/
def Sq (X : Ω → HalfPath) (w : Word) (G : Set Ω) (Wb : Ω → ℝ≥0 → ℝ) (e : Ω → ℝ) (m M : ℝ) (ω : Ω) : ℝ≥0 :=
  min (Sg X w G Wb e M ω) (hittingBtwn (Dq X w G Wb) (Ici (m / 4)) 0 M.toNNReal ω)

theorem Pre.Sq_st (h : Pre P F X w G Wb e) (hw : w.legal) (m M : ℝ) :
    ST (nullAugmented F P) (Sq X w G Wb e m M) := by
  have h1 := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := nullAugmented F P)
    (fun t => h.DqA hw t) (h.DqC hw) (isClosed_Ici (a := m / 4)) M.toNNReal
  have := (h.Sst hw M).min h1
  convert this using 2 with ω
  exact WithTop.coe_min _ _

theorem Sq_le (m : ℝ) : Sq X w G Wb e m M ω ≤ Sg X w G Wb e M ω := min_le_left _ _

theorem Sq_le_N (m : ℝ) : Sq X w G Wb e m M ω ≤ M.toNNReal :=
  (min_le_right _ _).trans (hittingBtwn_le ω)

/-- Before the stop the separated marks stay away from the driver. -/
theorem Pre.Sq_far (h : Pre P F X w G Wb e) (hf : FlatW X G Wb) (hw : w.legal) {m : ℝ} (hm : 0 < m)
    (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ Sq X w G Wb e m M ω) (i : Ix w) (hi : m ≤ |xx w i|) :
    m / 2 ≤ |VV (X ω) w t i - Wb ω t| := by
  have h0 : Dq X w G Wb 0 ω = 0 := h.Dq_flat hf hw (cap_zero (h.val ω hω))
  have h1 := Zhan.mem_closure_compl_of_le_hittingBtwn (h.DqC hw ω)
    (F := Ici (m / 4)) (by rw [mem_Ici, not_le, h0]; linarith) (ht.trans (min_le_right _ _))
  rw [compl_Ici, closure_Iio] at h1
  have h2 : Dq X w G Wb t ω ≤ m / 4 := h1
  unfold Dq at h2
  rw [if_pos hω] at h2
  have h3 := Finset.single_le_sum (f := fun i => max 0 (3 / 4 * |xx w i| - |VV (X ω) w t i - Wb ω t|))
    (fun _ _ => le_max_left _ _) (Finset.mem_univ i)
  have h4 := (le_max_right 0 (3 / 4 * |xx w i| - |VV (X ω) w t i - Wb ω t|)).trans (h3.trans h2)
  linarith

theorem hit_mem {Y : ℝ≥0 → Ω → ℝ} (hY : Continuous (Y · ω)) {A : Set ℝ} (hA : IsClosed A) {N : ℝ≥0}
    (hex : ∃ j ∈ Icc 0 N, Y j ω ∈ A) : Y (hittingBtwn Y A 0 N ω) ω ∈ A := by
  have h1 : hittingBtwn Y A 0 N ω = sInf (Icc 0 N ∩ {i | Y i ω ∈ A}) := by
    unfold hittingBtwn; exact if_pos hex
  rw [h1]
  have h2 : IsClosed (Icc 0 N ∩ {i | Y i ω ∈ A}) := isClosed_Icc.inter (hA.preimage hY)
  obtain ⟨j, hj, hj2⟩ := hex
  exact (h2.csInf_mem ⟨j, hj, hj2⟩ (OrderBot.bddBelow _)).2

/-- For large levels the stop comes after the capacity has started. -/
theorem Pre.Sq_pos (h : Pre P F X w G Wb e) (hf : FlatW X G Wb) (hw : w.legal) {m : ℝ} (hm : 0 < m)
    (hω : ω ∈ G) {t : ℝ≥0} (ht : 0 < (X ω).cap t) :
    ∃ M₀, ∀ M ≥ M₀, 0 < (X ω).cap (Sq X w G Wb e m M ω) := by
  have ha := h.val ω hω
  obtain ⟨M₁, hM₁⟩ := h.exhaust hw ω t
  refine ⟨max M₁ t, fun M hM => ?_⟩
  have h1 := hM₁ M ((le_max_left _ _).trans hM)
  have htN : t ≤ M.toNNReal := by
    rw [← NNReal.coe_le_coe]
    exact ((le_max_right _ _).trans hM).trans (Real.le_coe_toNNReal _)
  unfold Sq
  rcases le_total (Sg X w G Wb e M ω) (hittingBtwn (Dq X w G Wb) (Ici (m / 4)) 0 M.toNNReal ω) with h2 | h2
  · rw [min_eq_left h2]; exact ht.trans_le (cap_mono ha h1)
  · rw [min_eq_right h2]
    rcases le_or_gt t (hittingBtwn (Dq X w G Wb) (Ici (m / 4)) 0 M.toNNReal ω) with h3 | h3
    · exact ht.trans_le (cap_mono ha h3)
    · rw [pos_iff_ne_zero]
      intro h4
      obtain ⟨j, hj, hj2⟩ := (hittingBtwn_lt_iff t htN).1 h3
      have h5 := hit_mem (h.DqC hw ω) (isClosed_Ici (a := m / 4)) ⟨j, ⟨hj.1, hj.2.le.trans htN⟩, hj2⟩
      rw [mem_Ici, h.Dq_flat hf hw h4] at h5
      linarith

/-- Linear combinations of marks are regular. -/
theorem Pre.regS (h : Pre P F X w G Wb e) (hw : w.legal) (hM : A0 w ≤ M) (c : Ix w → ℝ) :
    Reg P F G (Sg X w G Wb e M) (fun ω s => ∑ i, c i * VV (X ω) w s i) := by
  have : ∀ s : Finset (Ix w), Reg P F G (Sg X w G Wb e M) (fun ω t => ∑ i ∈ s, c i * VV (X ω) w t i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Reg.const h.Gt 0
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((h.regV hw hM i).cmul (c i)).add ih
  exact this _

end IGBlueprint.Lib.N29_4Fin
