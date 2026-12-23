import IGBlueprint.Lib.N7_3FinRuns
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N8_1FinWall
import IGBlueprint.Lib.N11_4StrokesUp

/-!
# Node 11.4, `CarryStep`: the remaining wall of a pass has few marks

An active piece keeps the number of marks of the word, a connector adds at most three; there are at most as many pieces as marks of the wall.
So the word of the last cursor has at most `4n + 3` marks, and the remaining wall changes only at the points which the last chart sends to them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Sca

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin

/-- The number of marks of a word. -/
def wl (w : Word) : ℕ := w.left.length + w.right.length

theorem breaks_card (w : Word) : w.breaks.card ≤ wl w + 1 := by
  unfold Word.breaks wl
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((List.toFinset_card_le _).trans ?_) 1)
  rw [List.length_map, List.length_append]

theorem root_len (w : Word) (k x : ℝ) : wl (w.atNewRoot k x) ≤ wl w + 3 := by
  have h1 := N5_2.word_left_length ⟨w.heights k, w.breaks⟩ k x 0
  have h2 := N5_2.word_right_length ⟨w.heights k, w.breaks⟩ k x 0
  have h3 := breaks_card w
  have h4 : (w.breaks.filter (· < x)).card + (w.breaks.filter (x < ·)).card ≤ w.breaks.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun a ha hb => lt_asymm (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  show (Steps.word ⟨w.heights k, w.breaks⟩ k x 0).left.length + (Steps.word ⟨w.heights k, w.breaks⟩ k x 0).right.length ≤ _
  rw [h1, h2]
  have h5 : InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks ⊆ w.breaks := Finset.filter_subset _ _
  have h6 := Finset.card_le_card (Finset.filter_subset_filter (· < x) h5)
  have h7 := Finset.card_le_card (Finset.filter_subset_filter (x < ·) h5)
  unfold InteractingSLE.flowLineNL InteractingSLE.flowLineNR
  show _ + 1 + (_ + 1) ≤ _
  exact (Nat.add_le_add (Nat.add_le_add_right h6 1) (Nat.add_le_add_right h7 1)).trans (by omega)

theorem step_len (c : Cursor) (k : ℝ) (s : Side) : wl (c.step k s).w ≤ wl c.w + 3 := by
  unfold Cursor.step
  split_ifs with h1 h2
  · exact Nat.le_add_right _ _
  · unfold Cursor.activeStep
    simp only
    split_ifs
    · exact Nat.le_add_right _ _
    · show wl (Stage.reword _ _ _) ≤ _
      unfold wl Stage.reword
      simp only [List.length_ofFn]
      omega
  · unfold Cursor.connect
    simp only
    split_ifs
    · exact Nat.le_add_right _ _
    · exact root_len _ _ _

theorem cursor_len (p : Pass) (n : ℕ) : wl (p.cursor n).w ≤ wl (passWord p.k p.side p.data) + 3 * n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [cursor_succ]; exact (step_len _ _ _).trans (by omega)

theorem pass_len (k : ℝ) (s : Side) (u : Wall) : wl (passWord k s u) = u.steps.length + 2 := by
  cases s <;> simp [wl, passWord, Side.select, Wall.marks, Wall.change] <;> omega

/-! ### Marks of a wall which is read from a function with few jumps -/

theorem steps_le {w : Wall} (hw : w.valid) (h0 : ∀ i, w.diff i ≠ 0) {F : ℝ → ℝ} (J : Finset ℝ) (hF : ∀ y ∉ J, ∀ᶠ z in 𝓝 y, F z = F y)
    (h : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), w.val r = F r) : w.steps.length ≤ J.card := by
  obtain ⟨v, h1, h2, h3, h4⟩ := exists_wall J F fun y _ hy => hF y hy
  have h5 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r = F r := by
    have h6 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ (J : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 (J.finite_toSet.measure_zero _)
    filter_upwards [ae_restrict_of_ae h6, ae_restrict_mem measurableSet_Ioi] with r hr hr0
    exact h4 r hr0 (by simpa using hr)
  have e : w = v := N8_1Fin.wall_ext hw h1 h0 h2 fun r hr => val_eq_of_ae h h5 hr
  rw [e]
  have nd : (v.steps.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on ?_]
    · intro a ha b hb hab
      obtain ⟨i, rfl⟩ := List.get_of_mem ha
      obtain ⟨j, rfl⟩ := List.get_of_mem hb
      rw [h1.1.injective hab]
    · refine List.nodup_iff_injective_get.2 fun i j hij => h1.1.injective ?_
      exact congrArg Prod.fst hij
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup nd]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
  exact h3 m hm

/-! ### The last chart -/

theorem marksF_card (w : Word) : (N7_1H.marksF w).card ≤ wl w + 1 := by
  unfold N7_1H.marksF wl
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) 1)
  exact Nat.add_le_add ((List.toFinset_card_le _).trans (List.length_map _).le) ((List.toFinset_card_le _).trans (List.length_map _).le)

theorem changes_card {p : Pocket} {c : Curve} (hp : p.ofChord c) (w : Word) : (N4_5J.changes_finite hp w).toFinset.card ≤ wl w + 2 := by
  have hbase : p.base ⊆ p.side.physicalRay := hp.2.2.2.2.2.1
  have hinj : InjOn p.chart (closure half) := hp.2.2.2.2.1.2
  have aux : ∀ x ∈ p.side.ray, p.chart (realPt x) = realPt (p.atReal x) := by
    intro x hx
    obtain ⟨y, -, hy⟩ := hbase ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
    show p.chart (realPt x) = realPt (value (p.chart (realPt x))).re
    rw [← hy]; rfl
  have hI : InjOn p.atReal p.side.ray := fun x h x' h' e =>
    realPt_inj (hinj (realPt_mem x) (realPt_mem x') ((aux x h).trans ((congrArg realPt e).trans (aux x' h').symm)))
  have h1 : (N4_5J.changes_finite hp w).toFinset ⊆ insert 0 ((N4_5J.changes_finite hp w).toFinset.filter fun x => x ∈ p.side.ray ∧ p.atReal x ∈ w.marks) := by
    intro x hx
    have h2 : x ∈ p.changes w := (N4_5J.changes_finite hp w).mem_toFinset.1 hx
    rcases h2 with rfl | h2
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx, h2⟩)
  have h3 : ((N4_5J.changes_finite hp w).toFinset.filter fun x => x ∈ p.side.ray ∧ p.atReal x ∈ w.marks).card ≤ (N7_1H.marksF w).card := by
    refine Finset.card_le_card_of_injOn p.atReal (fun x hx => ?_) fun x hx x' hx' e => ?_
    · have := (Finset.mem_filter.1 hx).2.2
      rw [← N7_1H.coe_marksF] at this
      exact this
    · exact hI (Finset.mem_filter.1 hx).2.1 (Finset.mem_filter.1 hx').2.1 e
  exact (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans (by have := marksF_card w; omega))

variable {k : ℝ} {s : Side} {c : Cursor}

/-- The heights in the last chart have few jumps. -/
theorem last_few (hfit : c.w.ready → Fit s c.w (sampleStage (k, c.w, c.h))) (hl : isLast k s c) :
    ∃ J : Finset ℝ, J.card ≤ wl c.w + 2 ∧ ∀ y ∉ J, ∀ᶠ z in 𝓝 y, lastHeights k s c z = lastHeights k s c y := by
  unfold isLast at hl
  unfold lastHeights
  by_cases hr : c.w.ready
  · simp only [hr, ite_true] at hl ⊢
    have hF := hfit hr
    have hfin : (sampleStage (k, c.w, c.h)).path.finish = pole := StrongMarkov.path_finish' hF.gen hl
    obtain ⟨-, h1⟩ := side1_incident hF.walk hF.simple hfin
    exact ⟨_, changes_card h1.chord c.w, N4_5PointMean.piecewiseConstant_heights h1.chord k c.w⟩
  · simp only [hr, ite_false]
    exact ⟨c.w.breaks, (breaks_card _).trans (by omega), fun y hy => breaks_valid c.w k y hy⟩

/-- **The remaining wall has few marks.** -/
theorem rem_len {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) : p.remaining.steps.length ≤ 4 * p.data.steps.length + 4 := by
  obtain ⟨n, h0, h1⟩ := exists_end hk hu hR
  obtain ⟨hg, -, a, b, ha, -, -, S, hS, hh⟩ := end_at hk hu hR h0 h1
  obtain ⟨J, hJ, hJc⟩ := last_few (k := p.k) (hR n h0) (last_of_done hk hu hR h0 h1)
  have h2 := (st_all hk hu hR n h0).2
  have h3 : (ahead (p.cursor 0).w p.side).card ≤ p.data.steps.length := N11_4Strokes.ahead_card p.k p.side hu
  have h4 := cursor_len p n
  rw [pass_len] at h4
  have hd : p.describes p.remaining := hg.2.2.2.2.2.2.1
  have hs := sign_ne p.side
  have hl : p.side.sign * lam p.k ≠ 0 := mul_ne_zero hs (lam_pos hk.1).ne'
  set e : ℝ → ℝ := fun r => a * (p.side.sign * r) + b with he
  have hec : Continuous e := by fun_prop
  refine (steps_le hd.1 hd.2.1 (F := fun r => 1 + lastHeights p.k p.side (p.cursor n) (e r) / (p.side.sign * lam p.k))
    (J.image fun z => (z - b) / (a * p.side.sign)) (fun y hy => ?_) ?_).trans (Finset.card_image_le.trans (hJ.trans (by omega)))
  · have h5 : e y ∉ J := fun h => hy (Finset.mem_image.2 ⟨_, h, by simp only [he]; field_simp; ring⟩)
    filter_upwards [hec.continuousAt.eventually (hJc _ h5)] with z hz
    rw [hz]
  · have h6 : ((fun r : ℝ => p.side.sign * r) ⁻¹' S).Finite := hS.preimage fun x _ y _ h => mul_left_cancel₀ hs h
    have h7 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ (fun r : ℝ => p.side.sign * r) ⁻¹' S ∪ {y | ∃ m ∈ p.remaining.steps, m.1 = |y|} :=
      measure_eq_zero_iff_ae_notMem.1 ((h6.union (finite_steps _)).measure_zero _)
    filter_upwards [ae_restrict_of_ae h7, ae_restrict_mem measurableSet_Ioi] with r hr hr0
    rw [mem_union, not_or] at hr
    have r0 : (0 : ℝ) < r := hr0
    have ea : |p.side.sign * r| = r := by rw [abs_mul, abs_of_pos r0]; cases p.side <;> simp [Side.sign]
    have h8 := (passWord_heights (k := p.k) (s := p.side) hd.1 (mul_ne_zero hs r0.ne') fun m hm h => hr.2 ⟨m, hm, by rw [h, ea, abs_of_pos r0]⟩).1
      (by rw [← mul_assoc, sign_sq, one_mul]; exact r0)
    rw [hh _ hr.1, ea] at h8
    show _ = 1 + lastHeights p.k p.side (p.cursor n) (a * (p.side.sign * r) + b) / _
    rw [h8, mul_div_cancel_left₀ _ hl]; ring

end IGBlueprint.Lib.N11_4Sca
