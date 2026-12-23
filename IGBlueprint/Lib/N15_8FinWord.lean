import IGBlueprint.Lib.N15_8FinTarget
import IGBlueprint.Lib.N15_5FinWeight
import IGBlueprint.Arms

/-!
# Node 15.8: the words of the two lines and of their pockets

The boundary data `stp k ρ` have the left weight `ρ` and the right weight `-k/2` at `0`. The line from `0`
has the word `(ρ; -k/2)`, the line from `1` has the word `near k ρ`. In the right pocket of the first
line the second one reads the word `outgoing k`. In the left pocket of the second line the first one,
sent to `1` instead of the pole, reads the word `far k ρ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N15_4Fin
  IGBlueprint.Lib.N15_5Fin

/-- The boundary data. -/
def stp (k ρ : ℝ) : Steps := N7_1H.stepsOf k (Word.adjacent ρ (-k/2))

/-- The word of the line from `1`. -/
def near (k ρ : ℝ) : Word := ⟨[(0, avoid k), (-1, ρ - avoid k)], [(0, -k/2)]⟩

/-- The word of the line from `0`, read in the left pocket of the other line with the target `1`. -/
def far (k ρ : ℝ) : Word := ⟨[(0, ρ), (-1, k - 4 - ρ)], [(0, -k/2)]⟩

variable {k ρ : ℝ}

theorem stp_valid (k ρ : ℝ) : (stp k ρ).valid := N7_1H.stepsOf_valid _ _

/-- A word with two marks on the left and one on the right. -/
def three (a b c : ℝ) : Word := ⟨[(0, a), (-1, b)], [(0, c)]⟩

theorem three_ordered (a b c : ℝ) : (three a b c).ordered := by
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Word.xL, three]
  · fin_cases i <;> simp [Word.xL, three]
  · fin_cases i; fin_cases j; exact le_rfl
  · fin_cases i; simp [Word.xR, three]

theorem three_cum_left (a b c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (three a b c).cum .left r = if r < 1 then a else a + b := by
  rw [N14_1.cum_list']
  change (if |(0 : ℝ)| ≤ r then a else 0) + ((if |(-1 : ℝ)| ≤ r then b else 0) + 0) = _
  rw [abs_zero, abs_neg, abs_one, ite_eq_left hr, add_zero]
  by_cases h : r < 1
  · rw [ite_eq_right (not_le.2 h), ite_eq_left h, add_zero]
  · rw [ite_eq_left (not_lt.1 h), ite_eq_right h]

theorem three_cum_right (a b c : ℝ) {r : ℝ} (hr : 0 ≤ r) : (three a b c).cum .right r = c := by
  rw [N14_1.cum_list']
  change (if |(0 : ℝ)| ≤ r then c else 0) + 0 = _
  rw [abs_zero, ite_eq_left hr, add_zero]

theorem three_marks (a b c : ℝ) : (three a b c).marks = {0, -1} := by
  ext x
  rw [N7_1H.mem_marks]
  simp [three]
  tauto

theorem three_heights (a b c : ℝ) {x : ℝ} (h0 : x ≠ 0) :
    (three a b c).heights k x = if x < 0 then
      (if x < -1 then -lam k * (1 + (a + b)) else -lam k * (1 + a)) else lam k * (1 + c) := by
  rw [N7_1H.heights_eq]
  change (if x < 0 then -(π / √k) * (1 + ((if x < 0 then a else 0) + ((if x < -1 then b else 0) + 0)))
    else π / √k * (1 + ((if 0 ≤ x then c else 0) + 0))) = _
  rw [add_zero, add_zero, show lam k = π / √k from rfl]
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    split_ifs <;> ring
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.le), ite_eq_left h.le]

theorem near_eq (k ρ : ℝ) : near k ρ = three (avoid k) (ρ - avoid k) (-k/2) := rfl
theorem far_eq (k ρ : ℝ) : far k ρ = three ρ (k - 4 - ρ) (-k/2) := rfl
theorem outgoing_eq (k : ℝ) : outgoing k = three (avoid k) (-k/2) (-k/2) := rfl

theorem stp_value (k ρ : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (stp k ρ).value y = if y < 0 then -lam k * (1 + ρ) else lam k * (1 + -k/2) :=
  heights_adjacent k ρ (-k/2) hy

theorem base_cum (hk : 0 < k) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ((stp k ρ).word k 0 0).cum s r = s.select ρ (-k/2) := by
  have h := (N7_1N.norm_word hk (N3_2.ordered_adj ρ (-k/2))).2.1 s r
  exact h.trans (N3_2.cum_adjacent_side _ _ _ hr)

theorem shift_cum (hk : 0 < k) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ((stp k ρ).word k 1 0).cum s r = (near k ρ).cum s r := by
  have h := line_cum (l := ρ) (m := -k/2) hk one_pos s hr
  refine h.trans ?_
  rw [near_eq]
  cases s
  · rw [twoStep_cum_left one_pos hr, three_cum_left _ _ _ hr]
    unfold avoid
    by_cases h1 : r < 1
    · rw [ite_eq_left h1, ite_eq_right (not_le.2 h1)]; ring
    · rw [ite_eq_right h1, ite_eq_left (not_lt.1 h1)]; ring
  · rw [twoStep_cum_right one_pos hr, three_cum_right _ _ _ hr]
    split_ifs <;> ring

theorem base_law (hk : 0 < k) : chordal k ((stp k ρ).word k 0 0) = adjLaw k ρ (-k/2) :=
  N14_1.chordal_eq_of_cum hk (N5_2.word_ordered _ _ _ _) (N3_2.ordered_adj _ _) fun s r hr => by
    rw [base_cum hk s hr, N3_2.cum_adjacent_side _ _ _ hr]

theorem shift_law' (hk : 0 < k) : chordal k ((stp k ρ).word k 1 0) = chordal k (near k ρ) :=
  N14_1.chordal_eq_of_cum hk (N5_2.word_ordered _ _ _ _) (three_ordered _ _ _) fun s _ hr =>
    shift_cum hk s hr

theorem base_legal (hk : flowing k) (hρ : -2 < ρ) : ((stp k ρ).word k 0 0).legal :=
  ⟨N5_2.word_ordered _ _ _ _, fun s r hr => by
    rw [base_cum hk.1 s hr]
    have := hk.2
    cases s
    · exact hρ
    · show -2 < -k/2
      linarith⟩

theorem shift_legal (hk : flowing k) (hρ : -2 < ρ) : ((stp k ρ).word k 1 0).legal :=
  ⟨N5_2.word_ordered _ _ _ _, fun s r hr => by
    rw [shift_cum hk.1 s hr, near_eq]
    have h1 := hk.1
    have h2 := hk.2
    cases s
    · rw [three_cum_left _ _ _ hr]
      unfold avoid
      split_ifs <;> linarith
    · rw [three_cum_right _ _ _ hr]
      linarith⟩

variable {p : Pocket} {c : Curve}

theorem atReal_mark {x : ℝ} (h : p.chart (realPt p.side.sign) = realPt x) :
    p.atReal (p.side.sign * 1) = x := by
  rw [mul_one, Pocket.atReal, h]
  rfl

/-- **The word of the right pocket of the line from `0`.** -/
theorem out_word (hk : flowing k) (hρ : -2 < ρ) (hp : p.ofChord c) (hs : p.side = .right)
    (hpos : ∀ x ∈ p.side.ray, 0 < p.atReal x) (h1 : p.atReal (p.side.sign * 1) = 1 - 0) :
    FlankWord p.side.opp 1 (pword hp ((stp k ρ).word k 0 0) k 1) ∧
    chordal k (pword hp ((stp k ρ).word k 0 0) k 1) = chordal k (outgoing k) := by
  have hb := stp_valid k ρ
  have hF := pword_flank hp hk.1 hb 0 0 one_pos h1 fun s x hx _ => by
    exact (shift_legal hk hρ).2 s |x| (abs_nonneg _)
  refine ⟨hF, N14_1.chordal_eq_of_cum hk.1 (N5_2.word_ordered _ _ _ _) (three_ordered _ _ _)
    fun s r hr => ?_⟩
  rw [outgoing_eq]
  have hsign : p.side.sign = 1 := by rw [hs]; rfl
  cases s
  · rw [three_cum_left _ _ _ hr]
    by_cases hr1 : r < 1
    · have hz : Side.left.sign * r + p.side.sign * 1 ∈ p.side.ray := by
        show 0 < p.side.sign * (Side.left.sign * r + p.side.sign * 1)
        rw [hsign, show Side.left.sign = -1 from rfl]
        linarith
      obtain ⟨h2, h3⟩ := pword_cum hp hk.1 hb 0 0 one_pos h1 hr hz
      have h4 := hpos _ hz
      rw [h3, shift_cum hk.1 _ h2, near_eq, three_cum_left _ _ _ h2, ite_eq_left hr1, ite_eq_left]
      rw [show Side.left.sign = -1 from rfl] at h4 ⊢
      linarith
    · rw [ite_eq_right hr1]
      push Not at hr1
      have hopp : p.side.opp = .left := by rw [hs]; rfl
      rw [hopp] at hF
      have h2 : (pword hp ((stp k ρ).word k 0 0) k 1).cum .left r =
          (pword hp ((stp k ρ).word k 0 0) k 1).cum .left 1 := by
        rw [N14_1.cum_list', N14_1.cum_list']
        refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
        have h5 := hF.far m.1 ⟨m.2, hm⟩
        rw [ite_eq_left h5, ite_eq_left (h5.trans hr1)]
      rw [h2, hF.at_edge]
      unfold avoid
      ring
  · have hz : Side.right.sign * r + p.side.sign * 1 ∈ p.side.ray := by
      show 0 < p.side.sign * (Side.right.sign * r + p.side.sign * 1)
      rw [hsign, show Side.right.sign = 1 from rfl]
      linarith
    obtain ⟨h2, h3⟩ := pword_cum hp hk.1 hb 0 0 one_pos h1 hr hz
    rw [h3, shift_cum hk.1 _ h2, near_eq, three_cum_right _ _ _ h2, three_cum_right _ _ _ hr]

/-- **The word of the left pocket of the line from `1`, with the target `1`.** -/
theorem far_word (hk : flowing k) (hρ : -2 < ρ) (hp : p.ofChord c) (hs : p.side = .left)
    (h1 : p.atReal (p.side.sign * 1) = 0 - 1) :
    FlankWord p.side.opp 1 (pword hp ((stp k ρ).word k 1 0) k 1) ∧
    Turned k (pword hp ((stp k ρ).word k 1 0) k 1) (far k ρ) := by
  have hb := stp_valid k ρ
  have hF := pword_flank hp hk.1 hb 1 0 one_pos h1 fun s x hx _ => by
    exact (base_legal hk hρ).2 s |x| (abs_nonneg _)
  refine ⟨hF, ?_, ?_⟩
  · intro x hx
    rw [far_eq, three_marks] at hx
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have hne : x + 1 ≠ 0 := fun h => hx1 (by linarith)
    have hsign : p.side.sign = -1 := by rw [hs]; rfl
    have hval := pst_valid hp ((stp k ρ).word k 1 0) k
    set y := 1 - (x + 1)⁻¹ with hy
    -- the limits of the pocket data
    have hlim : limL (pst hp ((stp k ρ).word k 1 0) k).value (y + p.side.sign * 1) =
          limR (pst hp ((stp k ρ).word k 1 0) k).value (y + p.side.sign * 1) ∧
        limR (pst hp ((stp k ρ).word k 1 0) k).value (y + p.side.sign * 1) =
          if x < -1 then -lam k else if x < 0 then -lam k * (1 + ρ) else lam k * (1 + -k/2) := by
      have e : y + p.side.sign * 1 = -(x + 1)⁻¹ := by rw [hsign, hy]; ring
      rw [e]
      by_cases hx2 : x < -1
      · have hpos : 0 < -(x + 1)⁻¹ := by
          rw [neg_pos, inv_lt_zero]; linarith
        have hev : ∀ᶠ z in 𝓝 (-(x + 1)⁻¹), (pst hp ((stp k ρ).word k 1 0) k).value z = -lam k := by
          filter_upwards [Ioi_mem_nhds hpos] with z hz
          have : z ∉ p.side.ray := by
            rw [hs]
            exact not_lt.2 (by show (-1 : ℝ) * z ≤ 0; have : 0 < z := hz; linarith)
          show (if z ∈ p.side.ray then _ else _) = _
          rw [ite_eq_right this, hsign]
          ring
        rw [limL_eq (hev.filter_mono nhdsWithin_le_nhds),
          limR_eq (hev.filter_mono nhdsWithin_le_nhds), ite_eq_left hx2]
        exact ⟨rfl, rfl⟩
      · have hx3 : -1 < x := lt_of_le_of_ne (not_lt.1 hx2) (Ne.symm hx1)
        have hneg : -(x + 1)⁻¹ < 0 := by
          rw [neg_lt_zero, inv_pos]; linarith
        have hray : -(x + 1)⁻¹ ∈ p.side.ray := by
          rw [hs]
          show 0 < (-1 : ℝ) * _
          linarith
        have hm := (atReal_mono hp)
        have h1' : p.atReal (-1) = -1 := by
          rw [hsign] at h1
          simpa using h1
        have hr1 : (-1 : ℝ) ∈ p.side.ray := by rw [hs]; show 0 < (-1 : ℝ) * -1; norm_num
        obtain ⟨l1, l2⟩ := pst_lims hp hk.1 hb 1 0 hray
        rw [zero_mul, add_zero] at l1 l2
        rw [l1, l2]
        by_cases hx4 : x < 0
        · have h5 : p.atReal (-(x + 1)⁻¹) + 1 < 0 := by
            have h6 : -(x + 1)⁻¹ < -1 := by
              rw [neg_lt_neg_iff, one_lt_inv₀ (by linarith)]; linarith
            have := hm hray hr1 h6
            rw [h1'] at this
            linarith
          have hev : ∀ᶠ z in 𝓝 (p.atReal (-(x + 1)⁻¹) + 1), (stp k ρ).value z = -lam k * (1 + ρ) := by
            filter_upwards [Iio_mem_nhds h5] with z hz
            exact (stp_value k ρ (ne_of_lt hz)).trans (ite_eq_left hz)
          rw [limL_eq (hev.filter_mono nhdsWithin_le_nhds),
            limR_eq (hev.filter_mono nhdsWithin_le_nhds), ite_eq_right hx2, ite_eq_left hx4]
          exact ⟨rfl, rfl⟩
        · have hx5 : 0 < x := lt_of_le_of_ne (not_lt.1 hx4) (Ne.symm hx0)
          have h5 : 0 < p.atReal (-(x + 1)⁻¹) + 1 := by
            have h6 : -1 < -(x + 1)⁻¹ := by
              rw [neg_lt_neg_iff, inv_lt_one₀ (by linarith)]; linarith
            have := hm hr1 hray h6
            rw [h1'] at this
            linarith
          have hev : ∀ᶠ z in 𝓝 (p.atReal (-(x + 1)⁻¹) + 1),
              (stp k ρ).value z = lam k * (1 + -k/2) := by
            filter_upwards [Ioi_mem_nhds h5] with z hz
            exact (stp_value k ρ (ne_of_gt hz)).trans (ite_eq_right (not_lt.2 (le_of_lt hz)))
          rw [limL_eq (hev.filter_mono nhdsWithin_le_nhds),
            limR_eq (hev.filter_mono nhdsWithin_le_nhds), ite_eq_right hx2, ite_eq_right hx4]
          exact ⟨rfl, rfl⟩
    have hmk : y ∉ (pword hp ((stp k ρ).word k 1 0) k 1).marks := by
      rw [pword, word_marks hval]
      push Not
      refine ⟨fun h => ?_, hlim.1⟩
      have h2 : (x + 1)⁻¹ = 1 := by linarith
      rw [inv_eq_one] at h2
      exact hx0 (by linarith)
    refine ⟨hx1, hmk, ?_⟩
    rw [far_eq, three_heights _ _ _ hx0]
    have h7 := word_heights hk.1 hval (p.side.sign * 1) 0 hmk
    rw [zero_mul, add_zero, hlim.2] at h7
    rw [show (pword hp ((stp k ρ).word k 1 0) k 1) =
      (pst hp ((stp k ρ).word k 1 0) k).word k (p.side.sign * 1) 0 from rfl, h7]
    by_cases hx2 : x < -1
    · rw [ite_eq_left hx2, ite_eq_left hx2, ite_eq_left hx2, ite_eq_left (by linarith)]
      have hs0 : √k ≠ 0 := (Real.sqrt_pos.2 hk.1).ne'
      have hs2 : √k ^ 2 = k := Real.sq_sqrt hk.1.le
      have e1 : lam k = π / √k := rfl
      have e2 : chi k = 2 / √k - √k / 2 := rfl
      rw [e1, e2]
      field_simp
      rw [hs2]
      ring
    · rw [ite_eq_right hx2, ite_eq_right hx2, ite_eq_right hx2, add_zero]
  · intro x hx1 hx
    rw [far_eq, three_marks] at hx
    rcases hx with rfl | rfl
    · refine Or.inl ?_
      norm_num
    · exact absurd hx1 (lt_irrefl _)

end IGBlueprint.Lib.N15_8Fin
