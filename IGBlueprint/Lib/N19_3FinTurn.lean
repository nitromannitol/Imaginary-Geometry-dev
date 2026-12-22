import IGBlueprint.Lib.N19_3FinDefs
import IGBlueprint.Lib.N9_4FinTgt

/-!
# Node 19.3: the word of the arc from the other target

`turn_cum`: the word of the reflected arc of `v`, seen from the other target, has the cumulatives of the word of the
arc of its mate `w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_1Fin (dual_pos' lam_pos chi_crit)
open IGBlueprint.Lib.N19_1Cor InteractingSLE
open IGBlueprint.Lib.N15_8Fin (Turned)
open IGBlueprint.Lib.N9_4Fin (tgt turned_tgt tgt_ordered)

variable {K : ℝ} {w v : Word}

/-- The heights of the word of the arc. -/
theorem arc_height (hK : 0 < K) {y : ℝ} (hy : y ∉ (arcW K w 1).marks) (hy' : y ∉ (pastS K w 1).changes) :
    (arcW K w 1).heights (dual K) y = (pastS K w 1).value y + sleLambda K * (1 + crit K / 2) := by
  have h := N5_2Fin.word_heights (dual_pos' hK) (pastS_valid (K := K) (w := w) (x := 1)) 0 (π / 2) hy
  have h1 : N5_2Fin.limR (pastS K w 1).value (y + 0) = (pastS K w 1).value y := by
    rw [add_zero]
    exact N5_2Fin.limR_eq (nhdsWithin_le_nhds (pastS_valid (K := K) (w := w) (x := 1) y hy'))
  rw [h1] at h
  refine h.trans ?_
  congr 1
  exact half_angle hK

/-- Equal heights at a point off the marks give equal cumulatives there. -/
theorem cum_of_heights {k : ℝ} (hk : 0 < k) (hw : w.ordered) (hv : v.ordered) {y : ℝ} (h1 : y ∉ w.marks)
    (h2 : y ∉ v.marks) (h : w.heights k y = v.heights k y) {s : Side} (hy : y ∈ s.ray) :
    w.cum s |y| = v.cum s |y| := by
  have hl : lam k ≠ 0 := (N14_1.lam_pos' hk).ne'
  rw [N14_1.heights_of_unmarked_cum hw k h1, N14_1.heights_of_unmarked_cum hv k h2] at h
  cases s
  · have : y < 0 := N19_1Rep.ray_left.1 hy
    rw [ite_eq_left this, ite_eq_left this] at h
    have := mul_left_cancel₀ (neg_ne_zero.2 hl) h
    linarith
  · have : ¬ y < 0 := not_lt.2 (N19_1Rep.ray_right.1 hy).le
    rw [ite_eq_right this, ite_eq_right this] at h
    have := mul_left_cancel₀ hl h
    linarith

/-- The heights of the word with the sides exchanged. -/
theorem heights_swap {k : ℝ} (hw : w.ordered) {u : ℝ} (hu : u ∉ w.swap.marks) :
    -u ∉ w.marks ∧ w.swap.heights k u = -w.heights k (-u) := by
  have h1 : -u ∉ w.marks := fun h => hu (by
    have := N15_3.marks_swap (w := w.swap) (y := -u) (by rwa [swap_swap])
    rwa [neg_neg] at this)
  have h0 : u ≠ 0 := fun h => hu (Or.inl h)
  refine ⟨h1, ?_⟩
  rw [N14_1.heights_of_unmarked_cum (N15_3.ordered_swap hw) k hu, N14_1.heights_of_unmarked_cum hw k h1, abs_neg,
    cum_swap, cum_swap]
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [ite_eq_left h, ite_eq_right (show ¬ -u < 0 by linarith)]
    show -lam k * (1 + w.cum .right |u|) = -(lam k * (1 + w.cum .right |u|)); ring
  · rw [ite_eq_right (show ¬ u < 0 by linarith), ite_eq_left (show -u < 0 by linarith)]
    show lam k * (1 + w.cum .left |u|) = -(-lam k * (1 + w.cum .left |u|)); ring

/-- The word of the arc of `v`, reflected and seen from the other target. -/
def turned (K : ℝ) (v : Word) : Word := tgt (dual K) (arcW K v 1).swap

theorem arcW_ordered : (arcW K w 1).ordered := N5_2.word_ordered _ _ _ _

theorem turned_ordered : (turned K v).ordered := tgt_ordered (N15_3.ordered_swap arcW_ordered)

theorem turned_turned (hK : 0 < K) : Turned (dual K) (arcW K v 1).swap (turned K v) :=
  turned_tgt (dual_pos' hK) (N15_3.ordered_swap arcW_ordered)

/-- **The heights agree off a finite set.** -/
theorem turn_heights (hK : 0 < K) (h : Mate K w v) : ∃ B : Set ℝ, B.Finite ∧ ∀ x ∉ B,
    x ∉ (turned K v).marks ∧ x ∉ (arcW K w 1).marks ∧
      (turned K v).heights (dual K) x = (arcW K w 1).heights (dual K) x := by
  obtain ⟨J, hJ, hrd⟩ := h.read
  have hi : ∀ S : Set ℝ, S.Finite → {x : ℝ | -(1 - (x + 1)⁻¹) ∈ S}.Finite := fun S hS => by
    refine hS.preimage fun x _ y _ hxy => ?_
    have h1 : (x + 1)⁻¹ = (y + 1)⁻¹ := by
      have : -(1 - (x + 1)⁻¹) = -(1 - (y + 1)⁻¹) := hxy
      linarith
    linarith [inv_injective h1]
  refine ⟨(turned K v).marks ∪ (arcW K w 1).marks ∪ ((pastS K w 1).changes : Set ℝ) ∪
      {x : ℝ | -(1 - (x + 1)⁻¹) ∈ ((pastS K v 1).changes : Set ℝ)} ∪ (fun x : ℝ => x + 1) ⁻¹' J ∪
      (fun x : ℝ => -(x + 1)) ⁻¹' J, ?_, fun x hx => ?_⟩
  · refine ((((((N5_3.marks_finite _).union (N5_3.marks_finite _)).union (Finset.finite_toSet _)).union
      (hi _ (Finset.finite_toSet _))).union (hJ.preimage (fun x _ y _ hxy => ?_))).union
      (hJ.preimage (fun x _ y _ hxy => ?_)))
    · exact add_right_cancel hxy
    · exact add_right_cancel (neg_injective hxy)
  · simp only [mem_union, not_or, mem_preimage, mem_ofPred_eq, Finset.mem_coe] at hx
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hx
    refine ⟨h1, h2, ?_⟩
    obtain ⟨hx1, hu, hd⟩ := (turned_turned hK).data x h1
    obtain ⟨g1, g2⟩ := heights_swap (k := dual K) (arcW_ordered (K := K) (w := v)) hu
    have hp : 2 * π * chi (dual K) = 2 * ((crit K + 2) * sleLambda K) := by
      rw [← chi_crit hK, mul_assoc]
    have hne : x + 1 ≠ 0 := fun h => hx1 (by linarith)
    have e1 : -(1 - (x + 1)⁻¹) + 1⁻¹ = (x + 1)⁻¹ := by rw [inv_one]; ring
    have e2 : x + 1⁻¹ = x + 1 := by rw [inv_one]
    rw [hd, g2, arc_height hK g1 h4, arc_height hK h2 h3]
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · have hn : (x + 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
      rw [ite_eq_left hlt, hp, past_far hK h.fillR.1.1 (by linarith [e1] : -(1 - (x + 1)⁻¹) < -1⁻¹),
        past_far hK h.fillL.1.1 (by rw [inv_one]; exact hlt : x < -1⁻¹), e1, e2, inv_inv,
        hrd .right (-(x + 1)) (by linarith) h6, inv_neg]
      ring
    · have hn : 0 < (x + 1)⁻¹ := inv_pos.2 (by linarith)
      rw [ite_eq_right (not_lt.2 hgt.le), past_near hK h.fillR.1.1 (by linarith [e1] : -1⁻¹ < -(1 - (x + 1)⁻¹)) h4,
        past_near hK h.fillL.1.1 (by rw [inv_one]; exact hgt : -1⁻¹ < x) h3, e1, e2, inv_inv,
        hrd .left (x + 1) (by linarith) h5]
      ring

/-- **The cumulatives agree.** -/
theorem turn_cum (hK : 0 < K) (h : Mate K w v) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (turned K v).cum s r = (arcW K w 1).cum s r := by
  obtain ⟨B, hB, hBh⟩ := turn_heights hK h
  have hs : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have hs0 : s.sign ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have h1 : ∀ᶠ z in 𝓝[>] r, s.sign * z ∉ B := by
    have h2 : ((fun z : ℝ => s.sign * z) ⁻¹' B \ {r})ᶜ ∈ 𝓝 r :=
      ((hB.preimage (mul_right_injective₀ hs0).injOn).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hzr hzm
    exact hz ⟨hzm, ne_of_gt hzr⟩
  obtain ⟨z, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := (((h1.and (N7_3Fin.cum_right_cont (turned_ordered (K := K) (v := v)) s r)).and
    (N7_3Fin.cum_right_cont (arcW_ordered (K := K) (w := w)) s r)).and self_mem_nhdsWithin).exists
  have hz : 0 < z := lt_of_le_of_lt hr h5
  obtain ⟨g1, g2, g3⟩ := hBh _ h2
  have h6 := cum_of_heights (dual_pos' hK) turned_ordered arcW_ordered g1 g2 g3 (s := s)
    (show 0 < s.sign * (s.sign * z) by rw [← mul_assoc, hs, one_mul]; exact hz)
  have h7 : |s.sign * z| = z := by
    rw [abs_mul, abs_of_pos hz]
    cases s <;> simp [Side.sign]
  rw [h7] at h6
  exact h3.symm.trans (h6.trans h4)

/-- **The two words have the same law.** -/
theorem turn_law (hK : 0 < K) (h : Mate K w v) :
    chordal (dual K) (turned K v) = chordal (dual K) (arcW K w 1) :=
  N14_1.chordal_eq_of_cum (dual_pos' hK) turned_ordered arcW_ordered fun s _ hr => turn_cum hK h s hr

end IGBlueprint.Lib.N19_3Fin
