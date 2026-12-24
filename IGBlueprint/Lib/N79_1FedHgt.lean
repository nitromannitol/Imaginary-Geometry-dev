import IGBlueprint.Lib.N79_1FedCap
import IGBlueprint.Lib.N24_1OpeningGeom
import IGBlueprint.Lib.N29_1OpeningBase

/-!
# `follows_edge` of node 79.1: the data of the word of an opening

`cap_heights`: the data of the word of the opening of a circle word of one force, at a real point `x` of the cap, in terms of the height
`(o.lift x).im` of `x` on the cover.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint

variable {q w v ρ : ℝ} {o : Opening}

/-- The two sides of the cap on the cover. -/
theorem cap_side (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) {x : ℝ} (hx : |x| < 3 * o.R) :
    (o.lift x).im - o.a.w ∈ Ioo (o.pivot - fullTurn) o.pivot ∧ (x < 0 → (o.lift x).im < o.a.w) ∧ (0 < x → o.a.w < (o.lift x).im) := by
  obtain ⟨h1, h2, h3⟩ := N24_1.opening_real_gap o hR hz
  have hx' := abs_lt.1 hx
  have h0 : (0 : ℝ) ∈ Ioo (-(3 * o.R)) (3 * o.R) := ⟨by linarith, by linarith⟩
  refine ⟨h3 x hx', fun h => ?_, fun h => ?_⟩
  · have := h1 hx' h0 h
    simp only [h2] at this; linarith
  · have := h1 h0 hx' h
    simp only [h2] at this; linarith

/-- The word of the opening. -/
theorem open_word (ha : o.a = CircleWord.reciprocal w v ρ) : ∃ m : ℝ, m = (o.inv (cis v)).re ∧
    (o.pivot < v + 2 * π - w → o.word = ⟨[(m, ρ)], []⟩) ∧ (v + 2 * π - w < o.pivot → o.word = ⟨[], [(m, ρ)]⟩) := by
  obtain ⟨a, z, R, y⟩ := o
  subst ha
  refine ⟨_, rfl, fun h => ?_, fun h => ?_⟩
  · have hg : ∀ i : (CircleWord.reciprocal w v ρ).Idx, (CircleWord.reciprocal w v ρ).gap i = v + 2 * π - w := fun i => by
      have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      subst hi
      show v + 2 * π * ((1 : ℤ) : ℝ) - w = _
      push_cast; ring
    unfold Opening.word
    simp only [hg, h, not_lt.2 h.le, decide_true, decide_false, List.filter_true, List.filter_false, List.map_nil]
    rfl
  · have hg : ∀ i : (CircleWord.reciprocal w v ρ).Idx, (CircleWord.reciprocal w v ρ).gap i = v + 2 * π - w := fun i => by
      have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      subst hi
      show v + 2 * π * ((1 : ℤ) : ℝ) - w = _
      push_cast; ring
    unfold Opening.word
    simp only [hg, h, not_lt.2 h.le, decide_true, decide_false, List.filter_true, List.filter_false, List.map_nil]
    rfl

theorem heights_left (m x : ℝ) : (⟨[(m, ρ)], []⟩ : Word).heights q x = if x < 0 then -(lam q * (1 + if x < m then ρ else 0)) else lam q := by
  unfold Word.heights InteractingSLE.forceBoundaryData
  by_cases hx : x < 0
  · rw [ite_eq_left hx, ite_eq_left hx]
    have : (∑ i ∈ Finset.univ.filter fun i : Fin (⟨[(m, ρ)], []⟩ : Word).left.length => x < (⟨[(m, ρ)], []⟩ : Word).xL i,
        (⟨[(m, ρ)], []⟩ : Word).ρL i) = if x < m then ρ else 0 := by
      rw [Finset.sum_filter]
      exact Fin.sum_univ_one _
    rw [this]; unfold lam InteractingSLE.sleLambda; ring
  · rw [ite_eq_right hx, ite_eq_right hx]
    have : (∑ i ∈ Finset.univ.filter fun i : Fin (⟨[(m, ρ)], []⟩ : Word).right.length => (⟨[(m, ρ)], []⟩ : Word).xR i ≤ x,
        (⟨[(m, ρ)], []⟩ : Word).ρR i) = 0 := by
      rw [Finset.sum_filter]
      exact Fin.sum_univ_zero _
    rw [this]; unfold lam InteractingSLE.sleLambda; ring

theorem heights_right (m x : ℝ) : (⟨[], [(m, ρ)]⟩ : Word).heights q x = if x < 0 then -lam q else lam q * (1 + if m ≤ x then ρ else 0) := by
  unfold Word.heights InteractingSLE.forceBoundaryData
  by_cases hx : x < 0
  · rw [ite_eq_left hx, ite_eq_left hx]
    have : (∑ i ∈ Finset.univ.filter fun i : Fin (⟨[], [(m, ρ)]⟩ : Word).left.length => x < (⟨[], [(m, ρ)]⟩ : Word).xL i,
        (⟨[], [(m, ρ)]⟩ : Word).ρL i) = 0 := by
      rw [Finset.sum_filter]
      exact Fin.sum_univ_zero _
    rw [this]; unfold lam InteractingSLE.sleLambda; ring
  · rw [ite_eq_right hx, ite_eq_right hx]
    have : (∑ i ∈ Finset.univ.filter fun i : Fin (⟨[], [(m, ρ)]⟩ : Word).right.length => (⟨[], [(m, ρ)]⟩ : Word).xR i ≤ x,
        (⟨[], [(m, ρ)]⟩ : Word).ρR i) = if m ≤ x then ρ else 0 := by
      rw [Finset.sum_filter]
      exact Fin.sum_univ_one _
    rw [this]; unfold lam InteractingSLE.sleLambda; ring

theorem marks_left (m : ℝ) : (⟨[(m, ρ)], []⟩ : Word).marks ⊆ {0, m} := by
  rintro x (h | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact .inl h
  · right
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    subst hi; rfl
  · exact i.elim0

theorem marks_right (m : ℝ) : (⟨[], [(m, ρ)]⟩ : Word).marks ⊆ {0, m} := by
  rintro x (h | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact .inl h
  · exact i.elim0
  · right
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    subst hi; rfl

/-- **The data of the word of the opening.** -/
theorem cap_heights (ha : o.a = CircleWord.reciprocal w v ρ) (hv : o.valid) (hg : v + 2 * π - w ∈ Icc 0 (2 * π)) {x : ℝ} (hx0 : x ≠ 0)
    (hx : |x| < 3 * o.R) (h1 : (o.lift x).im ≠ v) (h2 : (o.lift x).im ≠ v + 2 * π) :
    x ∉ o.word.marks ∧ o.word.heights q x = if x < 0 then (if v < (o.lift x).im then -lam q else -(lam q * (1 + ρ)))
      else if (o.lift x).im < v + 2 * π then lam q else lam q * (1 + ρ) := by
  have hR := hv.2.1
  have hz := hv.2.2.1
  have hzp : 0 < o.z.im := by linarith
  have haw : o.a.w = w := by rw [ha]; rfl
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := cap_side hR hz hx
  obtain ⟨hp1, -⟩ := N24_1.opening_pivot_spec o hzp
  obtain ⟨-, hf, -⟩ := N24_1.opening_real_arguments o hR hz x (abs_lt.1 hx)
  have hinv := (N29_1.opening_inv_f_real o hzp x).2
  set β := (o.lift x).im with hβ
  rw [haw] at b1 b2 b3 b4
  have hT : fullTurn = 2 * π := rfl
  rw [hT] at b1 hp1
  have hne : v + 2 * π - w ≠ o.pivot := by
    intro h
    have hi : ∃ i : o.a.Idx, o.a.gap i = v + 2 * π - w := by
      rw [ha]
      refine ⟨(0 : Fin 1), ?_⟩
      show v + 2 * π * ((1 : ℤ) : ℝ) - w = _
      push_cast; ring
    obtain ⟨i, hi⟩ := hi
    exact N24_1.gap_ne_pivot_of_valid hv i (hi.trans h)
  have hper : ∀ t : ℝ, cis (t + 2 * π) = cis t := fun t => by
    unfold cis
    rw [show (((t + 2 * π : ℝ)) : ℂ) * Complex.I = (t : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  set F : ℝ → ℝ := fun θ => o.z.re + o.z.im * Real.cot ((o.pivot - θ) / 2) with hF
  obtain ⟨mono1, mono2⟩ := N24_1.strictMonoOn_cot_neg o hzp
  -- the mark
  obtain ⟨m, hm, hwL, hwR⟩ := open_word ha
  have hmF : m = F (v + 2 * π - w) := by
    have h := N24_1.inv_cis_eq_cot o hzp (θ := v + 2 * π - w) hg hne
    rw [haw, show w + (v + 2 * π - w) = v + 2 * π by ring, hper] at h
    rw [hm, h, Complex.ofReal_re]
  -- the point
  have hxF : ∀ θ : ℝ, θ ∈ Icc 0 (2 * π) → θ ≠ o.pivot → cis (w + θ) = cis β → x = F θ := by
    intro θ h3 h4 h5
    have h := N24_1.inv_cis_eq_cot o hzp h3 h4
    rw [haw, h5, ← hf, hinv] at h
    exact_mod_cast h
  rcases lt_or_gt_of_ne hx0 with hn | hpos
  · -- the left side
    have h3 := b3 hn
    have hxe : x = F (β - w + 2 * π) := hxF _ ⟨by linarith [hp1.1], by linarith⟩ (by linarith) (by
      rw [show w + (β - w + 2 * π) = β + 2 * π by ring, hper])
    rw [ite_eq_left hn]
    rcases lt_or_gt_of_ne hne with h4 | h4
    · -- the mark is on the right
      have hm0 : 0 ≤ m := by
        have h0 : (0 : ℝ) = F 0 := by
          show 0 = o.z.re + o.z.im * Real.cot ((o.pivot - 0) / 2)
          rw [sub_zero]; exact (N24_1.location_zero_val o hzp).symm
        rw [hmF, h0]
        exact mono1.monotoneOn ⟨le_rfl, hp1.1⟩ ⟨hg.1, h4⟩ hg.1
      rw [hwR h4, heights_right, ite_eq_left hn, ite_eq_left (by linarith)]
      refine ⟨fun h => ?_, rfl⟩
      rcases marks_right m h with h | h
      · exact hx0 h
      · rw [h] at hn; linarith
    · rw [hwL h4, heights_left, ite_eq_left hn]
      have hiff : (x < m ↔ β < v) ∧ x ≠ m := by
        rw [hxe, hmF]
        have a1 : β - w + 2 * π ∈ Ioc o.pivot fullTurn := ⟨by linarith, by rw [hT]; linarith⟩
        have a2 : v + 2 * π - w ∈ Ioc o.pivot fullTurn := ⟨h4, by rw [hT]; exact hg.2⟩
        refine ⟨⟨fun h => ?_, fun h => mono2 a1 a2 (by linarith)⟩, fun h => ?_⟩
        · have := (mono2.lt_iff_lt a1 a2).1 h; linarith
        · have := mono2.injOn a1 a2 h
          exact h1 (by linarith)
      refine ⟨fun h => ?_, ?_⟩
      · rcases marks_left m h with h | h
        · exact hx0 h
        · exact hiff.2 h
      · by_cases h5 : v < β
        · rw [ite_eq_left h5, ite_eq_right fun h => absurd (hiff.1.1 h) (not_lt.2 h5.le)]; ring
        · rw [ite_eq_right h5, ite_eq_left (hiff.1.2 (lt_of_le_of_ne (not_lt.1 h5) h1))]
  · -- the right side
    have h3 := b4 hpos
    have hn : ¬ x < 0 := not_lt.2 hpos.le
    have hxe : x = F (β - w) := hxF _ ⟨by linarith, by linarith [hp1.2]⟩ (by linarith) (by rw [show w + (β - w) = β by ring])
    rw [ite_eq_right hn]
    rcases lt_or_gt_of_ne hne with h4 | h4
    · rw [hwR h4, heights_right, ite_eq_right hn]
      have a1 : β - w ∈ Ico 0 o.pivot := ⟨by linarith, b2⟩
      have a2 : v + 2 * π - w ∈ Ico 0 o.pivot := ⟨hg.1, h4⟩
      have hne' : x ≠ m := by
        rw [hxe, hmF]
        intro h
        have := mono1.injOn a1 a2 h
        exact h2 (by linarith)
      refine ⟨fun h => ?_, ?_⟩
      · rcases marks_right m h with h | h
        · exact hx0 h
        · exact hne' h
      · by_cases h5 : β < v + 2 * π
        · have h6 : x < m := by rw [hxe, hmF]; exact mono1 a1 a2 (by linarith)
          rw [ite_eq_left h5, ite_eq_right (not_le.2 h6)]; ring
        · have h6 : m < x := by rw [hxe, hmF]; exact mono1 a2 a1 (by linarith [lt_of_le_of_ne (not_lt.1 h5) (Ne.symm h2)])
          rw [ite_eq_right h5, ite_eq_left h6.le]
    · have hm0 : m ≤ 0 := by
        have h0 : (0 : ℝ) = F fullTurn := by
          show 0 = o.z.re + o.z.im * Real.cot ((o.pivot - fullTurn) / 2)
          rw [hT, show (o.pivot - 2 * π) / 2 = o.pivot / 2 - π by ring, N24_1.cot_sub_pi_local]
          exact (N24_1.location_zero_val o hzp).symm
        rw [hmF, h0]
        exact mono2.monotoneOn ⟨h4, by rw [hT]; exact hg.2⟩ ⟨by rw [hT]; exact hp1.2, le_rfl⟩ (by rw [hT]; exact hg.2)
      rw [hwL h4, heights_left, ite_eq_right hn, ite_eq_left (by linarith)]
      refine ⟨fun h => ?_, rfl⟩
      rcases marks_left m h with h | h
      · exact hx0 h
      · rw [h] at hpos; linarith

end IGBlueprint.Lib.N79_1Fed
