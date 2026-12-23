import IGBlueprint.Lib.N27_1FinMatch
import IGBlueprint.Lib.N29_2OpeningChoice
import IGBlueprint.Lib.N24_1FinWord
import IGBlueprint.Lib.N25_6FinTrn
import IGBlueprint.Lib.N23_1TargetWindow
import IGBlueprint.Lib.N74_1Circle

/-!
# Node 27.1: the opening at a stopped tip

For a stopped ray whose other mark is separated from the tip there is a valid opening of the lifted
word at the tip whose test point lies on the unforced side (`exists_opening`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N24_1Fin

theorem cis_two_pi_sub {w x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) : cis (w - x) ≠ cis w := by
  intro h
  have h1 : cis (-x) = 1 := by
    have h2 : cis (w - x) = cis w * cis (-x) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2] at h
    have h3 : cis w ≠ 0 := Complex.exp_ne_zero _
    exact mul_left_cancel₀ h3 (by rw [h, mul_one])
  unfold cis at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have h2 : -x = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h3 : (-1 : ℝ) < n := by
    by_contra h4
    have h4 := not_lt.1 h4
    nlinarith [Real.pi_pos, hx.2]
  have h5 : (n : ℝ) < 0 := by
    by_contra h4
    have h4 := not_lt.1 h4
    nlinarith [Real.pi_pos, hx.1]
  have h6 : (-1 : ℤ) < n := by exact_mod_cast h3
  have h7 : n < (0 : ℤ) := by exact_mod_cast h5
  omega

theorem f_location {o : Opening} (hz : 0 < o.z.im) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) (i : o.a.Idx) :
    o.f ((o.location i : ℝ) : ℂ) = cis (o.a.v i) := by
  have h1 : (o.inv (cis (o.a.v i))).im = 0 := by
    rw [inv_eq o (hm i)]
    exact N23_1.im_mob_eq_zero (norm_pole hz) (Complex.norm_exp_ofReal_mul_I _)
  have h2 : ((o.location i : ℝ) : ℂ) = o.inv (cis (o.a.v i)) := Complex.ext rfl (by simp [h1])
  rw [h2, f_inv hz (hm i)]

theorem right_mark {o : Opening} (j) : ∃ i, Rt o i ∧ o.word.xR j = o.location i := by
  have h1 := List.get_mem o.word.right j
  obtain ⟨i, hi, he⟩ := List.mem_map.1 h1
  have h3 : o.a.gap i < o.pivot := by simpa using (List.mem_filter.1 hi).2
  refine ⟨i, h3, ?_⟩
  show (o.word.right.get j).1 = _
  rw [← he]

theorem left_mark {o : Opening} (j) : ∃ i, ¬ Rt o i ∧ o.word.xL j = o.location i := by
  have h1 := List.get_mem o.word.left j
  obtain ⟨i, hi, he⟩ := List.mem_map.1 h1
  refine ⟨i, fun h2 => ?_, ?_⟩
  · have h3 : o.pivot < o.a.gap i := by simpa using (List.mem_filter.1 hi).2
    exact lt_asymm h3 h2
  · show (o.word.left.get j).1 = _
    rw [← he]

theorem exists_opening {w x ρ : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hρ : -2 < ρ) :
    ∃ o : Opening, o.a = CircleWord.reciprocal w (w - x) ρ ∧ o.valid ∧ o.unforced ∧
      ∃ c > 0, Clear o.word c := by
  -- the pole avoids the mark for one of two points
  obtain ⟨z, hz1, hz⟩ : ∃ z : ℂ, z.im = 1 ∧ cis (w - x) ≠ cis w * star z / z := by
    by_contra h
    push Not at h
    have h1 := h Complex.I (by simp)
    have h2 := h (1 + Complex.I) (by simp)
    rw [h1] at h2
    have h3 : cis w ≠ 0 := Complex.exp_ne_zero _
    have hI : (1 + Complex.I : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this
    rw [mul_div_assoc, mul_div_assoc] at h2
    have h4 := mul_left_cancel₀ h3 h2
    rw [div_eq_div_iff Complex.I_ne_zero hI] at h4
    have h5 := congrArg Complex.im h4
    simp at h5
    norm_num at h5
  set a := CircleWord.reciprocal w (w - x) ρ with ha
  have hgap : ∀ i, a.gap i = 2 * π - x := fun i => by
    have hi : i = ⟨0, by simp [ha, CircleWord.reciprocal]⟩ := Fin.ext (by have := i.2; simp [ha, CircleWord.reciprocal] at this; omega)
    rw [hi]
    simp [ha, CircleWord.reciprocal, CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns]
    ring
  have hv : ∀ i, a.v i = w - x := fun i => by
    have hi : i = ⟨0, by simp [ha, CircleWord.reciprocal]⟩ := Fin.ext (by have := i.2; simp [ha, CircleWord.reciprocal] at this; omega)
    rw [hi]
    simp [ha, CircleWord.reciprocal, CircleWord.v]
  have haw : a.w = w := rfl
  let o₀ : Opening := ⟨a, z, 1 / 16, 0⟩
  open Classical in
  let x₀ : ℝ := if 2 * π - x < o₀.pivot then -(7 / 64) else 7 / 64
  let o : Opening := ⟨a, z, 1 / 16, x₀⟩
  have hpiv : o.pivot = o₀.pivot := rfl
  have hoz : 0 < o.z.im := by show 0 < z.im; rw [hz1]; exact one_pos
  have hm : ∀ i, cis (o.a.v i) ≠ o.poleImage := fun i => by
    show cis (a.v i) ≠ cis w * star z / z
    rw [hv]; exact hz
  have hleg : a.legal := by
    have hsum : ∀ (q : a.Idx → Prop) [DecidablePred q], -2 < ∑ i : a.Idx, if q i then a.ρ i else 0 := by
      intro q _
      have h1 : ∀ i : a.Idx, a.ρ i = ρ := fun i => by
        have hi : i = ⟨0, by simp [ha, CircleWord.reciprocal]⟩ := Fin.ext (by have := i.2; simp [ha, CircleWord.reciprocal] at this; omega)
        rw [hi]; simp [ha, CircleWord.reciprocal, CircleWord.ρ]
      have h2 : (Finset.univ : Finset a.Idx).card = 1 := by
        rw [Finset.card_univ]; show Fintype.card (Fin a.data.length) = 1
        rw [Fintype.card_fin]; simp [ha, CircleWord.reciprocal]
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 h2
      rw [hi₀, Finset.sum_singleton, h1]
      split_ifs <;> linarith
    refine ⟨⟨fun i j _ => by rw [hgap, hgap], fun i => ?_⟩, fun y _ => ⟨hsum _, hsum _⟩⟩
    rw [hgap]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsign := location_sign (o := o) hoz hm hleg.1
  have hloc0 : ∀ i, o.location i ≠ 0 := fun i h => by
    have h1 : o.f ((o.location i : ℝ) : ℂ) = cis (o.a.v i) := f_location hoz hm i
    rw [h, Complex.ofReal_zero, f_zero hoz] at h1
    have h2 : cis (a.v i) = cis w := h1.symm
    rw [hv] at h2
    exact cis_two_pi_sub hx h2
  have hx0 : x₀ ≠ 0 := by
    show (if _ then _ else _ : ℝ) ≠ 0
    split_ifs <;> norm_num
  have habs : |x₀| = 7 / 64 := by
    show |(if _ then _ else _ : ℝ)| = _
    split_ifs <;> norm_num
  have hunf : o.unforced := by
    intro i
    show (a.gap i < o₀.pivot → x₀ < 0) ∧ (o₀.pivot < a.gap i → 0 < x₀)
    rw [hgap]
    constructor <;> intro h
    · show (if _ then _ else _ : ℝ) < 0
      rw [ite_eq_left h]; norm_num
    · show (0 : ℝ) < if _ then _ else _
      rw [ite_eq_right (not_lt.2 h.le)]; norm_num
  have hR : ∀ j, ∃ i, Rt o i ∧ o.word.xR j = o.location i := fun j => right_mark j
  have hL : ∀ j, ∃ i, ¬ Rt o i ∧ o.word.xL j = o.location i := fun j => left_mark j
  refine ⟨o, rfl, ⟨hleg, by norm_num [o], ?_, hm, ?_, ?_⟩, hunf, ?_⟩
  · show 8 * (1 / 16 : ℝ) < z.im
    rw [hz1]; norm_num
  · show |x₀| ∈ _
    rw [habs]; show _ ∈ Ioo (3 * (1 / 16 : ℝ) / 2) (2 * (1 / 16)); constructor <;> norm_num
  · rintro (h | ⟨j, h⟩ | ⟨j, h⟩)
    · exact hx0 h
    · obtain ⟨i, hi, he⟩ := hL j
      have h1 : o.location i ≤ 0 := (hsign i).2 hi
      have h2 : ¬ o.a.gap i < o.pivot := hi
      have h3 : x₀ = o.location i := h.symm.trans he
      have h4 : o.pivot < o.a.gap i := lt_of_le_of_ne (not_lt.1 h2) fun h5 => hm i (by
        rw [← (pivot_spec o hoz).2]
        show cis (a.v i) = cis (a.w + o.pivot)
        rw [h5]; show _ = cis (a.w + a.gap i)
        rw [hgap, hv, haw]
        rw [show w + (2 * π - x) = (w - x) + 2 * π by ring]
        exact (N74_1Full.cis_add_two_pi _).symm)
      have h5 := (hunf i).2 h4
      have h5 : 0 < x₀ := h5
      linarith
    · obtain ⟨i, hi, he⟩ := hR j
      have h1 : 0 ≤ o.location i := (hsign i).1 hi
      have h3 : x₀ = o.location i := h.symm.trans he
      have h5 : x₀ < 0 := (hunf i).1 hi
      linarith
  · -- one mark, away from the origin
    have hidx : ∀ i j : o.a.Idx, i = j := fun i j => Fin.ext (by
      have h1 := i.2; have h2 := j.2
      simp [o, ha, CircleWord.reciprocal] at h1 h2; omega)
    let i₀ : o.a.Idx := ⟨0, by simp [o, ha, CircleWord.reciprocal]⟩
    refine ⟨|o.location i₀|, abs_pos.2 (hloc0 i₀), fun j => ?_, fun j => ?_⟩
    · obtain ⟨i, hi, he⟩ := hL j
      rw [he, hidx i i₀, abs_of_nonpos ((hsign i₀).2 (hidx i i₀ ▸ hi)), neg_neg]
    · obtain ⟨i, hi, he⟩ := hR j
      rw [he, hidx i i₀, abs_of_nonneg ((hsign i₀).1 (hidx i i₀ ▸ hi))]

end IGBlueprint.Lib.N27_1Fin
