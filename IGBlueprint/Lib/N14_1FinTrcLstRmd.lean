import IGBlueprint.Lib.N14_1FinTrcLstTwo
import IGBlueprint.Lib.N14_1FinTrcTrfPsh

/-!
# The data which remain when the far pockets are removed

`Far q φ g`: `φ` is the chart of the outer side of the two far cuts. `far_exists`: it exists. `Far.rmd`: the word pushed by `g` and the chart `d.f ∘ φ`
remain of `d` (`Rmd`). `Far.way`: a path on which `u` is `0` stays in the region which remains, since it does not meet the near cuts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcLst
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N14_1FinTrcFwd (half_cases real_closed real_not)
open IGBlueprint.Lib.N9_3Fin (Cht ext)

local notation "I" => unitInterval

/-- The chart of the outer side of the two far cuts. -/
def Far (q : Side → Pok) (φ : SphereMap) (g : ℝ → ℝ) : Prop :=
  Two (fun j => (q j).far) (fun j => min (q j).b' (q j).c') (fun j => max (q j).b' (q j).c') φ g

variable {N : ℕ} {B : ℝ} {d : ChordData} {q : Side → Pok} {u v : ℂ → ℝ} {φ : SphereMap} {g : ℝ → ℝ}

theorem far_exists (h : Poks N B d q u v) : ∃ φ g, Far q φ g :=
  exists_two (fun j => (h.ok j).sct') (h.sep.mono subset_union_right subset_union_right)

/-- A point is behind a crosscut. -/
theorem in_pocket {j : Side} {κ : ℝ → ℂ} {b c y : ℝ} (h : Sct j κ b c) : y ∈ Ioo (min b c) (max b c) ↔ y ∈ j.ray ∧ |c| < |y| ∧ |y| < |b| := by
  cases j
  · obtain ⟨h1, h2⟩ := sct_left h
    rw [min_eq_left h1.le, max_eq_right h1.le, abs_of_neg h2, abs_of_neg (h1.trans h2)]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : y < 0 := h4.trans h2
      rw [abs_of_neg h5]
      exact ⟨by show 0 < (-1 : ℝ) * y; linarith, by linarith, by linarith⟩
    · rintro ⟨h3, h4, h5⟩
      have h6 : 0 < (-1 : ℝ) * y := h3
      rw [abs_of_neg (by linarith)] at h4 h5
      exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := sct_right h
    rw [min_eq_right h2.le, max_eq_left h2.le, abs_of_pos h1, abs_of_pos (h1.trans h2)]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : 0 < y := h1.trans h3
      rw [abs_of_pos h5]
      exact ⟨by show 0 < (1 : ℝ) * y; linarith, h3, h4⟩
    · rintro ⟨h3, h4, h5⟩
      have h6 : 0 < (1 : ℝ) * y := h3
      rw [abs_of_pos (by linarith)] at h4 h5
      exact ⟨h4, h5⟩

theorem ray_ne {j i : Side} {y : ℝ} (h : y ∈ j.ray) (h' : y ∈ i.ray) : j = i := by
  have h1 : 0 < j.sign * y := h
  have h2 : 0 < i.sign * y := h'
  cases j <;> cases i <;> first | rfl | (simp only [Side.sign] at h1 h2; linarith)

/-- Two points of one closed ray at the same distance from `0` are equal. -/
theorem abs_inj {j : Side} {x y : ℝ} (hx : 0 ≤ j.sign * x) (hy : 0 ≤ j.sign * y) (h : |x| = |y|) : x = y := by
  cases j
  · have h1 : 0 ≤ (-1 : ℝ) * x := hx
    have h2 : 0 ≤ (-1 : ℝ) * y := hy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h; linarith
  · have h1 : 0 ≤ (1 : ℝ) * x := hx
    have h2 : 0 ≤ (1 : ℝ) * y := hy
    rwa [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h

theorem ray_of {j : Side} {x : ℝ} (hx : 0 ≤ j.sign * x) (h : x ≠ 0) : x ∈ j.ray :=
  lt_of_le_of_ne hx (mul_ne_zero (by cases j <;> simp [Side.sign]) h).symm

theorem ray_zero {j : Side} {x : ℝ} (h : x ∈ j.ray) : x ≠ 0 := by
  rintro rfl
  have h1 : 0 < j.sign * 0 := h
  rw [mul_zero] at h1; exact lt_irrefl _ h1

/-- A free point is in no far pocket. -/
theorem free_out (hs : ∀ j, Sct j (q j).κ' (q j).b' (q j).c') {j : Side} {y : ℝ} (hy : (q j).free j y) (i : Side) :
    y ∉ Ioo (min (q i).b' (q i).c') (max (q i).b' (q i).c') := fun hn => by
  obtain ⟨h1, h2, h3⟩ := (in_pocket (hs i)).1 hn
  obtain rfl := ray_ne hy.1 h1
  rcases hy.2 with h | h
  · exact lt_asymm h h2
  · exact lt_asymm h h3

namespace Far

variable (F : Far q φ g)
include F

theorem sgn {j : Side} {y : ℝ} (hy : 0 ≤ j.sign * y) : 0 ≤ j.sign * g y := by
  cases j
  · have h1 : 0 ≤ (-1 : ℝ) * y := hy
    have h2 := F.mono (show y ≤ 0 by linarith)
    rw [F.org] at h2
    show 0 ≤ (-1 : ℝ) * g y; linarith
  · have h1 : 0 ≤ (1 : ℝ) * y := hy
    have h2 := F.mono (show 0 ≤ y by linarith)
    rw [F.org] at h2
    show 0 ≤ (1 : ℝ) * g y; linarith

theorem ne {x y : ℝ} (hx : ∀ i, x ∉ Ioo (min (q i).b' (q i).c') (max (q i).b' (q i).c')) (h : g y = g x) : y = x := by
  have h1 := F.eq x hx
  rw [← h] at h1
  by_cases hy : ∀ i, y ∉ Ioo (min (q i).b' (q i).c') (max (q i).b' (q i).c')
  · exact real_inj ((F.eq y hy).symm.trans h1)
  · push Not at hy
    obtain ⟨i, hi⟩ := hy
    exact absurd (F.pin i y hi).2 (by rw [h1]; exact real_not x)

theorem ray (hs : ∀ j, Sct j (q j).κ' (q j).b' (q j).c') {j : Side} {y : ℝ} (hy : y ∈ j.ray) : g y ∈ j.ray := by
  refine ray_of (F.sgn (le_of_lt hy)) fun h => ray_zero hy (F.ne (x := 0) (fun i hn => ?_) (h.trans F.org.symm))
  exact ray_zero ((in_pocket (hs i)).1 hn).1 rfl

/-- The marks which remain: inner points of the far cuts, or points beyond the near cuts. -/
theorem marks (h : Poks N B d q u v) (j : Side) (n : ℝ × ℝ) (hn : n ∈ (push g d.w).atSide j) : φ (realPt n.1) ∈ (q j).far ∩ half ∨
    ∃ y ∈ j.ray, n.1 = g y ∧ |(q j).b| ≤ |y| ∧ φ (realPt n.1) = realPt y ∧ ∀ r ∈ j.ray, |y| ≤ |r| → ext u (d.f (realPt r)) = 0 := by
  rw [push_side] at hn
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
  have hs := side_sign h.legal.1 hm
  rcases (h.ok j).mark m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine .inl (F.pin j m.1 ((in_pocket (h.ok j).sct').2 ⟨ray_of hs fun e => ?_, h1, h2⟩))
    rw [e, abs_zero] at h1; exact absurd h1 (not_lt.2 (abs_nonneg _))
  · have h3 : |(q j).b'| < |m.1| := (h.ok j).out.trans_le h1
    have h4 : m.1 ∈ j.ray := ray_of hs fun e => by rw [e, abs_zero] at h3; exact absurd h3 (not_lt.2 (abs_nonneg _))
    exact .inr ⟨m.1, h4, rfl, h1, F.eq _ (free_out (fun j => (h.ok j).sct') (j := j) ⟨h4, .inr h3⟩), h2⟩

theorem cum (h : Poks N B d q u v) {j : Side} {y : ℝ} (hy : (q j).free j y) : (push g d.w).cum j |g y| = d.w.cum j |y| := by
  refine push_cum fun m hm => ⟨fun h1 => ?_, push_abs F.mono F.org (side_sign h.legal.1 hm) hy.1.le⟩
  by_contra hn
  have h2 := side_sign h.legal.1 hm
  have h3 := push_abs F.mono F.org hy.1.le h2 (not_le.1 hn).le
  have h4 := F.ne (free_out (fun j => (h.ok j).sct') hy) (abs_inj (F.sgn h2) (F.sgn hy.1.le) (h1.antisymm h3))
  exact hn (h4 ▸ le_rfl)

theorem rmd (h : Poks N B d q u v) : Rmd d q u N B ⟨push g d.w, d.f ∘ φ⟩ φ where
  legal := push_legal F.mono F.org h.legal
  bdd := push_bdd (f := d.f) F.mono F.org h.legal.1 h.bdd
  cht := F.cht
  zero := F.zero
  top := F.top
  eq _ _ := rfl
  off := F.off
  bd y hy := by
    by_contra hn
    push Not at hn
    obtain ⟨z, _, e⟩ := F.real y fun j hj => hn j (F.cut j y hj).1
    rw [e] at hy; exact real_not z hy
  read j y hy := ⟨g y, F.ray (fun j => (h.ok j).sct') hy.1, F.eq y (free_out (fun j => (h.ok j).sct') hy), F.cum h hy⟩
  mark j m hm := (F.marks h j m hm).imp (fun h => h.1) fun ⟨y, h1, _, h2⟩ => ⟨y, h1, h2⟩

/-- **The good path stays in the region which remains.** -/
theorem way (h : Poks N B d q u v) (hw : Way0 u d) : Way0 u ⟨push g d.w, d.f ∘ φ⟩ := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := hw
  obtain ⟨φn, gn, T⟩ := exists_two (fun j => (h.ok j).sct) (h.sep.mono subset_union_left subset_union_left)
  have z0 : pt 0 ∈ closure half := N17_2Chart.pt_zero_mem
  have hS : IsPreconnected (γ '' I) := isPreconnected_Icc.image _ h1
  have hSc : γ '' I ⊆ closure half := h2.image_subset
  have hn : γ '' I ⊆ φn '' closure half := by
    refine T.stay _ hS hSc (fun j => disjoint_left.2 ?_) ⟨pt 0, ⟨0, ⟨le_rfl, zero_le_one⟩, h3⟩, pt 0, z0, T.zero⟩
    rintro _ ⟨t, ht, rfl⟩ ⟨_, ⟨r, hr, rfl⟩, e⟩
    have h6 := (h.ok j).one r hr
    rw [e, h5 t ht] at h6; exact zero_ne_one h6
  have hf : ∀ j, Disjoint (γ '' I) (q j).far := fun j => by
    refine disjoint_left.2 fun p hp hp' => ?_
    have h6 : (q j).far ⊆ φn '' closure half := by
      refine T.stay _ ((isPreconnected_Icc.image _ (h.ok j).sct'.cont).image _ OnePoint.continuous_coe.continuousOn) ?_ (fun i => ?_) ⟨p, hp', hn hp⟩
      · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact N6_1.pt_mem_closure_half' ((h.ok j).sct'.nonneg ht)
      · refine (disjoint_image_iff OnePoint.coe_injective).2 ?_
        cases i <;> cases j
        · exact (h.ok .left).off.symm
        · exact (h.sep.mono subset_union_left subset_union_right).symm
        · exact h.sep.mono subset_union_right subset_union_left
        · exact (h.ok .right).off.symm
    have h7 : realPt (q j).b' ∈ (q j).far := ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, (h.ok j).sct'.zero⟩, rfl⟩
    exact T.miss j (q j).b' ((in_pocket (h.ok j).sct).2 ⟨(h.ok j).sct'.out, (h.ok j).inn.trans (h.ok j).sct'.lt, (h.ok j).out⟩) (h6 h7)
  have hi : γ '' I ⊆ φ '' closure half := F.stay _ hS hSc hf ⟨pt 0, ⟨0, ⟨le_rfl, zero_le_one⟩, h3⟩, pt 0, z0, F.zero⟩
  have hm : ∀ t ∈ I, γ t ∈ φ '' closure half := fun t ht => hi ⟨t, ht, rfl⟩
  refine ⟨inv φ ∘ γ, (inv_cont F.cht).comp h1 hm, fun t ht => (inv_spec (hm t ht)).1, ?_, ?_, fun t ht => ?_⟩
  · show inv φ (γ 0) = _
    rw [h3]; conv_lhs => rw [← F.zero]
    exact inv_eq F.cht z0
  · show inv φ (γ 1) = _
    rw [h4]; conv_lhs => rw [← F.top]
    exact inv_eq F.cht pole_closed
  · show ext u (d.f (φ (inv φ (γ t)))) = 0
    rw [(inv_spec (hm t ht)).2]; exact h5 t ht

end Far

end IGBlueprint.Lib.N14_1FinTrcLst
