import IGBlueprint.Lib.N80_3FinRibEnd
import IGBlueprint.Lib.N79_1PosTub

/-!
# Node 80.3, part `UnitTubeStep`: the chart and the word of the unit tube

The chart is `N79_1Pos.par_chart` with `s = 1`, `a = 0`, `b = 2 * η`; the word is `N79_1Pos.tubeWord`. The same proof as `N79_1Pos.tubeStep`, without a cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint
open IGBlueprint.Lib.N79_1Pos (par par_chart mid hgt tubeWord tubeWord_ready tubeWord_off tubeWord_right tubeWord_left topH lowH)

theorem par_tube (m w : ℝ) : par 1 0 m w = tube m w := by
  ext z
  show (z.re ∈ Ioo 0 1 ∧ |z.im - (0 + m * z.re)| < w) ↔ (z.re ∈ Ioo 0 1 ∧ |z.im - m * z.re| < w)
  rw [zero_add]

theorem side_read (p : PairParameters) (j : Bool) {y : ℝ} (hy : y ≠ 0) :
    sideData p j y + chi p.q * (π / 2) = if 0 < y then topH p j else lowH p j := by
  unfold sideData topH lowH
  rcases lt_or_gt_of_ne hy with h | h
  · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_lt.2 h.le)]; cases j <;> simp <;> ring
  · rw [ite_eq_left h.le, ite_eq_left h]; cases j <;> simp <;> ring

/-- **`UnitTubeStep`.** The constant `c` is arbitrary. -/
theorem unitTubeStep : UnitTubeStep := by
  intro p hp j m η c hη _
  have hq : 0 < p.q := hp.1.1
  have hL : 0 < lam p.q := lam_pos hp
  obtain ⟨f, A, x₁, x₂, y₁, y₂, hf⟩ := par_chart one_pos (show 0 < 2 * η by linarith) 0 m
  set w := tubeWord (lam p.q) x₁ x₂ y₁ y₂ (lowH p j) (c - chi p.q * (π / 2)) (topH p j) (c - chi p.q * (-(3 * π / 2))) with hw
  refine ⟨⟨f, A, w⟩, ?_, hf.lift, hf.start, ?_, fun x hx => ?_⟩
  · have h := hf.chord
    have e1 : mid 0 m 0 = 0 := by unfold mid; simp
    have e2 : mid 0 m 1 = 1 + (m : ℂ) * Complex.I := by unfold mid; simp
    rwa [par_tube, e1, e2] at h
  · refine tubeWord_ready hf.hx hf.hy hL ?_ ?_
    · cases j <;> simp only [lowH, Bool.false_eq_true, ite_false, ite_true] <;> linarith [hp.2.1]
    · cases j <;> simp only [topH, Bool.false_eq_true, ite_false, ite_true] <;> linarith [hp.2.2]
  obtain ⟨hx0, hx1, hx2, hx3, hx4⟩ := tubeWord_off hx
  have hv := (hf.real x).1
  -- the place read at `x`
  have hat : ∀ z : ℂ, f (realPt x) = pt z → localCoord f x = z := fun z hz => OnePoint.coe_injective (hv.symm.trans hz)
  have hwr : 0 < x → w.heights p.q x = if x < x₁ then lowH p j else if x < x₂ then lam p.q else c - chi p.q * (π / 2) :=
    fun h => tubeWord_right hq hf.hx h
  have hwl : x < 0 → w.heights p.q x = if -y₁ < x then topH p j else if -y₂ < x then -lam p.q else c - chi p.q * (-(3 * π / 2)) :=
    fun h => tubeWord_left hq hf.hy h hx3 hx4
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun hstr => ?_⟩
  · have e := hat _ hy
    have hre : (localCoord f x).re = 0 := by rw [e]; simp
    have hh : hgt 0 m (localCoord f x) = y := by unfold hgt; rw [hre, e]; simp
    rcases lt_or_gt_of_ne hx0 with h | h
    · have h1 := hf.high x h
      rw [hh] at h1
      rw [side_read p j h1.ne', ite_eq_left h1, hwl h, ite_eq_left]
      by_contra h2
      rcases lt_or_gt_of_ne hx3 with h3 | h3
      · rcases lt_or_gt_of_ne hx4 with h4 | h4
        · have := hf.high₃ x h4; linarith
        · have := (hf.high₂ x h3 h4).1; linarith
      · exact h2 h3
    · have h1 := hf.low x h
      rw [hh] at h1
      rw [side_read p j h1.ne, ite_eq_right (not_lt.2 h1.le), hwr h, ite_eq_left]
      by_contra h2
      rcases lt_or_gt_of_ne hx1 with h3 | h3
      · exact h2 h3
      · rcases lt_or_gt_of_ne hx2 with h4 | h4
        · have := (hf.low₂ x h3 h4).1; linarith
        · have := hf.low₃ x h4; linarith
  · have hre : (localCoord f x).re = 1 := by rw [hat _ hy]; simp
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [ite_eq_right (not_lt.2 h.le), hwl h, ite_eq_right, ite_eq_right]
      · intro h2
        rcases lt_or_gt_of_ne hx3 with h3 | h3
        · have := (hf.high₂ x h3 h2).2; linarith
        · have := hf.high₁ x h h3; linarith
      · intro h2; have := hf.high₁ x h h2; linarith
    · rw [ite_eq_left h, hwr h, ite_eq_right, ite_eq_right]
      · intro h2
        rcases lt_or_gt_of_ne hx1 with h3 | h3
        · have := hf.low₁ x h h3; linarith
        · have := (hf.low₂ x h3 h2).2; linarith
      · intro h2; have := hf.low₁ x h h2; linarith
  · obtain ⟨z, hz, e⟩ := hstr
    have hre : (localCoord f x).re ∈ Ioo 0 1 := by rw [hat z e.symm]; exact hz
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [ite_eq_right (not_lt.2 h.le), hwl h, ite_eq_right, ite_eq_left]
      · by_contra h2
        have := hf.high₃ x (lt_of_le_of_ne (not_lt.1 h2) hx4); linarith [hre.2]
      · intro h2; have := hf.high₁ x h h2; linarith [hre.1]
    · rw [ite_eq_left h, hwr h, ite_eq_right, ite_eq_left]
      · by_contra h2
        have := hf.low₃ x (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm hx2)); linarith [hre.2]
      · intro h2; have := hf.low₁ x h h2; linarith [hre.1]

end IGBlueprint.Lib.N80_3Fin
