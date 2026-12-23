import IGBlueprint.Lib.N79_1PosFtmTub
import IGBlueprint.Lib.N79_1PosTub
import IGBlueprint.Lib.N80_3FinRdy
import IGBlueprint.Lib.N7_3Base
import InteractingSLE.Spec.Supplement.BW1InIntGauss

/-! # `TubeMeanStep`: one bound for the heights of the words of all tubes -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos.Ftm

open IGBlueprint IGBlueprint.Lib.N79_1Pos.Fld
open IGBlueprint.Lib.N79_1PosLan (Cht cban cht_of)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_inj)

/-- Finitely many points of an interval are in a finite set modulo one turn. -/
theorem bad_finite (S : Finset ℝ) (a b : ℝ) : {y : ℝ | y ∈ Icc a b ∧ y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∈ S}.Finite := by
  have hT := turn_pos
  refine ((S.finite_toSet.prod (finite_Icc ⌊a / fullTurn⌋ ⌊b / fullTurn⌋)).image fun q : ℝ × ℤ => q.1 + fullTurn * q.2).subset ?_
  rintro y ⟨hy, hS⟩
  exact ⟨(_, ⌊y / fullTurn⌋), ⟨hS, Int.floor_le_floor (div_le_div_of_nonneg_right hy.1 hT.le), Int.floor_le_floor (div_le_div_of_nonneg_right hy.2 hT.le)⟩,
    by simp only; ring⟩

/-- The points of the right edge where the receiver may change. -/
def bad (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) : Set ℝ :=
  {y | y ∈ Icc (goal I m j - 2 * η * I.modulus) (goal I m j + 2 * η * I.modulus) ∧ y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∈ I.rightBank.changes}

theorem bad_fin (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) : (bad I m η j).Finite := bad_finite _ _ _

variable {p : PairParameters} {M : OuterObservation} {a b K η : ℝ} {m : Bool → ℝ}

/-- **The bound of the heights.** -/
theorem heights_bound (hM : M.matched p) (hη : 0 < η) (j : Bool) : ∃ D : ℝ, 0 ≤ D ∧ ∀ I, Cut p M a b K η m I → ∀ T : Tube, T.fits p I m η j →
    ∀ z ∈ H, |T.word.mean p.q z| ≤ D := by
  obtain ⟨c, -, hc⟩ := N80_3Fin.right_const hM j
  set D : ℝ := |topH p j| + |lowH p j| + |lam p.q| + (|c| + |chi p.q| * (3 * π / 2)) with hD
  have h1 := abs_nonneg (topH p j)
  have h2 := abs_nonneg (lowH p j)
  have h3 := abs_nonneg (lam p.q)
  have h4 := abs_nonneg c
  have h5 : 0 ≤ |chi p.q| * (3 * π / 2) := by positivity
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D, hD0, fun I hI T hT => ?_⟩
  have hs : 0 < I.modulus := hI.marked.2.2.2.1
  have hC := cht_of hs hη hT
  have hb : 0 < 2 * η * I.modulus := by positivity
  set E : Set ℝ := {x | T.chart (realPt x) ∈ (fun y : ℝ => pt ((I.modulus : ℂ) + y * Complex.I)) '' bad I m η j} with hE
  have hEf : E.Finite := ((bad_fin I m η j).image _).preimage fun x _ y _ e => realPt_inj (hC.inj (realPt_mem x) (realPt_mem y) e)
  set J : Finset ℝ := T.word.breaks ∪ N7_1H.marksF T.word ∪ hEf.toFinset with hJ
  have hpc : InteractingSLE.IsPiecewiseConstantBoundaryData (T.word.heights p.q) J := fun x hx =>
    N7_3Base.isPiecewiseConstant_word_heights T.word p.q x fun h => hx (by simp [hJ, h])
  have hu := N4_1.mean_spec' p.q T.word
  refine InteractingSLE.Theorem14.BW1In.abs_le_of_isBoundedHarmonicExtension hpc hD0 (fun x hx => ?_) (u := T.word.mean p.q)
    ⟨hu.1, hu.2.1, fun x hx => hu.2.2 x fun h => hx ?_⟩
  swap
  · rw [← N7_1H.coe_marksF] at h
    simp only [hJ, Finset.coe_union]; exact Or.inl (Or.inr h)
  simp only [hJ, Finset.mem_union, not_or, Finite.mem_toFinset] at hx
  obtain ⟨⟨hx1, -⟩, hx3⟩ := hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx1 (Finset.mem_insert_self _ _)
  obtain ⟨hl, hr, hin⟩ := hT.2.2.2.2 x hx1
  obtain ⟨w, hw, e, hn⟩ := hC.edge x
  by_cases c0 : w.re = 0
  · have ew : w = w.im * Complex.I := Complex.ext (by simp [c0]) (by simp)
    have e1 := hl w.im (by rw [e, ← ew])
    have hne : w.im ≠ mark I j := fun h => by
      have h6 := hC.ht_ne hx0
      rw [e] at h6
      refine h6 ?_
      show w.im - (mark I j + m j * w.re) = 0
      rw [c0, h]; ring
    have hw2 : |w.im - (mark I j + m j * w.re)| ≤ 2 * η * I.modulus := hw.2
    rw [c0, mul_zero, add_zero] at hw2
    rw [e1, left_read hb hI.fits j hw2 hne]
    split_ifs <;> linarith
  by_cases c1 : w.re = I.modulus
  · have ew : w = (I.modulus : ℂ) + w.im * Complex.I := Complex.ext (by simp [c1]) (by simp)
    have hw2 : |w.im - (mark I j + m j * w.re)| ≤ 2 * η * I.modulus := hw.2
    rw [c1] at hw2
    have hw3 : |w.im - goal I m j| ≤ 2 * η * I.modulus := hw2
    have hnb : w.im - fullTurn * (⌊w.im / fullTurn⌋ : ℤ) ∉ I.rightBank.changes := fun h => hx3 (by
      obtain ⟨h7, h8⟩ := abs_le.1 hw3
      exact ⟨w.im, ⟨⟨by linarith, by linarith⟩, h⟩, (congrArg pt ew.symm).trans e.symm⟩)
    have e1 := hr w.im (by rw [e, ← ew]) hnb
    have e2 := hc I m η hI.out (N80_3Fin.Rdy.edgeOrd hI.marked) hI.fits w.im hw3 hnb
    rw [e1, e2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h6 : |if 0 < x then π / 2 else -(3 * π / 2)| ≤ 3 * π / 2 := by
      have := Real.pi_pos
      split_ifs
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_neg, abs_of_pos (by linarith)]
    have := mul_le_mul_of_nonneg_left h6 (abs_nonneg (chi p.q))
    linarith
  · have e1 := hin (by rw [e]; exact ⟨w, ⟨lt_of_le_of_ne hw.1.1 (Ne.symm c0), lt_of_le_of_ne hw.1.2 c1⟩, rfl⟩)
    rw [e1]
    split_ifs
    · linarith
    · rw [abs_neg]; linarith

end IGBlueprint.Lib.N79_1Pos.Ftm
