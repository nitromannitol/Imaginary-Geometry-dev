import IGBlueprint.Lib.N79_1PosTubEdg
import IGBlueprint.Lib.N79_1PosTubCht
import IGBlueprint.Lib.N79_1PosTubWrd

/-!
# Step 1a of 79.1: `TubeStep`

Heights at the start: `left_read`. Height at the end: `right_read`, from `matched`: the height is one constant on the end of the band.
The chart is `par_chart`, the word is `tubeWord`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint
open IGBlueprint.Lib.N80_3Fin (RibbonFits)

variable {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η : ℝ}

/-- Heights at the start above and below the mark. -/
def topH (p : PairParameters) (j : Bool) : ℝ := if j then lam p.q - p.r + p.d else -lam p.q
def lowH (p : PairParameters) (j : Bool) : ℝ := if j then -lam p.q + p.d else lam p.q

theorem left_read (hb : 0 < 2 * η * I.modulus) (hR : RibbonFits I m η) (j : Bool) {y : ℝ} (hy : |y - mark I j| ≤ 2 * η * I.modulus)
    (hne : y ≠ mark I j) :
    I.leftHeight p y + turn p j + chi p.q * (π / 2) = if mark I j < y then topH p j else lowH p j := by
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := hR
  have hT := turn_pos
  obtain ⟨h3, h4⟩ := abs_le.1 hy
  have key : ∀ n : ℤ, ⌊(y - I.driver) / fullTurn⌋ = n → I.leftHeight p y =
      (-π * chi p.q / 2) + (if y - fullTurn * n < I.force then -lam p.q else lam p.q - p.r) - n * p.r := by
    rintro n rfl; rfl
  cases j
  · simp only [mark, turn, topH, lowH, Bool.false_eq_true, ite_false] at *
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_right (not_lt.2 h.le), key (-1) (by
        rw [Int.floor_eq_iff]; push_cast
        constructor
        · rw [le_div_iff₀ hT]; linarith
        · rw [div_lt_iff₀ hT]; linarith)]
      rw [ite_eq_right (by push_cast; linarith)]; push_cast; ring
    · rw [ite_eq_left h, key 0 (by
        rw [Int.floor_eq_iff]; push_cast
        constructor
        · rw [le_div_iff₀ hT]; linarith
        · rw [div_lt_iff₀ hT]; linarith)]
      rw [ite_eq_left (by push_cast; linarith)]; push_cast; ring
  · simp only [mark, turn, topH, lowH, ite_true] at *
    rw [key 0 (by
      rw [Int.floor_eq_iff]; push_cast
      constructor
      · rw [le_div_iff₀ hT]; linarith
      · rw [div_lt_iff₀ hT]; linarith)]
    push_cast
    rw [mul_zero, sub_zero]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; ring
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]; ring

/-- The outer datum at the edge is the height of the disk angle. -/
theorem right_height (hI : I.marked) {y : ℝ} (hy : y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) :
    let x := I.edgeAngle y
    let u := x - fullTurn * (⌊x / fullTurn⌋ : ℤ)
    u ∈ Ioo 0 fullTurn ∧ u ∉ I.outer.boundary.changes ∧ I.rightHeight p y = I.outer.height p x := by
  intro x u
  have hT := turn_pos
  have hmo := AnnularCut.edgeAngle_mono I hI
  set n : ℤ := ⌊y / fullTurn⌋ with hn
  set t := y - fullTurn * n with ht
  have h1 : (n : ℝ) * fullTurn ≤ y := (le_div_iff₀ hT).1 (Int.floor_le _)
  have h2 : y < (n + 1 : ℝ) * fullTurn := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
  have hch : I.rightBank.changes = insert 0 (I.outer.boundary.changes.image fun a =>
    Classical.epsilon fun y : ℝ => y ∈ Ico 0 fullTurn ∧ I.edgeAngle y = a) := rfl
  rw [hch, Finset.mem_insert, not_or] at hy
  have ht0 : t ∈ Ioo 0 fullTurn := ⟨lt_of_le_of_ne (by rw [ht]; linarith) (Ne.symm hy.1), by rw [ht]; linarith⟩
  have het : I.edgeAngle t = x - fullTurn * n := edge_turns hI y n
  have h3 : I.edgeAngle t ∈ Ioo 0 fullTurn := by
    have a1 := hmo ht0.1
    have a2 := hmo ht0.2
    have a3 := edge_turn hI 0
    rw [zero_add, edge_zero hI, zero_add] at a3
    rw [edge_zero hI] at a1
    rw [a3] at a2
    exact ⟨a1, a2⟩
  have hfl : ⌊x / fullTurn⌋ = n := by
    rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT]
    rw [het] at h3
    constructor <;> linarith [h3.1, h3.2]
  have hu : u = I.edgeAngle t := by rw [het]; show x - fullTurn * (⌊x / fullTurn⌋ : ℤ) = _; rw [hfl]
  refine ⟨by rw [hu]; exact h3, fun h => hy.2 ?_, ?_⟩
  · rw [Finset.mem_image]
    refine ⟨u, h, ?_⟩
    have h4 := Classical.epsilon_spec (p := fun y : ℝ => y ∈ Ico 0 fullTurn ∧ I.edgeAngle y = u) ⟨t, Ioo_subset_Ico_self ht0, hu.symm⟩
    exact hmo.injective (h4.2.trans hu)
  · show (if t ∈ Ioo 0 fullTurn then I.outer.boundary.value (I.edgeAngle t) else 0) - (n : ℝ) * p.r =
      I.outer.boundary.value u - ((⌊x / fullTurn⌋ : ℤ) : ℝ) * p.r
    rw [ite_eq_left ht0, hu, hfl]

/-- The height at the end of the band is one constant. -/
theorem right_read (hI : I.marked) (hM : I.outer.matched p) (hR : RibbonFits I m η) (j : Bool) : ∃ c : ℝ, ∀ y : ℝ,
    |y - goal I m j| ≤ 2 * η * I.modulus → y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
      I.rightHeight p y + turn p j = c := by
  obtain ⟨c, -, hc⟩ := hM.2 j
  refine ⟨c, fun y hy hch => ?_⟩
  obtain ⟨h1, h2, h3⟩ := right_height (p := p) hI hch
  have h4 := hc _ (hR.1 j y hy)
  simp only [sub_add_cancel] at h4
  rw [h3]
  exact h4 h1 h2

theorem tubeStep : TubeStep := by
  intro p I m η hp hI _ hM hη hR j
  have hs : 0 < I.modulus := hI.2.2.2.1
  have hb : 0 < 2 * η * I.modulus := by positivity
  have hq : 0 < p.q := hp.1.1
  have hL : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
  obtain ⟨f, A, x₁, x₂, y₁, y₂, hf⟩ := par_chart hs hb (mark I j) (m j)
  obtain ⟨c, hc⟩ := right_read hI hM hR j
  set w := tubeWord (lam p.q) x₁ x₂ y₁ y₂ (lowH p j) (c - chi p.q * (π / 2)) (topH p j) (c - chi p.q * (-(3 * π / 2))) with hw
  have hstart : pt (mid (mark I j) (m j) 0) = I.start j := by
    unfold mid AnnularCut.start mark; simp
  have hend : pt (mid (mark I j) (m j) I.modulus) = pt ((I.modulus : ℂ) + goal I m j * Complex.I) := rfl
  refine ⟨⟨f, A, w⟩, ?_, hf.lift, hf.start, ?_, fun x hx => ?_⟩
  · rw [← hstart, ← hend]; exact hf.chord
  · refine tubeWord_ready hf.hx hf.hy hL ?_ ?_
    · cases j <;> simp only [lowH, Bool.false_eq_true, ite_false, ite_true] <;> linarith [hp.2.1]
    · cases j <;> simp only [topH, Bool.false_eq_true, ite_false, ite_true] <;> linarith [hp.2.2]
  obtain ⟨hx0, hx1, hx2, hx3, hx4⟩ := tubeWord_off hx
  obtain ⟨hv, hrim⟩ := hf.real x
  -- the place read at `x`
  have hat : ∀ z : ℂ, f (realPt x) = pt z → localCoord f x = z := fun z hz => OnePoint.coe_injective (hv.symm.trans hz)
  have hwr : 0 < x → w.heights p.q x = if x < x₁ then lowH p j else if x < x₂ then lam p.q else c - chi p.q * (π / 2) :=
    fun h => tubeWord_right hq hf.hx h
  have hwl : x < 0 → w.heights p.q x = if -y₁ < x then topH p j else if -y₂ < x then -lam p.q else c - chi p.q * (-(3 * π / 2)) :=
    fun h => tubeWord_left hq hf.hy h hx3 hx4
  refine ⟨fun y hy => ?_, fun y hy hch => ?_, fun hstr => ?_⟩
  · have e := hat _ hy
    have hre : (localCoord f x).re = 0 := by rw [e]; simp
    have hh : hgt (mark I j) (m j) (localCoord f x) = y - mark I j := by unfold hgt; rw [hre, e]; simp
    have hyw := hrim.2.1
    rw [hh] at hyw
    rcases lt_or_gt_of_ne hx0 with h | h
    · have h1 := hf.high x h
      rw [hh] at h1
      rw [left_read hb hR j hyw (by linarith), ite_eq_left (by linarith), hwl h, ite_eq_left]
      by_contra h2
      rcases lt_or_gt_of_ne hx3 with h3 | h3
      · rcases lt_or_gt_of_ne hx4 with h4 | h4
        · have := hf.high₃ x h4; linarith
        · have := (hf.high₂ x h3 h4).1; linarith
      · exact h2 h3
    · have h1 := hf.low x h
      rw [hh] at h1
      rw [left_read hb hR j hyw (by linarith), ite_eq_right (by linarith), hwr h, ite_eq_left]
      by_contra h2
      rcases lt_or_gt_of_ne hx1 with h3 | h3
      · exact h2 h3
      · rcases lt_or_gt_of_ne hx2 with h4 | h4
        · have := (hf.low₂ x h3 h4).1; linarith
        · have := hf.low₃ x h4; linarith
  · have e := hat _ hy
    have hre : (localCoord f x).re = I.modulus := by rw [e]; simp
    have hh : hgt (mark I j) (m j) (localCoord f x) = y - goal I m j := by
      unfold hgt; rw [hre, e]
      show ((I.modulus : ℂ) + y * Complex.I).im - (mark I j + m j * I.modulus) = y - (mark I j + m j * I.modulus)
      simp
    have hyw := hrim.2.1
    rw [hh] at hyw
    rw [hc y hyw hch]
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
    have hre : (localCoord f x).re ∈ Ioo 0 I.modulus := by rw [hat z e.symm]; exact hz
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [ite_eq_right (not_lt.2 h.le), hwl h, ite_eq_right, ite_eq_left]
      · by_contra h2
        have := hf.high₃ x (lt_of_le_of_ne (not_lt.1 h2) hx4); linarith [hre.2]
      · intro h2; have := hf.high₁ x h h2; linarith [hre.1]
    · rw [ite_eq_left h, hwr h, ite_eq_right, ite_eq_left]
      · by_contra h2
        have := hf.low₃ x (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm hx2)); linarith [hre.2]
      · intro h2; have := hf.low₁ x h h2; linarith [hre.1]

end IGBlueprint.Lib.N79_1Pos
