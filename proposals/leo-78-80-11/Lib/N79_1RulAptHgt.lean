import IGBlueprint.Lib.N79_1PosLanWrd
import IGBlueprint.Lib.N79_1RulLevCor

/-!
# Step 1b of 79.1, `ApartStep`: the weight at the two corners of a last disk

The held line lands in its receiver, at height `y₀`. The outer edge in the last disk begins on the right at height `y₀ + 2π n` with `n = 0` (first line
held) or `n = -1`, and on the left one turn higher. `corner_crit`: `matched` gives the outer datum near these two points, and the partial sum of the
terminal word there is `-2` or `q - 4`, raised by `d / lam` or `(r - d) / lam`. Both are above the critical weight `q / 2 - 4`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N79_1RulApt

open IGBlueprint N79_1Rul
open IGBlueprint.Lib.N79_1PosLan (pick breaks_countable ray_abs)
open IGBlueprint.Lib.N79_1Pos (right_height edge_turns turn)

/-- The number of turns from the end of the held line to the corner on the side `s`. -/
def cornerTurn (second : Bool) (s : Side) : ℤ := if second then s.select 1 0 else s.select 0 (-1)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {w : Word}

/-- Near a translate of the receiver the outer datum is known. -/
theorem height_turn (hI : I.marked) {j : Bool} {c : ℝ} (hc : ∀ a ∈ I.outer.receivers j,
      let x := a + fullTurn * I.outer.offsets j
      let u := x - fullTurn * (⌊x / fullTurn⌋ : ℤ)
      u ∈ Ioo 0 fullTurn → u ∉ I.outer.boundary.changes → I.outer.height p x + (if j then p.d else 0) = c)
    {y : ℝ} {n : ℤ} (hy : I.edgeAngle (y - fullTurn * n) - fullTurn * I.outer.offsets j ∈ I.outer.receivers j)
    (hch : y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) :
    I.rightHeight p y = c - turn p j - n * p.r := by
  have hT := turn_pos
  obtain ⟨a1, a2, a3⟩ := right_height (p := p) hI hch
  set b := I.edgeAngle (y - fullTurn * n) with hb
  have hb' : I.edgeAngle y = b + fullTurn * n := by rw [hb, edge_turns hI]; ring
  have hfl : ⌊I.edgeAngle y / fullTurn⌋ = ⌊b / fullTurn⌋ + n := by
    rw [hb', add_div, mul_div_cancel_left₀ _ hT.ne', Int.floor_add_intCast]
  have hu : I.edgeAngle y - fullTurn * (⌊I.edgeAngle y / fullTurn⌋ : ℤ) = b - fullTurn * (⌊b / fullTurn⌋ : ℤ) := by
    rw [hfl, hb']; push_cast; ring
  have h1 := hc _ hy
  simp only [sub_add_cancel] at h1
  simp only [hu] at a1 a2
  have h2 := h1 a1 a2
  have h3 : I.outer.height p (I.edgeAngle y) = I.outer.height p b - n * p.r := by
    unfold OuterObservation.height
    rw [hu, hfl]; push_cast; ring
  rw [a3, h3]
  unfold turn
  linarith

/-- **The weight at a corner is above the critical one.** -/
theorem corner_crit (hp : p.good) (hI : I.marked) (hM : I.outer.matched p) {F : Sph} (hF : F ∈ I.receive (!second)) (hD : D.marked)
    (hpole : pole ∉ closure D.U) (hw : AnnularCut.terminalWord p second I A D w) {s : Side} {r : ℝ} (hr : 0 < r)
    (hpl : place D (s.sign * r) = (value F).im + fullTurn * (cornerTurn second s : ℤ))
    (hedge : ∀ x, r < x → D.chart (realPt (s.sign * x)) ∈ I.oneEdge) : crit p.q < w.cum s r := by
  have ho := hw.1.1
  have hL := lam_pos hp
  set n := cornerTurn second s with hn
  obtain ⟨c, hc, hc'⟩ := hM.2 (!second)
  set j := !second with hj
  have hN : ((w.breaks : Set ℝ) ∪ w.marks ∪ {x : ℝ | D.chart (realPt x) ∈ I.oneEdge ∧
      place D x - fullTurn * (⌊place D x / fullTurn⌋ : ℤ) ∈ I.rightBank.changes}).Countable :=
    (breaks_countable w).union (places_finite hD hpole).countable
  have hQ : ∀ᶠ x in 𝓝 (s.sign * r), I.edgeAngle (place D x - fullTurn * n) - fullTurn * I.outer.offsets j ∈ I.outer.receivers j := by
    have h1 : ContinuousAt (fun x => I.edgeAngle (place D x - fullTurn * n) - fullTurn * I.outer.offsets j) (s.sign * r) :=
      ((AnnularCut.edgeAngle_continuous I hI).continuousAt.comp ((place_cont hD hpole _).sub continuousAt_const)).sub continuousAt_const
    refine h1.eventually ((isOpen_Ioo : IsOpen (I.outer.receivers j)).mem_nhds ?_)
    show I.edgeAngle (place D (s.sign * r) - fullTurn * n) - fullTurn * I.outer.offsets j ∈ I.outer.receivers j
    rw [hpl, add_sub_cancel_right]
    exact hF.2
  obtain ⟨z, hz, hzN, h3, h5⟩ := pick ho s r hN hQ
  rw [mem_union, not_or] at hzN
  obtain ⟨hray, habs⟩ := ray_abs (s := s) (hr.trans hz)
  have hmk := hzN.1
  rw [mem_union, not_or] at hmk
  have h6 := N42_1Fin.heights_cum (k := p.q) ho hray hmk.2
  rw [habs, h5] at h6
  have hon := hedge z hz
  have hch : place D (s.sign * z) - fullTurn * (⌊place D (s.sign * z) / fullTurn⌋ : ℤ) ∉ I.rightBank.changes := fun h => hzN.2 ⟨hon, h⟩
  have h7 := hw.2.2 _ hmk.1 _ (edge_place hon) hch
  rw [height_turn (p := p) hI hc' h3 hch, h6] at h7
  have hchi : π * chi p.q = lam p.q * (2 - p.q / 2) := by
    have h11 := N42_1Angle.chi_lam_ratio (k := p.q) hp.1.1
    unfold avoid at h11
    have h12 : π * chi p.q = lam p.q * (π * (chi p.q / lam p.q)) := by field_simp
    rw [h12, h11]; ring
  have hq4 := hp.1.2
  have hq0 := hp.1.1
  have hd := hp.2.1
  have hd' := hp.2.2
  have hz0 := hr.trans hz
  have e1 : (0 < s.sign * z) ↔ s = .right := by
    cases s
    · simp [Side.sign, hz0.le]
    · simp [Side.sign, hz0]
  simp only [e1] at h7
  have key : lam p.q * (-2) < lam p.q * w.cum s r ∨ lam p.q * (p.q - 4) < lam p.q * w.cum s r := by
    cases s <;> cases second <;> simp only [cornerTurn, turn, Side.select, Side.sign, Bool.not_true, Bool.not_false, reduceCtorEq,
      Bool.false_eq_true, ite_true, ite_false] at hn hj h7 <;> rw [hn] at h7 <;> push_cast at h7 <;>
      rcases hc with hc | hc <;> rw [hc] at h7 <;>
      first | (left; simp [hj] at h7; linarith) | (right; simp [hj] at h7; linarith)
  unfold crit
  rcases key with h | h <;> have := lt_of_mul_lt_mul_left h hL.le <;> linarith

end IGBlueprint.Lib.N79_1RulApt
