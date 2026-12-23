import IGBlueprint.Lib.N33_1FinIAng
import IGBlueprint.Lib.N33_1FinDefs
import IGBlueprint.Lib.N27_3FinSeed

/-!
# Node 33.1: the radial path of a chord seen from an interior point

`rad a w u`: the chord `a` of the word `w` with weightless marks added at the root, read in the radial clock of `u`. Its
marks are those of `w.circular K u`: the right marks, the end of the chord, the left marks one turn on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open IGBlueprint.Lib.N6_3 (seeded)
open scoped NNReal ENNReal Real Interval Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The mark `j` of the side `s` as a function of real time. -/
def mrk (a : Drive) (s : Side) (j : ℕ) : ℝ → ℝ := fun r => a.V s j r.toNNReal

/-- The angles of the marks. -/
def radV (a : Drive) (nR nL : ℕ) (u : ℂ) (i : ℕ) : Angle := fun s =>
  if i < nR then an a.realDriver (mrk a .right i) u (tm a.realDriver u s)
  else if i = nR then rTh a.realDriver u s
  else if i < nR + 1 + nL then an a.realDriver (mrk a .left (nR + nL - i)) u (tm a.realDriver u s) + fullTurn
  else 0

/-- The radial path of the chord. -/
def rad (a : Drive) (w : Word) (u : ℂ) : Radial :=
  ⟨rW a.realDriver u, radV a (seeded w).right.length (seeded w).left.length u, ⊤⟩

/-! ### The marks of the circular word -/

theorem circ_length (w : Word) (K : ℝ) (u : ℂ) :
    (w.circular K u).data.length = (seeded w).right.length + 1 + (seeded w).left.length := by
  simp [Word.circular, seeded]; ring

theorem circ_right (w : Word) (K : ℝ) (u : ℂ) (j : ℕ) (hj : j < (seeded w).right.length) :
    (w.circular K u).data[j]? = some (2 * (u - ((seeded w).right[j]).1).arg, ((seeded w).right[j]).2, 0) := by
  have h1 : (w.circular K u).data = ((seeded w).right.map fun p => (2 * (u - p.1).arg, p.2, (0 : ℤ))) ++
      ([(fullTurn, w.balance K, 0)] ++ ((seeded w).left.reverse.map fun p => (2 * (u - p.1).arg + fullTurn, p.2, (0 : ℤ)))) := by
    rw [← List.append_assoc]; rfl
  rw [h1, List.getElem?_append_left (by simpa using hj)]
  simp [hj]

theorem circ_mid (w : Word) (K : ℝ) (u : ℂ) :
    (w.circular K u).data[(seeded w).right.length]? = some (fullTurn, w.balance K, 0) := by
  have h1 : (w.circular K u).data = ((seeded w).right.map fun p => (2 * (u - p.1).arg, p.2, (0 : ℤ))) ++
      ([(fullTurn, w.balance K, 0)] ++ ((seeded w).left.reverse.map fun p => (2 * (u - p.1).arg + fullTurn, p.2, (0 : ℤ)))) := by
    rw [← List.append_assoc]; rfl
  rw [h1, List.getElem?_append_right (by simp)]
  simp

theorem circ_left (w : Word) (K : ℝ) (u : ℂ) (j : ℕ) (hj : j < (seeded w).left.length) :
    (w.circular K u).data[(seeded w).right.length + (seeded w).left.length - j]? =
      some (2 * (u - ((seeded w).left[j]).1).arg + fullTurn, ((seeded w).left[j]).2, 0) := by
  have h1 : (w.circular K u).data = ((seeded w).right.map fun p => (2 * (u - p.1).arg, p.2, (0 : ℤ))) ++
      ([(fullTurn, w.balance K, 0)] ++ ((seeded w).left.reverse.map fun p => (2 * (u - p.1).arg + fullTurn, p.2, (0 : ℤ)))) := by
    rw [← List.append_assoc]; rfl
  rw [h1, List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  have h2 : (seeded w).right.length + (seeded w).left.length - j -
      ((seeded w).right.map fun p => (2 * (u - p.1).arg, p.2, (0 : ℤ))).length -
      [(fullTurn, w.balance K, (0 : ℤ))].length = (seeded w).left.length - 1 - j := by simp; omega
  rw [h2, List.getElem?_map, List.getElem?_reverse (by omega),
    show (seeded w).left.length - 1 - ((seeded w).left.length - 1 - j) = j by omega]
  simp [hj]

/-- The three kinds of marks. -/
theorem circ_cases (w : Word) (K : ℝ) (u : ℂ) (i : (w.circular K u).Idx) :
    (∃ j : Fin (seeded w).right.length, i.val = j.val ∧
      (w.circular K u).data.get i = (2 * (u - (seeded w).xR j).arg, (seeded w).ρR j, 0)) ∨
    (i.val = (seeded w).right.length ∧ (w.circular K u).data.get i = (fullTurn, w.balance K, 0)) ∨
    (∃ j : Fin (seeded w).left.length, i.val = (seeded w).right.length + (seeded w).left.length - j.val ∧
      (w.circular K u).data.get i = (2 * (u - (seeded w).xL j).arg + fullTurn, (seeded w).ρL j, 0)) := by
  have hi : i.val < (seeded w).right.length + 1 + (seeded w).left.length := i.2.trans_eq (circ_length w K u)
  have hg : (w.circular K u).data[i.val]? = some ((w.circular K u).data.get i) := by simp
  rcases lt_trichotomy i.val (seeded w).right.length with h | h | h
  · refine Or.inl ⟨⟨i.val, h⟩, rfl, ?_⟩
    rw [circ_right w K u i.val h] at hg
    exact (Option.some.inj hg).symm
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    rw [h, circ_mid] at hg
    exact (Option.some.inj hg).symm
  · refine Or.inr (Or.inr ⟨⟨(seeded w).right.length + (seeded w).left.length - i.val, by omega⟩, by simp; omega, ?_⟩)
    have := circ_left w K u ((seeded w).right.length + (seeded w).left.length - i.val) (by omega)
    rw [show (seeded w).right.length + (seeded w).left.length -
      ((seeded w).right.length + (seeded w).left.length - i.val) = i.val by omega, hg] at this
    exact Option.some.inj this

/-! ### The marks of a chord -/

variable {K : ℝ} {w v : Word} {a : Drive} {b : ℝ≥0 → ℝ} {u : ℂ} {τ : ℝ}

theorem mark_right (hP : InteractingSLE.IsIntegratedSLEPath K v.xL v.xR v.ρL v.ρR a.W (a.left v) (a.right v) b ⊤)
    (j : Fin v.right.length) : Mark a.realDriver (mrk a .right j) False := by
  obtain ⟨-, -, h0, -, -, -, -, -, hs, -, -, hi, -, -, he, -, hc, -⟩ := hP
  refine ⟨fun T hT => ?_, fun t ht => ?_, ?_, fun _ t _ => hs t.toNNReal ENNReal.coe_lt_top j, fun hf => hf.elim⟩
  · have := (hi T.toNNReal ENNReal.coe_lt_top j).neg
    rw [Real.coe_toNNReal T hT] at this
    refine this.congr fun r _ => ?_
    show -(a.W r.toNNReal - a.V .right j r.toNNReal)⁻¹ = (a.V .right j r.toNNReal - a.W r.toNNReal)⁻¹
    rw [← inv_neg, neg_sub]
  · have := he t.toNNReal ENNReal.coe_lt_top j
    rw [Real.coe_toNNReal t ht] at this
    show a.V .right j t.toNNReal = a.V .right j (0 : ℝ).toNNReal + _
    rw [Real.toNNReal_zero]
    exact this.trans (by rw [← h0 j]; rfl)
  · refine measure_mono_null (fun r hr => ?_) (hc j)
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hr
    exact ⟨hr.1, ENNReal.coe_lt_top, hr.2.symm⟩

theorem mark_left (hP : InteractingSLE.IsIntegratedSLEPath K v.xL v.xR v.ρL v.ρR a.W (a.left v) (a.right v) b ⊤)
    (j : Fin v.left.length) : Mark a.realDriver (mrk a .left j) True := by
  obtain ⟨-, h0, -, -, -, -, -, hs, -, -, hi, -, -, he, -, hc, -⟩ := hP
  refine ⟨fun T hT => ?_, fun t ht => ?_, ?_, fun hf => (hf trivial).elim, fun _ t _ => hs t.toNNReal ENNReal.coe_lt_top j⟩
  · have := (hi T.toNNReal ENNReal.coe_lt_top j).neg
    rw [Real.coe_toNNReal T hT] at this
    refine this.congr fun r _ => ?_
    show -(a.W r.toNNReal - a.V .left j r.toNNReal)⁻¹ = (a.V .left j r.toNNReal - a.W r.toNNReal)⁻¹
    rw [← inv_neg, neg_sub]
  · have := he t.toNNReal ENNReal.coe_lt_top j
    rw [Real.coe_toNNReal t ht] at this
    show a.V .left j t.toNNReal = a.V .left j (0 : ℝ).toNNReal + _
    rw [Real.toNNReal_zero]
    exact this.trans (by rw [← h0 j]; rfl)
  · refine measure_mono_null (fun r hr => ?_) (hc j)
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hr
    exact ⟨hr.1, ENNReal.coe_lt_top, hr.2.symm⟩

end IGBlueprint.Lib.N33_1Fin
