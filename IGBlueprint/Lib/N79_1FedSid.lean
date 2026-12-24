import IGBlueprint.Lib.N79_1FedHgt
import IGBlueprint.Lib.N79_1FedUni

/-!
# `follows_edge` of node 79.1: the sides

`back_side`: a real point of the cover at the time `s` which is not read into the earlier path lies, at the start, on the same arc between the
driver and the force. `edge_data`: the data of the inner edge at the height `y`, in terms of the angle `α y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N80_3Fin.Loc (Run)

/-- The point `b` is not on the lifted path up to `s`, nor on its translates. -/
def OffT (r : Radial) (s : ℝ≥0) (b : ℂ) : Prop := ∀ u ≤ s, ∀ k : ℤ, b ≠ radialCoverTip r.W u + k * (2 * π)

variable {r : Radial} {w x : ℝ} {s : ℝ≥0} {β : ℝ}

theorem back_left (h : Run w x r) (hb : OffT r s (radialCoverInv r.W s β)) (h1 : r.V 0 s ≤ β) (h2 : β ≤ r.W s) :
    ∃ b : ℝ, radialCoverInv r.W s β = b ∧ b ∈ Icc (w - x) w := by
  have h3 := N80_3Fin.Loc.arc_right h.gen h.force s β ⟨by linarith, h2⟩
  simp only [h.zero, h.mark] at h3
  rcases h3 with ⟨u, hu, e⟩ | ⟨y, hy, e⟩
  · exact absurd e.symm (by simpa using hb u hu.2 0)
  · exact ⟨y, e.symm, by linarith [hy.1], hy.2⟩

theorem back_right (h : Run w x r) (hb : OffT r s (radialCoverInv r.W s β)) (h1 : r.W s ≤ β) (h2 : β ≤ r.V 0 s + 2 * π) :
    ∃ b : ℝ, radialCoverInv r.W s β = b ∧ b ∈ Icc w (w - x + 2 * π) := by
  have h3 := N80_3Fin.Loc.arc_left h.gen h.force s β ⟨h1, by linarith⟩
  simp only [h.zero, h.mark] at h3
  rcases h3 with ⟨u, hu, e⟩ | ⟨y, hy, e⟩
  · exact absurd e.symm (by simpa using hb u hu.2 0)
  · exact ⟨y, e.symm, hy.1, by linarith [hy.2]⟩

theorem deck_at (hA : AllGen r.W) (s : ℝ≥0) (z : ℂ) (n : ℤ) :
    radialCoverInv r.W s (z + n * (2 * π)) = radialCoverInv r.W s z + n * (2 * π) := by
  have h := (radialCoverInv_spec hA.cont (hA.gen0 s)).2.2.2.2.2.2 z n
  rw [show z + n * (2 * π) = z + 2 * π * n by ring, h]; ring

theorem deck_up (h : Run w x r) (β : ℝ) : radialCoverInv r.W s ((β + 2 * π : ℝ) : ℂ) = radialCoverInv r.W s β + 2 * π := by
  have := deck_at h.gen s (β : ℂ) 1
  push_cast at this ⊢
  rw [one_mul] at this
  exact this

theorem off_up (hb : OffT r s (radialCoverInv r.W s β)) (h : Run w x r) (n : ℤ) :
    OffT r s (radialCoverInv r.W s ((β + n * (2 * π) : ℝ) : ℂ)) := by
  intro u hu k e
  have h1 := deck_at h.gen s (β : ℂ) n
  push_cast at e
  rw [h1] at e
  exact hb u hu (k - n) (by push_cast; linear_combination e)

theorem back_left' (h : Run w x r) (hb : OffT r s (radialCoverInv r.W s β)) (h1 : r.W s - 2 * π ≤ β) (h2 : β ≤ r.V 0 s) :
    ∃ b : ℝ, radialCoverInv r.W s β = b ∧ b ∈ Icc (w - 2 * π) (w - x) := by
  have h4 := off_up hb h 1
  rw [Int.cast_one, one_mul] at h4
  obtain ⟨b, e, hb1, hb2⟩ := back_right h h4 (by linarith) (by linarith)
  rw [deck_up h] at e
  exact ⟨b - 2 * π, by push_cast; linear_combination e, by linarith, by linarith⟩

theorem back_right' (h : Run w x r) (hb : OffT r s (radialCoverInv r.W s β)) (h1 : r.V 0 s + 2 * π ≤ β) (h2 : β ≤ r.W s + 2 * π) :
    ∃ b : ℝ, radialCoverInv r.W s β = b ∧ b ∈ Icc (w - x + 2 * π) (w + 2 * π) := by
  have h4 := off_up hb h (-1)
  have e1 : β + ((-1 : ℤ) : ℝ) * (2 * π) = β - 2 * π := by push_cast; ring
  rw [e1] at h4
  obtain ⟨b, e, hb1, hb2⟩ := back_left h h4 (by linarith) (by linarith)
  have h5 := deck_up (s := s) h (β - 2 * π)
  rw [sub_add_cancel, e] at h5
  exact ⟨b + 2 * π, by push_cast; exact h5, by linarith, by linarith⟩

/-! ### The data of the inner edge -/

variable {p : PairParameters} {I : AnnularCut} {α : ℝ → ℝ}

theorem lam_pos (hp : p.good) : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)

theorem lam_rho (hp : p.good) : lam p.q * (1 + p.ρ) = p.r - lam p.q := by
  have hl := (lam_pos hp).ne'
  unfold PairParameters.ρ PairParameters.left PairParameters.right
  field_simp; ring

theorem height_zero {y : ℝ} (h1 : I.driver ≤ y) (h2 : y < I.driver + 2 * π) :
    I.leftHeight p y + π * chi p.q / 2 = if y < I.force then -lam p.q else lam p.q - p.r := by
  have hn : ⌊(y - I.driver) / fullTurn⌋ = 0 := by
    rw [Int.floor_eq_iff]
    unfold fullTurn
    refine ⟨by rw [Int.cast_zero]; exact div_nonneg (by linarith) Real.two_pi_pos.le, ?_⟩
    rw [Int.cast_zero, zero_add, div_lt_one Real.two_pi_pos]; linarith
  unfold AnnularCut.leftHeight
  simp only [hn, Int.cast_zero, mul_zero, sub_zero, zero_mul]
  ring

theorem height_neg {y : ℝ} (h1 : I.driver - 2 * π ≤ y) (h2 : y < I.driver) :
    I.leftHeight p y + π * chi p.q / 2 = if y + 2 * π < I.force then p.r - lam p.q else lam p.q := by
  have hn : ⌊(y - I.driver) / fullTurn⌋ = -1 := by
    rw [Int.floor_eq_iff]
    unfold fullTurn
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ Real.two_pi_pos]; push_cast; linarith
    · rw [div_lt_iff₀ Real.two_pi_pos]; push_cast; linarith
  unfold AnnularCut.leftHeight
  simp only [hn]
  rw [show y - fullTurn * ((-1 : ℤ) : ℝ) = y + 2 * π by unfold fullTurn; push_cast; ring]
  push_cast
  split_ifs <;> ring

/-- **The data of the inner edge**, on the four arcs. -/
theorem edge_data (hp : p.good) (hs : I.separated) (hanti : StrictAnti α) (hper : ∀ y, α (y + 2 * π) = α y - 2 * π) (y : ℝ) :
    (α y ∈ Ioo (α I.force) (α I.driver) → I.leftHeight p y + π * chi p.q / 2 = -lam p.q) ∧
    (α y ∈ Ioo (α I.driver - 2 * π) (α I.force) → I.leftHeight p y + π * chi p.q / 2 = -(lam p.q * (1 + p.ρ))) ∧
    (α y ∈ Ioo (α I.driver) (α I.force + 2 * π) → I.leftHeight p y + π * chi p.q / 2 = lam p.q) ∧
    (α y ∈ Ioo (α I.force + 2 * π) (α I.driver + 2 * π) → I.leftHeight p y + π * chi p.q / 2 = lam p.q * (1 + p.ρ)) := by
  have hdown : ∀ z, α (z - 2 * π) = α z + 2 * π := fun z => by have := hper (z - 2 * π); rw [sub_add_cancel] at this; linarith
  have hsep : I.force - I.driver ∈ Ioo (0 : ℝ) (2 * π) := hs
  rw [lam_rho hp]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have a1 := hanti.lt_iff_gt.1 h.1
    have a2 := hanti.lt_iff_gt.1 h.2
    rw [height_zero a2.le (by linarith [hsep.2]), ite_eq_left a1]
  · rw [← hper] at h
    have a1 := hanti.lt_iff_gt.1 h.1
    have a2 := hanti.lt_iff_gt.1 h.2
    rw [height_zero (by linarith [hsep.1]) a1, ite_eq_right (not_lt.2 a2.le)]; ring
  · rw [← hdown] at h
    have a1 := hanti.lt_iff_gt.1 h.1
    have a2 := hanti.lt_iff_gt.1 h.2
    rw [height_neg (by linarith [hsep.1]) a1, ite_eq_right (by linarith)]
  · rw [← hdown, ← hdown] at h
    have a1 := hanti.lt_iff_gt.1 h.1
    have a2 := hanti.lt_iff_gt.1 h.2
    rw [height_neg a2.le (by linarith [hsep.2]), ite_eq_left (by linarith)]

end IGBlueprint.Lib.N79_1Fed
