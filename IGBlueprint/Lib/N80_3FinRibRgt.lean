import IGBlueprint.Lib.N79_1PosPts
import IGBlueprint.Lib.N80_3FinDet

/-!
# Node 80.3, part `RibbonStep`: the right heights in a ribbon

`right_const`: where the ribbon of the path `j` ends, the outer edge shows one height, which depends on the outer data only.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

/-- The qualitative part of `EdgeStep` for one cut. -/
def EdgeOrd (I : AnnularCut) : Prop :=
  I.edgeAngle 0 = 0 ∧ (∀ y, I.edgeAngle (y + fullTurn) = I.edgeAngle y + fullTurn) ∧ StrictMono I.edgeAngle

theorem edgeOrd_of (hE : EdgeStep) {I : AnnularCut} (hI : I.marked) (h1 : 1 ≤ I.modulus) : EdgeOrd I := by
  obtain ⟨L, hL, h⟩ := hE
  obtain ⟨a, b, c⟩ := h I hI h1
  refine ⟨a, b, fun y y' hy => ?_⟩
  have := (c y y' hy.le).1
  have h2 : 0 < (y' - y) / L := div_pos (by linarith) (by linarith)
  linarith

theorem EdgeOrd.int {I : AnnularCut} (h : EdgeOrd I) (y : ℝ) (n : ℤ) : I.edgeAngle (y + fullTurn * n) = I.edgeAngle y + fullTurn * n := by
  have h1 : Function.Periodic (fun y => I.edgeAngle y - y) fullTurn := fun y => by simp only [h.2.1]; ring
  have h2 := h1.int_mul n y
  rw [mul_comm (n : ℝ)] at h2
  linarith

/-- The height of the receiver, with the angle of the path. -/
theorem right_const {p : PairParameters} {M : OuterObservation} (hm : M.matched p) (j : Bool) : ∃ c : ℝ,
    (c = π * chi p.q / 2 - lam p.q ∨ c = lam p.q - 3 * π * chi p.q / 2) ∧
    ∀ (I : AnnularCut) (m : Bool → ℝ) (η : ℝ), I.outer = M → EdgeOrd I → RibbonFits I m η →
      ∀ y : ℝ, |y - landing I m j| ≤ 2 * η * I.modulus → y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
        I.rightHeight p y + N79_1Pos.turn p j = c := by
  obtain ⟨c, hc, h⟩ := hm.2 j
  refine ⟨c, hc, fun I m η hI hE hR y hy hch => ?_⟩
  subst hI
  have hT := turn_pos
  set n : ℤ := ⌊y / fullTurn⌋ with hn
  set t := y - fullTurn * n with ht
  obtain ⟨t', ht', e'⟩ := turn_split 0 y
  rw [sub_zero, zero_add, ← hn] at e'
  have e1 : t' = t := by rw [ht]; linarith
  rw [e1] at ht'
  have t0 : t ≠ 0 := fun e => hch (by rw [e]; exact Finset.mem_insert_self _ _)
  have t1 : t ∈ Ioo 0 fullTurn := ⟨lt_of_le_of_ne ht'.1 t0.symm, ht'.2⟩
  have e2 : I.edgeAngle y = I.edgeAngle t + fullTurn * n := by rw [← hE.int]; congr 1; rw [ht]; ring
  have a1 : I.edgeAngle t ∈ Ioo 0 fullTurn := by
    refine ⟨by rw [← hE.1]; exact hE.2.2 t1.1, ?_⟩
    have := hE.2.2 t1.2
    have e3 := hE.2.1 0
    rw [zero_add, hE.1, zero_add] at e3
    rwa [e3] at this
  have e4 : ⌊I.edgeAngle y / fullTurn⌋ = n := by
    rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT]
    constructor <;> linarith [a1.1, a1.2]
  have e5 : I.edgeAngle y - fullTurn * (⌊I.edgeAngle y / fullTurn⌋ : ℤ) = I.edgeAngle t := by rw [e4, e2]; ring
  have a2 : I.edgeAngle t ∉ I.outer.boundary.changes := fun hmem => by
    refine hch (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, hmem, ?_⟩))
    exact hE.2.2.injective (Classical.epsilon_spec (p := fun y : ℝ => y ∈ Ico 0 fullTurn ∧ I.edgeAngle y = I.edgeAngle t) ⟨t, ⟨ht'.1, ht'.2⟩, rfl⟩).2
  have h1 := h _ (hR.1 j y hy)
  simp only [sub_add_cancel] at h1
  rw [e5] at h1
  have h2 := h1 a1 a2
  rw [← h2]
  show (if t ∈ Ioo 0 fullTurn then I.outer.boundary.value (I.edgeAngle t) else 0) - n * p.r + (if j then p.d else 0) =
    I.outer.boundary.value (I.edgeAngle y - fullTurn * (⌊I.edgeAngle y / fullTurn⌋ : ℤ)) - (⌊I.edgeAngle y / fullTurn⌋ : ℤ) * p.r + _
  rw [e5, e4, ite_eq_left t1]

end IGBlueprint.Lib.N80_3Fin
