import MoT.S06P6J

/-!
# P6, part K: the field beyond a legal cut, read in the words of part J
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P6

open Anc6 S03F3 S03F5 Sk06 S03F1 S04B2 S04L2

variable {Ψ : Fld rightStrip → Paths} {W : Set (Fld rightStrip)}

theorem coefSize_ne_top {H : Fld quantumStrip} (hH : GoodModes H) : coefSize (coefs H) ≠ ⊤ := by
  obtain ⟨C, h⟩ := hH.growth
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ (h 0))
  refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) le_add_self
  gcongr
  exact le_iSup₂_of_le (f := fun x (_ : x ∈ Icc ((0 : ℤ) : ℝ) ((0 : ℤ) + 1)) => ‖mode (n + 1) H x‖ₑ) 0 (by simp) le_rfl

/-- What is observed at the cut. -/
def obsOf (H : Fld quantumStrip) : Obs := (mode 0 H 0, coefs H)

theorem restrict_eq (d : ℝ) (H : Fld quantumStrip) : restrictField rightStrip H = beyond (mode 0 H 0) d (coefs H) (fresh d H) := by
  have e : known d H = fun z => mode 0 H 0 + d * z.re + tailFun (coefs H) z := by
    funext z
    unfold known Anc6.decay tailFun coefs
    simp only [sub_zero]
  unfold beyond fresh
  rw [e, sub_add_cancel]

/-- **The field at a legal cut.** Success, the distance, and the recentered field on `x > -l`. -/
theorem at_cut (R : Reads Ψ W) {c r : ℝ} {H : Fld quantumStrip} (hH : GoodModes H) (hr : mode 0 H 0 < r) (hG : fresh (-c) H ∈ W) :
    (HitsR r H ↔ (obsOf H, fresh (-c) H) ∈ Suc Ψ c r) ∧ (HitsR r H → distR r H = dst Ψ c r (obsOf H, fresh (-c) H)) ∧
      ∀ l : ℝ≥0, HitsR r H → (l : ℝ) ≤ distR r H →
        restrictField (farStrip l) (slide (distR r H) H) = farC Ψ W c r l (obsOf H, fresh (-c) H) := by
  have h := R.series _ hG
  have h1 := level_iff (c := c) hr h.rad_zero (f := mode 0 H) fun x hx => by
    lift x to ℝ≥0 using hx
    have := (fresh_modes hH h x).1
    rw [Real.toNNReal_coe, ← this]; ring
  have h2 : HitsR r H → distR r H = dst Ψ c r (obsOf H, fresh (-c) H) := fun h3 =>
    (h1.2 (h1.1.1 h3)).trans (congrArg _ (hitT (c := c) (a := r - mode 0 H 0) (Ψ (fresh (-c) H)).1).symm)
  refine ⟨h1.1, h2, fun l h3 h4 => ?_⟩
  have hg : (obsOf H, fresh (-c) H) ∈ Good Ψ W c r l := ⟨coefSize_ne_top hH, hG, h1.1.1 h3, (h2 h3) ▸ h4⟩
  unfold farC
  rw [ite_eq_left hg, ← h2 h3, ← farPart_restrict h4, restrict_eq (-c) H]
  rfl

end MoT.S06P6
