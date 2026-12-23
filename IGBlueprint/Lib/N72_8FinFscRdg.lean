import IGBlueprint.Lib.N72_7FinFkrAsm

/-!
# Node 72.8: the reading of the word `Wc` on the left line
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Fsc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (bs)
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc)

/-- **The reading of the word `Wc` on the left line**: the walk of the left side has the weight `-2` there. -/
theorem wc_reading {d : Candidate} {K : ℝ} (hK : 4 < K) (hd : d.e = pole) {y : ℝ} (hy : y + d.x < 0) :
    y ∉ (bs d K (Wc K)).changes ∧ (bs d K (Wc K)).reading (dual K) (Side.left).θ .left y = -2 := by
  have hK0 : 0 < K := by linarith
  have e1 : bs d K (Wc K) = ((Wc K).outerSteps K).moved d.x := by unfold bs Candidate.profile; rw [ite_eq_left hd]
  rw [e1]
  constructor
  · intro h
    simp only [Steps.moved, Word.outerSteps, Steps.exchangeBanks, Word.wallData, Word.breaks, Wc, Word.one, Side.select, Finset.mem_image, Finset.mem_insert] at h
    obtain ⟨t, ht, e⟩ := h
    have h' : t = 0 ∨ 0 = t := by simpa using ht
    have : t = 0 := h'.elim id Eq.symm
    subst this; linarith
  · have hn : 0 < -(y + d.x)⁻¹ := neg_pos.2 (inv_lt_zero.2 hy)
    have h1 : (Wc K).heights K (-(y + d.x)⁻¹) = π / √K * (1 + crit K) := by
      unfold Word.heights InteractingSLE.forceBoundaryData
      rw [ite_eq_right (not_lt.2 hn.le)]
      simp [Wc, Word.one, Side.select, Word.ρR, Word.xR, hn.le]
      left
      show ((Finset.univ : Finset (Fin 1)).card : ℝ) * _ = _
      simp
    have hs : 0 < √K := Real.sqrt_pos.2 hK0
    have hq : √K * √K = K := Real.mul_self_sqrt hK0.le
    have hk : √(16 / K) = 4 / √K := by
      rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold Steps.reading Steps.moved Word.outerSteps Steps.exchangeBanks Word.wallData
    simp only []
    rw [h1, ite_eq_left hy]
    have hlam : lam (16 / K) = π / √(16 / K) := rfl
    have hchi : chi (16 / K) = 2 / √(16 / K) - √(16 / K) / 2 := rfl
    unfold dual Side.θ crit
    rw [hlam, hchi, hk]
    simp only [Side.sign]
    have hpi := Real.pi_pos.ne'
    field_simp
    nlinarith [hq]

end IGBlueprint.Lib.N72_8Fin.Fsc
