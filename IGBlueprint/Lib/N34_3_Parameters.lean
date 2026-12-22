import IGBlueprint.LensFields
import IGBlueprint.Lib.N34_3Defs

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N34_3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- Parameter arithmetic for the wall flow, including the endpoint `k = 2`. -/
theorem Parameters (k : ℝ) (hk : 0 < k) (hu : k ≤ 2) :
    let p := Seed.flow k 0 0
    flowing k ∧ 0 < chi k ∧ p.r = period k ∧
    coneWord p (π*chi k) = Word.adjacent (-k/2) (-k/2) ∧
    avoid k ≤ -k/2 ∧ -2 < -k/2 ∧
    lam k - period k/4 = lam (dual k) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ k = r^2 :=
    ⟨Real.sqrt k, Real.sqrt_pos.2 hk, (Real.sq_sqrt hk.le).symm⟩
  intro p
  have hs : Real.sqrt (r^2) = r := Real.sqrt_sq hr.le
  have hl : lam (r^2) = π / r := by
    show π / Real.sqrt (r^2) = π / r
    rw [hs]
  have hc : chi (r^2) = 2/r - r/2 := by
    show 2 / Real.sqrt (r^2) - Real.sqrt (r^2) / 2 = 2/r - r/2
    rw [hs]
  have hd : lam (dual (r^2)) = π*r/4 := by
    have h4 : Real.sqrt (16/r^2) = 4/r := by
      rw [show (16:ℝ)/r^2 = (4/r)^2 by ring, Real.sqrt_sq (by positivity)]
    show π / Real.sqrt (16/r^2) = π*r/4
    rw [h4]; field_simp
  have hpr : p.r = (4 - r^2) * (π/r) := by
    show (2 - r^2 + fullTurn*0/lam (r^2) + 2) * lam (r^2) = _
    rw [hl]; ring
  have hchi : 0 < 2/r - r/2 := by
    have h : 2/r - r/2 = (4 - r^2)/(2*r) := by
      field_simp
      ring
    rw [h]; exact div_pos (by linarith) (by positivity)
  refine ⟨⟨hk, by linarith⟩, by rw [hc]; exact hchi, ?_, ?_, ?_, by linarith, ?_⟩
  · rw [hpr]
    show _ = 2 * π * chi (r^2)
    rw [hc]
    field_simp
    ring
  · have e2 : π * chi (r^2) / lam (r^2) - 2 = -(r^2)/2 := by
      rw [hl, hc]
      field_simp
      ring
    have e1 : (p.r - π*chi (r^2))/lam (r^2) - 2 = -(r^2)/2 := by
      rw [hpr, hl, hc]
      field_simp
      ring
    show Word.adjacent ((p.r - π*chi (r^2))/lam (r^2) - 2) (π*chi (r^2)/lam (r^2) - 2) = _
    rw [e1, e2]
  · show r^2/2 - 2 ≤ -(r^2)/2
    linarith
  · show lam (r^2) - 2 * π * chi (r^2) / 4 = lam (dual (r^2))
    rw [hl, hd, hc]
    field_simp
    ring

end IGBlueprint.Lib.N34_3
