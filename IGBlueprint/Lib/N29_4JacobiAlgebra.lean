import IGBlueprint.Lib.N29_4

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4

/-- The negative drift bound on the physical-time normalized gap,
expressed relative to the derivative of the total support gap. -/
theorem jacobi_physical_drift {p vL vR b W L R : ℝ} {n : ℤ} (hp : 0 < p)
    (hL : 0 < 2+vL ∧ 2+vL ≤ p/2) (hR : 0 < 2+vR ∧ 2+vR ≤ p/2)
    (hLW : L < W) (hWR : W < R) (hb : |b| *(R-L) ≤ p) (hn : n ≠ 0) :
    let X := (W-L)/(R-L)
    let d := 2/(R-W)+2/(W-L)
    let h := (2+vL-n*p)/(W-L)-(vR+n*p)/(R-W)+b
    if 0 < n then h-X*d ≤ -(p/8)*d else (d-h)-(1-X)*d ≤ -(p/8)*d := by
  let D := R-L
  let X := (W-L)/D
  let d := 2/(R-W)+2/(W-L)
  let h := (2+vL-n*p)/(W-L)-(vR+n*p)/(R-W)+b
  have hD : 0 < D := sub_pos.2 (hLW.trans hWR)
  have hX : 0 ≤ X ∧ X ≤ 1 := ⟨div_nonneg (sub_nonneg.2 hLW.le) hD.le,
    div_le_one_of_le₀ (by dsimp [D]; linarith) hD.le⟩
  have halg : (h-X*d)*((W-L)*(R-W)/D) =
      (2+vL-n*p)-(4+vL+vR)*X+b*D*X*(1-X) := by
    dsimp [h,d,X,D]
    field_simp [(sub_pos.2 hLW).ne',(sub_pos.2 hWR).ne',(sub_pos.2 (hLW.trans hWR)).ne']
    ring
  have hprod : d*((W-L)*(R-W)/D) = 2 := by
    dsimp [d,D]
    field_simp [(sub_pos.2 hLW).ne',(sub_pos.2 hWR).ne',(sub_pos.2 (hLW.trans hWR)).ne']
    ring
  have hcoef : 0 < (W-L)*(R-W)/D := div_pos (mul_pos (sub_pos.2 hLW) (sub_pos.2 hWR)) hD
  change if 0 < n then h-X*d ≤ -(p/8)*d else (d-h)-(1-X)*d ≤ -(p/8)*d
  split_ifs with hn'
  · apply le_of_mul_le_mul_right _ hcoef
    rw [halg,show -(p/8)*d*((W-L)*(R-W)/D) = -(p/8)*(d*((W-L)*(R-W)/D)) from by ring,hprod]
    exact (jacobi_drift_neg (by omega : 1 ≤ n) hp hL hR hX hD.le hb).trans_eq (by ring)
  · have hh := jacobi_drift_pos (by omega : n ≤ -1) hp hL hR hX hD.le hb
    apply le_of_mul_le_mul_right _ hcoef
    rw [show ((d-h)-(1-X)*d)*((W-L)*(R-W)/D) = -((h-X*d)*((W-L)*(R-W)/D)) from by ring,halg,
      show -(p/8)*d*((W-L)*(R-W)/D) = -(p/8)*(d*((W-L)*(R-W)/D)) from by ring,hprod]
    linarith

end IGBlueprint.Lib.N29_4
