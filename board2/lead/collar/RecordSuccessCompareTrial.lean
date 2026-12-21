import IGBlueprint.Lib.N4_1RecordControlVector

/-! Equal driver prefixes through the canonical local stop identify
success in the original and reference records. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {nL nR mL mR : ℕ}

theorem record_success_agrees_prefix
    (q a : ℝ) (K : Set ℂ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    {w v : ℝ≥0 → ℝ} (hv : Continuous v) {σ σ' L : ℝ≥0} {N : ℝ}
    (hc : Continuous (recordControlEnvelope q a K xL ρL xR ρR eL eR w σ))
    (hc' : Continuous (recordControlEnvelope q a K xL ρL xR ρR eL eR v σ'))
    (hin : recordControlStop σ L N
      (recordControlEnvelope q a K xL ρL xR ρR eL eR w σ)≤σ')
    (he : EqOn w v (Icc 0 (recordControlStop σ L N
      (recordControlEnvelope q a K xL ρL xR ρR eL eR w σ))))
    (hfull : recordControlStop σ L N
      (recordControlEnvelope q a K xL ρL xR ρR eL eR w σ)=σ → σ'=σ) :
    (successfulRecord σ L N (recordControlEnvelope q a K xL ρL xR ρR eL eR w σ) ↔
      successfulRecord σ' L N (recordControlEnvelope q a K xL ρL xR ρR eL eR v σ')) ∧
      (successfulRecord σ L N (recordControlEnvelope q a K xL ρL xR ρR eL eR w σ) →
        recordControlStop σ L N (recordControlEnvelope q a K xL ρL xR ρR eL eR w σ)=σ) := by
  let Y := recordControlEnvelope q a K xL ρL xR ρR eL eR w σ
  let Z := recordControlEnvelope q a K xL ρL xR ρR eL eR v σ'
  have hY (t : ℝ≥0) : Y t=Y (min t σ) := by simp [Y,recordControlEnvelope,min_assoc]
  have hZ (t : ℝ≥0) : Z t=Z (min t σ') := by simp [Z,recordControlEnvelope,min_assoc]
  have hτ : recordControlStop σ L N Y≤σ := min_le_right _ _
  exact successfulRecord_agrees hc hc' hY hZ hin
    (recordControlEnvelope_prefix hv hτ hin he q a K xL ρL xR ρR eL eR) hfull

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_success_agrees_prefix
