import MoT.S04L3E

/-!
# L3, part F: the splitting at the last zero, for bounded continuous functions of the two parts
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.S04L3

open MoT.Lev MoT.S04L1

/-- **The splitting at the last zero**, for bounded continuous functions of the two parts. -/
theorem lintegral_split {v d : ℝ} (hv : 0 < v) (hd : 0 < d) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) (F : HalfPath →ᵇ ℝ≥0) :
    ∫⁻ x, (Φ (pre 0 x) : ℝ≥0∞) * F (post 0 x) ∂driftLaw v d 0 =
      (ENNReal.ofReal d * brg v d fun q => Φ q) * ∫⁻ x, (F (post 0 x) : ℝ≥0∞) ∂driftLaw v d 0 := by
  let one : ℝ≥0 × HalfPath →ᵇ ℝ≥0 := 1
  have hF : Measurable fun x => (F x : ℝ≥0∞) := F.continuous.measurable.coe_nnreal_ennreal
  have hfin : ∀ Φ' : ℝ≥0 × HalfPath →ᵇ ℝ≥0, ∫⁻ x, (Φ' (pre 0 x) : ℝ≥0∞) * F (post 0 x) ∂driftLaw v d 0 ≠ ∞ := fun Φ' => by
    refine ((lintegral_mono (g := fun _ => ((nndist Φ' 0 * nndist F 0 : ℝ≥0) : ℝ≥0∞)) fun x => ?_).trans_lt ?_).ne
    · rw [ENNReal.coe_mul]
      exact mul_le_mul' (ENNReal.coe_le_coe.2 (bcf_le Φ' _)) (ENNReal.coe_le_coe.2 (bcf_le F _))
    · simp only [lintegral_const, measure_univ, mul_one]; exact ENNReal.coe_lt_top
  have hbf : ∀ Φ' : ℝ≥0 × HalfPath →ᵇ ℝ≥0, brg v d (fun q => Φ' q) ≠ ∞ := fun Φ' => by
    have h1 : brg v d (fun q => Φ' q) ≤ brg v d (fun _ => 1) * (nndist Φ' 0 : ℝ≥0∞) := by
      simp only [brg]
      rw [← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono fun t => ?_
      simp only [lintegral_const, measure_univ, mul_one]
      gcongr
      refine (lintegral_mono fun w => ENNReal.coe_le_coe.2 (bcf_le Φ' _)).trans ?_
      simp
    refine ne_top_of_le_ne_top ?_ h1
    rw [brg_one hv hd]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  have h1 := ENNReal.Tendsto.mul (tendsto_atLast v hd Φ F) (Or.inr (ENNReal.mul_ne_top c₀_ne_top (hbf one)))
    (tendsto_past hv hd one) (Or.inr (ENNReal.mul_ne_top c₀_ne_top (hfin Φ)))
  have h2 := ENNReal.Tendsto.mul (tendsto_atLast v hd one F) (Or.inr (ENNReal.mul_ne_top c₀_ne_top (hbf Φ)))
    (tendsto_past hv hd Φ) (Or.inr (ENNReal.mul_ne_top c₀_ne_top (hfin one)))
  have h3 := tendsto_nhds_unique (h1.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact atLast_mul v hd (nice_psi hε Φ) (nice_psi hε one) hF fun x => ENNReal.coe_le_coe.2 (bcf_le F x))) h2
  have h4 : ∀ q, (one q : ℝ≥0∞) = 1 := fun q => rfl
  simp only [h4, one_mul, brg_one hv hd] at h3
  set I := ∫⁻ x, (Φ (pre 0 x) : ℝ≥0∞) * F (post 0 x) ∂driftLaw v d 0
  set J := ∫⁻ x, (F (post 0 x) : ℝ≥0∞) ∂driftLaw v d 0
  set b := brg v d fun q => Φ q
  have hcc : c₀ * c₀ ≠ 0 := mul_ne_zero c₀_ne_zero c₀_ne_zero
  have h5 : I * ENNReal.ofReal (1 / d) = J * b := by
    refine (ENNReal.mul_right_inj hcc (ENNReal.mul_ne_top c₀_ne_top c₀_ne_top)).1 ?_
    calc c₀ * c₀ * (I * ENNReal.ofReal (1 / d)) = c₀ * I * (c₀ * ENNReal.ofReal (1 / d)) := by ring
      _ = c₀ * J * (c₀ * b) := h3
      _ = _ := by ring
  have h6 : ENNReal.ofReal (1 / d) * ENNReal.ofReal d = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hd.ne', ENNReal.ofReal_one]
  calc I = I * ENNReal.ofReal (1 / d) * ENNReal.ofReal d := by rw [mul_assoc, h6, mul_one]
    _ = _ := by rw [h5]; ring

end MoT.S04L3
