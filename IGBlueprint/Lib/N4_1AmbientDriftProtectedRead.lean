import IGBlueprint.Lib.N4_1AmbientActualDrift

/-! The finite protected drift read is the restriction of the full
actual point tilt drift. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {W C : ℝ≥0 → Ω → ℝ}
    {ρ σ : Ω → ℝ≥0} {ζ : Ω → ℝ≥0∞} {G : Set Ω}

theorem ambient_drift_protected_read (ω : Ω) {z : ℂ}
    (hρ : ρ ω≤σ ω) (hζ : (ρ ω:ℝ≥0∞)<ζ ω) (hG : ω∈G) :
    (∫ u in below (fun ω => (ρ ω:ℝ≥0∞)) ω∩Ioi 0,
      -ambientProtectedCoeff W ζ ρ G z ω u*C u.toNNReal ω) =
      ∫ u in below (fun ω => (ρ ω:ℝ≥0∞)) ω∩Ioi 0,ambientActualDrift W C σ ω z u := by
  apply setIntegral_congr_fun ((measurableSet_below _ _).inter measurableSet_Ioi)
  intro u hu
  have huρ : ENNReal.ofReal u<(ρ ω:ℝ≥0∞) := hu.1
  have huσ := huρ.trans_le (ENNReal.coe_le_coe.2 hρ)
  simp only [ambientActualDrift,ambientProtectedCoeff,pkW,hG,mem_univ,huρ,huσ,huρ.trans hζ,
    ENNReal.ofReal_lt_top,true_and,ite_true]
  by_cases hz : z∈H <;> simp [hG,huρ.trans hζ,hz]

end IGBlueprint.Lib.N4_1
