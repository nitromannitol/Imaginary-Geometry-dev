import IGBlueprint.Lib.N4_1AmbientPkDilation
import IGBlueprint.Lib.N4_1AmbientTestedPull
import InteractingSLE.Spec.Sec7.CounterflowProbDilation

/-! Exact tested coefficient read under positive real dilation of the
reference stage, including the zero coefficient after its cap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt N2_2Integrand InteractingSLE.Sec7.Dilation
variable {Ω : Type} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

theorem ambient_tested_dilation_read {c : ℝ≥0} (hc : c≠0) (ξ ξ' : HTest)
    (hpush : ∀ f, against f ξ'=against (fun z => f (z/(√(c:ℝ):ℂ))) ξ)
    (ω : Ω) {u : ℝ} (hu : 0≤u) :
    ambientTestedPoisson (dilProc c W) (fun ω => σ ω/c) ξ' ω (u/(c:ℝ))*(√(c:ℝ))⁻¹=
      ambientTestedPoisson W σ ξ ω u := by
  let a := √(c:ℝ)
  have hcpos : 0<(c:ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have ha : 0<a := Real.sqrt_pos.2 hcpos
  have hca : a^2=(c:ℝ) := Real.sq_sqrt c.coe_nonneg
  have hV : Ito.rpath (dilProc c W · ω)=fun t => Ito.rpath (W · ω) (a^2*t)/a := by
    funext t
    change a⁻¹*W (c*t.toNNReal) ω=W (a^2*t).toNNReal ω/a
    rw [hca,Real.toNNReal_mul c.coe_nonneg,Real.toNNReal_coe,div_eq_mul_inv,mul_comm]
  have hVcut : ENNReal.ofReal (u/(c:ℝ))<((σ ω/c:ℝ≥0):ℝ≥0∞) ↔ ENNReal.ofReal u<(σ ω:ℝ≥0∞) := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal (div_nonneg hu hcpos.le) ENNReal.coe_ne_top,
      ENNReal.ofReal_lt_iff_lt_toReal hu ENNReal.coe_ne_top]
    simp only [ENNReal.coe_toReal,NNReal.coe_div]
    exact div_lt_div_iff_of_pos_right hcpos
  have hpoint (z : ℂ) :
      ambientProtectedCoeff (dilProc c W) (fun _ => ⊤) (fun ω => σ ω/c) univ (z/(a:ℂ)) ω (u/(c:ℝ)) =
      a*ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω u := by
    have hzH : z/(a:ℂ)∈H ↔ z∈H := by
      change 0<(z/(a:ℂ)).im ↔ 0<z.im
      rw [div_eq_mul_inv,←ofReal_inv,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add]
      exact mul_pos_iff_of_pos_right (inv_pos.2 ha)
    by_cases hcut : ENNReal.ofReal u<(σ ω:ℝ≥0∞)
    · unfold ambientProtectedCoeff
      simp only [mem_univ,true_and,hcut,hVcut,ite_true,pkW,ENNReal.ofReal_lt_top,
        max_eq_left hu,max_eq_left (div_nonneg hu hcpos.le),hzH]
      by_cases hz : z∈H
      · have hz' : z/(a:ℂ)∈H := hzH.2 hz
        simp only [mem_univ,ENNReal.ofReal_lt_top,hz,hz',and_self,ite_true]
        rw [hV,ambient_pk_dilation (Ito.rpath (W · ω)) ha (div_nonneg hu hcpos.le) hz,hca,
          mul_div_cancel₀ _ hcpos.ne']
      · have hz' : z/(a:ℂ)∉H := fun h => hz (hzH.1 h)
        simp [hz,hz']
    · simp only [ambientProtectedCoeff,mem_univ,true_and,hVcut,hcut,ite_false,mul_zero]
  rw [show ambientTestedPoisson (dilProc c W) (fun ω => σ ω/c) ξ' ω (u/(c:ℝ)) =
      against (fun z => -ambientProtectedCoeff (dilProc c W) (fun _ => ⊤) (fun ω => σ ω/c) univ z ω (u/(c:ℝ))) ξ' from rfl,
    hpush]
  unfold against ambientTestedPoisson
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (-ambientProtectedCoeff (dilProc c W) (fun _ => ⊤) (fun ω => σ ω/c) univ (z/(a:ℂ)) ω (u/(c:ℝ)))*ξ z*a⁻¹=
      (-ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω u)*ξ z
    rw [hpoint]
    field_simp [ha.ne'] <;> ring

end IGBlueprint.Lib.N4_1
