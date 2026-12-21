import IGBlueprint.Lib.N62_4ChartLawRoom
import IGBlueprint.Lib.N62_4CompactSlope
import IGBlueprint.Lib.N62_4NormalizedLog

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex MeasureTheory
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw

/-- The composition of an auxiliary code on the compact-image room
event with any normalized univalent disk coordinate is again an actual
good univalent code. This supplies precisely the Borel launch geometry
used in the simultaneous null-set transfer. -/
theorem chart_compose_univ {L ℓ : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (ball 0 1)) (hLi : InjOn L (ball 0 1)) (hL0 : L 0=0)
    (hℓ : DifferentiableOn ℂ ℓ (ball 0 1))
    (hℓd : ∀ z∈ball (0:ℂ) 1,exp (ℓ z)=deriv L z)
    (hℓr : ∀ n : ℕ,(iteratedDeriv n ℓ 0).im=0)
    {X : ℕ→ℝ} (hX : Good X) (hU : Univ X)
    {ρ : ℝ} (hρ : ρ<1) (hK : primCode X '' closedBall (0:ℂ) 1⊆closedBall 0 ρ) :
    (AbsGood (composeCode ℓ X) ∧ Univ (composeCode ℓ X)) ∧
      EqOn (logCode (composeCode ℓ X)) (fun z=>logCode X z+ℓ (primCode X z)) (ball 0 1) ∧
      EqOn (primCode (composeCode ℓ X)) (L ∘ primCode X) (ball 0 1) := by
  have hLder (z : ℂ) (hz : z∈ball (0:ℂ) 1) : HasDerivAt L (exp (ℓ z)) z := by
    rw [hℓd z hz]
    exact (hL.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  obtain ⟨hAbs,hA,hF⟩ := chart_compose hℓ (fun n=>conj_eq_iff_im.mpr (hℓr n)) hLder hL0 hX
  have hρ0 : 0≤ρ := by
    have h := hK ⟨0,mem_closedBall_self (by norm_num),primCode_zero X⟩
    simpa using h
  obtain ⟨C,hC,hSlope⟩ := exists_closed_disk_lower_slope hL hLi hρ0 hρ
  obtain ⟨q,hq⟩ := hU
  obtain ⟨N,hN⟩ := exists_nat_ge (((q:ℝ)+1)*C)
  refine ⟨⟨hAbs,⟨N,?_⟩⟩,hA,hF⟩
  intro z hz w hw
  have hZ := hK (mem_image_of_mem (primCode X) (ball_subset_closedBall hz))
  have hW := hK (mem_image_of_mem (primCode X) (ball_subset_closedBall hw))
  have h1 := hq z hz w hw
  have h2 := hSlope (primCode X z) hZ (primCode X w) hW
  rw [hF z hz,hF w hw]
  calc
    ‖w-z‖≤((q:ℝ)+1)*‖primCode X w-primCode X z‖ := h1
    _≤((q:ℝ)+1)*(C*‖L (primCode X w)-L (primCode X z)‖) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _≤((N:ℝ)+1)*‖L (primCode X w)-L (primCode X z)‖ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)

end IGBlueprint.Lib.N62_4
