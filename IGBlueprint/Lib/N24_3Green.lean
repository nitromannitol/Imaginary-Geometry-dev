import IGBlueprint.Lib.N24_3Gaussian
import IGBlueprint.Lib.N21_2GreenTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib SupercriticalConformalCovariance

/-- The Gaussian characteristic identity on all ambient tests is
conformally transported on the same observation sigma field. The
remaining geometry enters solely as the exact image of each open
surviving set, allowing ambient tests crossing the trace. -/
theorem chart_greenGiven {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {𝒢 : MeasurableSpace Ω} {c : InteriorChart} (hc : c.good)
    (k : ℝ) {h M : Ω → Fld c.U} {A : Ω → Set ℂ} {A' : Ω → Set ℂ}
    (hG : @GreenGiven c.U Ω mΩ P 𝒢 h M A)
    (hA : ∀ᵐ ω ∂P,IsOpen (A ω) ∧ IsOpen (A' ω) ∧ A' ω⊆points c.V ∧
      c.g '' A' ω=A ω) :
    @GreenGiven c.V Ω mΩ P 𝒢 (fun ω=>c.write k (h ω)) (fun ω=>c.write k (M ω)) A' := by
  let F := c.write k
  have hF := measurable_chart_write hc k
  have hg := (chart_bijections hc).2
  refine ⟨hF.comp_aemeasurable hG.1,?_,?_⟩
  · intro B hB
    exact hG.2.1 (F ⁻¹' B) (hF hB)
  · intro φ
    let ψ := confPushTest hg φ
    let d := ∫ z,(-chi k*c.a z)*φ z
    let a := cis d
    have he (f : Fld c.U) : F f φ=f ψ+d := chart_write_apply hc k f φ
    have hEq : (fun ω=>cis (F (h ω) φ))=a • (fun ω=>cis (h ω ψ)) := by
      funext ω
      rw [he]
      change cis (h ω ψ+d)=cis d*cis (h ω ψ)
      unfold cis
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    change condExp 𝒢 P (fun ω=>cis (F (h ω) φ))=ᵐ[P] _
    rw [hEq]
    refine (condExp_smul a (fun ω=>cis (h ω ψ)) 𝒢).trans ?_
    filter_upwards [hG.2.2 ψ,hA] with ω hω ⟨hAo,hA'o,hsub,himg⟩
    change a*condExp 𝒢 P (fun ω=>cis (h ω ψ)) ω=charGaussian (F (M ω) φ) (greenCov (A' ω) φ φ)
    rw [hω,he]
    have hcov := N4_1.greenCov_subdomain_transport hg hsub hA'o hAo himg φ φ
    change greenCov (A ω) ψ ψ=greenCov (A' ω) φ φ at hcov
    rw [hcov]
    unfold a cis charGaussian
    rw [←Complex.exp_add,Complex.ofReal_add]
    congr 1 <;> ring

end IGBlueprint.Lib.N24_3
