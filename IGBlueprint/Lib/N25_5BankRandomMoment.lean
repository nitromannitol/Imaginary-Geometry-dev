import IGBlueprint.Lib.N25_5BankKernelBound
import IGBlueprint.Lib.N25_5BankRandomPull
import IGBlueprint.Lib.N25_5BankRead
import IGBlueprint.Lib.N25_5BankKernelIntegral

/-! The actual chart-pulled residual has the uniform collar moment bound
on the original experiment. The chart is observed at the conditioning
sigma algebra, and all chart tests share the same almost-sure kernel
identity. No integrability of a mean lift is assumed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open IGBlueprint LQGMetric

open scoped N25Bank

namespace IGBlueprint.Lib.N25_5BankRandomMoment

open N25_5BankRectangle N25_5BankPairing N25_5BankKernelBound N25_5BankKernelIntegral

/-- Every pulled residual has a measurable version, with a uniform
square-integral bound for every deterministic compact test in a collar. -/
theorem exists_pulled_residual {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {U : Window} {A B : Ω → Window} {Y : Ω → Fld U} {f : Ω → ℂ → ℂ} {r : ℝ}
    (h : letI := mΩ; GreenGiven P G Y (fun _ => 0) (points ∘ B))
    (hf : letI := mΩ; Recorded P G f)
    (hs : ∀ᵐ ω ∂P, B ω ≤ A ω ∧ A ω ≤ U ∧ BankChartHyp[points (A ω), r, f ω]) :
    ∃ R : Ω → Fld (hCap r), AEMeasurable R P ∧
      (∀ᵐ ω ∂P, R ω = pullAdd (hCap r) (f ω) (fun _ => 0) (Y ω)) ∧
      ∀ {a b e s : ℝ}, a ≤ b → 0 ≤ e → s < r → bankRect a b e ⊆ ball 0 s →
        ∀ {O : Set ℂ}, IsOpen O → O ⊆ points (hCap r) → O ⊆ bankRect a b e →
        ∀ ψ : Test (hCap r), tsupport ψ ⊆ O →
        (∫⁻ ω, ENNReal.ofReal ((R ω ψ)^2) ∂P) ≤ ENNReal.ofReal (2*Real.pi*e^2*(∫ z, (ψ z)^2)) := by
  letI := mΩ
  let V := hCap r
  have hY := N25_5BankResidual.residual_aemeasurable h
  have hc : ∀ᵐ ω ∂P, DifferentiableOn ℂ (f ω) (points V) ∧ InjOn (f ω) (points V) ∧
      MapsTo (f ω) (points V) (points U) := by
    filter_upwards [hs] with ω ⟨hBA,hAU,hchart⟩
    let F := bankBijection hchart
    have hW : bankImage hchart ≤ A ω := image_subset_iff.2 hchart.2.2.2.1
    exact ⟨F.1,F.2.injOn,fun z hz => hAU (hW (F.2.mapsTo hz))⟩
  obtain ⟨L,hL,hRead⟩ := N25_5BankRandomPull.exists_recorded_pullback hf hc
  have hid : Measurable[mΩ,G] (id : Ω → Ω) := measurable_id.mono hG le_rfl
  let R (ω : Ω) := L (ω,Y ω)
  have hM : Measurable[mΩ,(G.prod inferInstance)] (fun ω => (ω,hY.mk Y ω)) :=
    hid.prodMk hY.measurable_mk
  have hR : AEMeasurable R P := by
    refine ⟨fun ω => L (ω,hY.mk Y ω),hL.comp hM,?_⟩
    filter_upwards [hY.ae_eq_mk] with ω hw
    exact congrArg (fun T => L (ω,T)) hw
  let κ := residualMeasure mΩ G P Y
  obtain ⟨hκm,hκp,hκchar,hκjoint⟩ := N25_5BankKernel.residual_measure_spec hG h
  have hChars : ∀ᵐ ω ∂P, BankChars (κ ω) (B ω) := by
    have he (j : N25_5BankDenseMoment.SupportIdx U × ℕ × ℚ) :=
      hκchar ((j.2.2 : ℝ) • N25_5BankDenseMoment.supportTest j.1 j.2.1)
    filter_upwards [ae_all_iff.2 he] with ω hω
    exact fun j n q => hω (j,n,q)
  refine ⟨R,hR,hRead.mono (fun ω he => he (Y ω)),?_⟩
  intro a b e s hab he hs' hRect O hO hOV hOR ψ hψ
  let F (p : Ω × Fld U) := ENNReal.ofReal ((L p ψ)^2)
  have hFm : Measurable[(G.prod inferInstance)] F :=
    ENNReal.measurable_ofReal.comp (((measurable_distOn_apply ψ).comp hL).pow_const 2)
  have heq := lintegral_residualMeasure hG hY hFm
  change (∫⁻ ω, ENNReal.ofReal ((R ω ψ)^2) ∂P) = ∫⁻ ω, ∫⁻ T, F (ω,T) ∂κ ω ∂P at heq
  rw [heq]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2*Real.pi*e^2*(∫ z, (ψ z)^2)) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hs,hRead,hChars] with ω ⟨hBA,hAU,hchart⟩ hLω hKω
      letI : IsProbabilityMeasure (κ ω) := hκp ω
      have hle := bankKernel_sq_le hchart hAU hBA (κ ω) hKω hab he hs' hRect hO hOV hOR ψ hψ
      refine le_of_eq_of_le (lintegral_congr fun T => ?_) hle
      change ENNReal.ofReal ((L (ω,T) ψ)^2) = _
      rw [hLω T,N25_5BankRead.pullAdd_zero_bank hchart hAU]
    _ = _ := by simp

end IGBlueprint.Lib.N25_5BankRandomMoment
