import IGBlueprint.Lib.N4_1AmbientFieldMeanAssemble
import IGBlueprint.Lib.N4_1AmbientTestedCommonCompare
import IGBlueprint.Lib.N4_1AmbientBrownianStop

/-! The actual local reference tested integral identifies the original
closed conditional mean, after averaging the actual point correction. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper Classical InteractingSLE InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand N2_2Adapt

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F Q]
    {σ : Ω → ℝ≥0} {β M B G D I C W V : ℝ≥0 → Ω → ℝ} {s a : ℝ≥0 → Ω → ℝ≥0}

set_option maxHeartbeats 1000000 in
theorem ambient_one_launch_tested_mean
    (hQP : Q ≪ P)
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hs : ∀ ω, StrictMono (s · ω)) (hInv : ∀ u ω, s (a u ω) ω=u)
    (hInv' : ∀ t ω, a (s t ω) ω=t)
    (hs0 : ∀ ω, s 0 ω=0) (hsc : ∀ ω, Continuous (s · ω)) (hac : ∀ ω, Continuous (a · ω))
    (hsm : ∀ t, Measurable[F t] (s t)) (hSb : ∀ u, ∃ R, ∀ ω, a u ω≤R)
    {T U N : ℝ≥0} (hT : ∀ ω, σ ω≤T) (hSN : ∀ ω, T≤a N ω)
    (hU : ∀ ω, s (σ ω) ω≤U) (hσ : IsStoppingTime F (stopE σ))
    (hM : IsFilteredBrownianReal F M Q) (hMc : ∀ ω, Continuous (M · ω))
    (hβ : IsFilteredBrownianReal F β P) (hβc : ∀ ω, Continuous (β · ω))
    (hB : IsFilteredBrownianReal (samplingFiltration ha ham) B Q) (hBc : ∀ ω, Continuous (B · ω))
    (hG : Martingale G F Q) (hGc : ∀ ω, Continuous (G · ω))
    (hGB : ∀ ω t, t≤σ ω → G t ω=B (s t ω) ω)
    (hDm : ∀ t, Measurable[F t] (D t)) (hDc : ∀ ω, Continuous (D · ω))
    (hcross : Martingale (fun t ω => G t ω*M (min t (σ ω)) ω-
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) F Q)
    (hIe : ∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2)
    (hsi : ∀ ω t, t≤σ ω → (s t ω:ℝ)=I t ω)
    {K ε Kc : ℝ} (hK : 0≤K) (hε : 0<ε) (hKc : 0≤Kc)
    (hMK : ∀ ω t, |M (min t (σ ω)) ω|≤K) (hDpos : ∀ ω t, t≤σ ω → ε≤D t ω)
    (hMβ : ∀ ω t, t≤σ ω → M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω)
    (hCc : ∀ ω, Continuous (C · ω)) (hCK : ∀ ω t, t≤σ ω → |C t ω|≤Kc)
    (hV : ∀ t, Measurable[samplingFiltration ha ham t] (V t)) (hVc : ∀ ω, Continuous (V · ω))
    (φ φ' : HTest) {ψ : ℂ → ℂ} (hψ : Measurable ψ)
    (hpush : ∀ f, against f φ'=against (f ∘ ψ) φ)
    (hp : IsIntegrand F (ambientTestedPoisson W σ φ) (greenCov (points hWin) φ φ))
    (hb : IsIntegrand (samplingFiltration ha ham) (ambientTestedPoisson V (fun ω => s (σ ω) ω) φ')
      (greenCov (points hWin) φ' φ'))
    {mOld mNew : ℝ} {M₀ : Ω → ℝ}
    (hOld : TendstoInMeasure P (predSum (stoppedProcess β (stopE σ)) (ambientTestedPoisson W σ φ))
      atTop (fun ω => mOld-M₀ ω))
    (hσm : Measurable σ) (hWc : ∀ ω, Continuous (W · ω))
    {J : Set ℂ} (hJm : MeasurableSet J)
    (hgm : Measurable (fun p : Ω × (ℂ × ℝ) => ambientDiscrepancy W V D s σ J ψ p.1 p.2.1 p.2.2))
    (hgs : ∀ t : ℝ≥0, @Measurable (ℝ × (Ω × ℂ)) ℝ
      ((borel ℝ).prod (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 (borel ℂ)) t)) _
      (fun p => ambientDiscrepancy W V D s σ J ψ p.2.1 p.2.2 (min p.1 (t:ℝ))))
    (hbound : ∀ ω, ∃ R : ℝ, ∀ z u, |ambientDiscrepancy W V D s σ J ψ ω z u|≤R)
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hμH : ∀ᵐ z ∂μ,z∈H) (hheight : Integrable Complex.im μ)
    {b : ℂ → ℝ} (hbμ : Measurable b) {L : ℝ} (hL : 0≤L) (hbL : ∀ z, |b z|≤L) (hbJ : ∀ z∉J,b z=0)
    (hread : ∀ f, against f φ=∫ z,b z*f z ∂μ)
    (hCKfull : ∀ ω t, |C t ω|≤Kc)
    {m : ℂ → ℝ} {d : Ω × ℂ → ℝ} (hm : Integrable (fun z => m z*b z) μ) (hmm : Measurable m)
    (hdm : Measurable d) (hVm : Measurable (ambientPointDrift W C σ)) :
    let g := fun p : Ω × ℂ => ambientDiscrepancy W V D s σ J ψ p.1 p.2
    (∀ n : ℕ, ∀ᵐ z ∂μ, TendstoInMeasure (Q.restrict (ambientCoeffEvent μ g n))
      (predSum (stoppedProcess M (stopE σ)) (fun ω u => ambientClip n (g (ω,z) u))) atTop
      (fun ω => d (ω,z)-m z+J.indicator (fun z => ambientPointDrift W C σ (ω,z)) z)) →
    ∃ Jref : Ω → ℝ, MemLp Jref 2 Q ∧
      TendstoInMeasure Q (predSum (stoppedProcess B (stopE (fun ω => s (σ ω) ω)))
        (ambientTestedPoisson V (fun ω => s (σ ω) ω) φ')) atTop Jref ∧
      M₀=ᵐ[Q] fun ω => mOld+against m φ-Jref ω-against (fun z => d (ω,z)) φ := by
  intro g hpoint
  obtain ⟨Jref,hJref,hRef,hDiff⟩ := ambient_tested_common_compare (mNew:=mNew) hQP ha ham hs hInv hInv'
    hs0 hsc hac hsm hSb hT hSN hU hσ hM hMc hβ hβc hB hBc hG hGc hGB hDm hDc hcross hIe hsi
    hK hε hKc hMK hDpos hMβ hCc hCK hV hVc φ φ' hψ hpush hp hb hOld
  have hEq := ambient_field_mean_assemble (P:=Q) (Q:=μ) (W:=W) (V:=V) (D:=D) (C:=C) (M:=M)
    (σ:=σ) (s:=s) (J:=J) (ψ:=ψ) (ambient_continuous_brownian_sqMart hM hMc hσ) hσm hWc hs hgm hgs
    hT hbound hμH hheight hbμ hL hbL hbJ φ φ' hread hpush hCc hKc hCKfull hm hmm hdm hVm hJm hDiff hpoint
  refine ⟨Jref,hJref,hRef,?_⟩
  filter_upwards [hEq] with ω he
  linarith

end IGBlueprint.Lib.N4_1
