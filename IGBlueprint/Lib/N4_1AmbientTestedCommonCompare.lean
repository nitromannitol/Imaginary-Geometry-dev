import IGBlueprint.Lib.N4_1AmbientCommonTransportEnergy
import IGBlueprint.Lib.N4_1AmbientProtectedCompare
import IGBlueprint.Lib.N4_1AmbientTestedPull

/-! The actual original tested conditional mean and the actual reference
tested mean share the same transported integral. This is the full
closed-cap comparison with the true tilt drift. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F Q]
    {σ : Ω → ℝ≥0} {β M B G D I C W V : ℝ≥0 → Ω → ℝ} {s a : ℝ≥0 → Ω → ℝ≥0}

set_option maxHeartbeats 1000000 in
theorem ambient_tested_common_compare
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
      atTop (fun ω => mOld-M₀ ω)) :
    let η := fun ω => s (σ ω) ω
    let p := ambientTestedPoisson W σ φ
    let b := ambientTestedPoisson V η φ'
    let g := fun ω u => p ω u-b ω (ambientRealClock (s · ω) u)*D u.toNNReal ω
    ∃ J : Ω → ℝ, MemLp J 2 Q ∧
      TendstoInMeasure Q (predSum (stoppedProcess B (stopE η)) b) atTop J ∧
      TendstoInMeasure Q (predSum (stoppedProcess M (stopE σ)) g) atTop
        (fun ω => (mNew-J ω)-M₀ ω-(mNew-mOld)+∫ u in below (stopE σ) ω∩Ioi 0,p ω u*C u.toNNReal ω) := by
  intro η p b g
  obtain ⟨hbJoint,hbSlab⟩ := ambient_tested_pull_data ha ham hs hInv hs0 hsm hsc hV hVc hDm hDc hσ φ φ' hψ hpush
  obtain ⟨hPull,J,hJ,hClock,hImage⟩ := ambient_common_transport_energy ha ham hs hInv hInv' hs0 hsc hac hsm hSb
    hT hSN hU hσ (fun _ => le_rfl) hM hMc hB hBc hG hGc hGB hDm hDc hcross hIe hsi hK hε hMK hDpos hb
    (fun ω u hu => ambient_tested_poisson_cut η φ' ω hu) hbJoint hbSlab
  have hNew : TendstoInMeasure Q (predSum (stoppedProcess B (stopE η)) b) atTop (fun ω => mNew-(mNew-J ω)) := by
    refine hImage.congr_right (ae_of_all _ fun ω => ?_)
    ring
  exact ⟨J,hJ,hImage,ambient_protected_compare hQP hβ hM hβc hMc hσ hMβ hCc hKc hCK
    hp hPull hOld hNew hClock hImage⟩

end IGBlueprint.Lib.N4_1
