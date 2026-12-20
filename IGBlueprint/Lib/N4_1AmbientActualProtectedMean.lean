import IGBlueprint.Lib.N4_1AmbientPointSlabRead
import IGBlueprint.Lib.N4_1AmbientProtectedCompare

/-! The two actual integrated SLE evolutions have an identified
protected point-mean difference under the equivalent tilted law. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand N2_2Adapt

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F Q]
    {σ ρ : Ω → ℝ≥0} {β M B G D I C W V : ℝ≥0 → Ω → ℝ} {s a : ℝ≥0 → Ω → ℝ≥0}
    {q : ℝ} {w v : Word}
    {WL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {WR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {VL : Fin v.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin v.right.length → ℝ≥0 → Ω → ℝ}
    {ζ ζ' : Ω → ℝ≥0∞} {A A' : Set Ω} {δ R N₀ δ' R' N₀' : ℝ}

set_option maxHeartbeats 1200000 in
theorem ambient_actual_protected_mean
    (hQP : Q ≪ P) (hF : usualAugmentation F P=F)
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hs : ∀ ω, StrictMono (s · ω)) (hInv : ∀ u ω, s (a u ω) ω=u)
    (hInv' : ∀ t ω, a (s t ω) ω=t)
    (hs0 : ∀ ω, s 0 ω=0) (hsc : ∀ ω, Continuous (s · ω)) (hac : ∀ ω, Continuous (a · ω))
    (hsm : ∀ t, Measurable[F t] (s t))
    (hSb : ∀ u, ∃ R, ∀ ω, a u ω≤R)
    {T U N : ℝ≥0} (hT : ∀ ω, σ ω≤T) (hSN : ∀ ω, T≤a N ω)
    (hU : ∀ ω, s (σ ω) ω≤U)
    (hρ : IsStoppingTime F (stopE ρ)) (hle : ∀ ω, ρ ω≤σ ω)
    (hM : IsFilteredBrownianReal F M Q) (hMc : ∀ ω, Continuous (M · ω))
    (hG : Martingale G F Q) (hGc : ∀ ω, Continuous (G · ω))
    (hGB : ∀ ω t, t≤σ ω → G t ω=B (s t ω) ω)
    (hDm : ∀ t, Measurable[F t] (D t)) (hDc : ∀ ω, Continuous (D · ω))
    (hcross : Martingale (fun t ω => G t ω*M (min t (σ ω)) ω-
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) F Q)
    (hIe : ∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2)
    (hsi : ∀ ω t, t≤σ ω → (s t ω:ℝ)=I t ω)
    {K L ε Kc : ℝ} (hK : 0≤K) (hL : 0≤L) (hε : 0<ε) (hKc : 0≤Kc)
    (hMK : ∀ ω t, |M (min t (σ ω)) ω|≤K)
    (hDK : ∀ ω t, |D t ω|≤L)
    (hDpos : ∀ ω t, t≤σ ω → ε≤D t ω)
    (hMβ : ∀ ω t, t≤σ ω → M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω)
    (hCc : ∀ ω, Continuous (C · ω)) (hCK : ∀ ω t, t≤σ ω → |C t ω|≤Kc)
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F W WL WR β ζ)
    (hE' : IsIntegratedSLEEvolution q v.xL v.xR v.ρL v.ρR Q (samplingFiltration ha ham) V VL VR B ζ')
    (hF' : usualAugmentation (samplingFiltration ha ham) Q=samplingFiltration ha ham)
    (hq : 0<q) (hβc : ∀ ω, Continuous (β · ω)) (hBc : ∀ ω, Continuous (B · ω))
    {z y : ℂ} (hz : z∈H) (hy : y∈H) (hδ : 0<δ) (hδ' : 0<δ')
    (hAm : MeasurableSet[F 0] A) (hA : ∀ᵐ ω ∂P, ω∈A)
    (hAm' : MeasurableSet[samplingFiltration ha ham 0] A') (hA' : ∀ᵐ ω ∂Q, ω∈A')
    (hgood : ∀ ω∈A, IsGoodTest q w.xL w.xR w.ρL w.ρR W WL WR β ζ
      (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) ρ δ R N₀ ω)
    (hgood' : ∀ ω∈A', IsGoodTest q v.xL v.xR v.ρL v.ρR V VL VR B ζ'
      (({y}:Set ℂ).indicator (fun _ => (1:ℝ))) (fun ω => s (ρ ω) ω) δ' R' N₀' ω) :
    let η := fun ω => s (ρ ω) ω
    let p := fun ω u => -ambientProtectedCoeff W ζ ρ A z ω u
    let b := fun ω u => -ambientProtectedCoeff V ζ' η A' y ω u
    let g := fun ω u => p ω u-b ω (ambientRealClock (s · ω) u)*D u.toNNReal ω
    let mOld := fun ω => couplingMean q (rpath (W · ω)) (ρ ω)
      (ambientEvolutionMean q w W WL WR ω (ρ ω)) z
    let mNew := fun ω => couplingMean q (rpath (V · ω)) (η ω)
      (ambientEvolutionMean q v V VL VR ω (η ω)) y
    TendstoInMeasure Q (predSum (stoppedProcess M (stopE ρ)) g) atTop
      (fun ω => mNew ω-mOld ω-(v.mean q y-w.mean q z)+
        ∫ u in below (stopE ρ) ω∩Ioi 0,p ω u*C u.toNNReal ω) := by
  intro η p b g mOld mNew
  have hη : IsStoppingTime (samplingFiltration ha ham) (stopE η) :=
    ambient_clock_stop_image ha ham hs hInv hρ
  obtain ⟨hp,hOld⟩ := ambient_evolution_protected_poisson hE hq hβc hz hδ
    (by rw [hF]; exact hAm) hA (by rw [hF]; exact hρ) hgood
  obtain ⟨hb,hNew⟩ := ambient_evolution_protected_poisson hE' hq hBc hy hδ'
    (by rw [hF']; exact hAm') hA' (by rw [hF']; exact hη) hgood'
  rw [hF] at hp
  obtain ⟨hb',hbb,hbCut,hbSlab,hbRc,hb0⟩ := ambient_positive_point_coeff_data hy hδ' hE'.2.1 hAm' hη hgood'
  obtain ⟨hPull,J,hJ,hClock,hImage⟩ := ambient_common_transport ha ham hs hInv hInv' hs0 hsc hac hsm hSb
    hT hSN hU hρ hle hM hMc hE'.1 hBc hG hGc hGB hDm hDc hcross hIe hsi hK hL
    (div_nonneg zero_le_two hδ'.le) hε hMK hDK hDpos hb' hbb hbCut hbSlab hbRc hb0
  exact ambient_protected_compare hQP hE.1 hM hβc hMc hρ
    (fun ω t ht => hMβ ω t (ht.trans (hle ω))) hCc hKc (fun ω t ht => hCK ω t (ht.trans (hle ω)))
    hp hPull hOld hNew hClock hImage

end IGBlueprint.Lib.N4_1
