import IGBlueprint.Lib.N4_1ProtectedRegionTrades
import IGBlueprint.Lib.N4_1ProtectedStoppedControls
import IGBlueprint.Lib.N4_1LocalChartTilt
import IGBlueprint.Lib.N4_1LocalChartRepresentation
import IGBlueprint.Lib.N4_1AmbientChartCross

/-! A bounded stopped protected trajectory has the actual equivalent
tilted law, both innovation martingales, their mixed bracket and the
image-capacity Brownian motion. The Taylor constants are pathwise. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4 Semimart

variable {Ω ι : Type} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {σ : Ω → ℝ≥0}
  {W : ℝ → Ω → ℝ} {X : ℝ → Ω → ι → ℝ} {R : ℝ → Ω → ℝ}
  {β D H G I C : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 700000 in
theorem protected_region_innovations {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (p : ∀ ω, ProtectedChartGeometry (W · ω) (σ ω) a l r K φ)
    (hWc : ∀ ω, Continuous (W · ω)) (hW0 : ∀ ω, W 0 ω=0)
    (hXc : ∀ ω i, Continuous (fun t => X t ω i))
    (hXI : ∀ ω i t, t∈Icc 0 (σ ω:ℝ) → X t ω i∈Icc (gmap (W · ω) t l).re (gmap (W · ω) t r).re)
    (hRc : ∀ ω, ContinuousOn (R · ω) (Icc 0 (σ ω:ℝ)))
    {q : ℝ} (hq : 0<q) (b : ι → ℝ)
    (hβ : IsFilteredBrownianReal 𝓕 β P) (hβc : ∀ ω, Continuous (β · ω))
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω:WithTop ℝ≥0)))
    (hforce : ∀ᵐ ω ∂P, ∀ i, ClosedForce (W · ω) (fun t => X t ω i) (σ ω))
    (hWβ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t≤σ ω → W t ω/Real.sqrt q=β t ω+
      ∫ u in (0:ℝ)..t,((∑ i,b i/(W u ω-X u ω i))+R u ω)/Real.sqrt q)
    (hD : StoppedScalarRead 𝓕 σ D) (hH : StoppedScalarRead 𝓕 σ H)
    (hG : StoppedScalarRead 𝓕 σ G) (hI : StoppedScalarRead 𝓕 σ I)
    (hC : StoppedScalarRead 𝓕 σ C)
    (hDe : ∀ ω t, D t ω=(deriv (canonicalChart a K (fun u => W u ω) (min t (σ ω)))
      (W (min t (σ ω):ℝ≥0) ω)).re)
    (hHe : ∀ ω t, H t ω=Real.sqrt q*(deriv (deriv (canonicalChart a K (fun u => W u ω) (min t (σ ω))))
      (W (min t (σ ω):ℝ≥0) ω)).re/2)
    (hGe : ∀ ω t, G t ω=
      ((canonicalChart a K (fun u => W u ω) (min t (σ ω)) (W (min t (σ ω):ℝ≥0) ω)).re -
        (canonicalChart a K (fun u => W u ω) 0 (W 0 ω)).re)/Real.sqrt q -
      chartCompensator q b (fun u => canonicalChart a K (fun v => W v ω) u.toNNReal)
        (fun u i => X u ω i) (min t (σ ω):ℝ≥0))
    (hIe : ∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2)
    (hCe : ∀ ω t, C t ω=chartDrift q b (canonicalChart a K (fun u => W u ω) (min t (σ ω)))
      (W (min t (σ ω):ℝ≥0) ω) (fun i => (X (min t (σ ω):ℝ≥0) ω i:ℂ)) (R (min t (σ ω):ℝ≥0) ω))
    {L A M₀ c : ℝ} (hL : 0≤L) (hA : 0≤A) (hM₀ : 1≤M₀)
    (hc : 0<c) (hc1 : c≤1)
    (hσK : ∀ ω, (σ ω:ℝ)≤M₀) (hβK : ∀ t ω, |β (min t (σ ω)) ω|≤A)
    (hCK : ∀ t ω, t≤σ ω→|C t ω|≤L) (hcap : ∀ ω, A+L*(σ ω:ℝ)≤M₀)
    (hDK : ∀ t ω, |D t ω|≤M₀) (hHK : ∀ t ω, |H t ω|≤M₀)
    (hGK : ∀ t ω, |G t ω|≤M₀) (hIK : ∀ t ω, |I t ω|≤M₀)
    (hs : ∀ ω t, t≤σ ω→c≤D t ω^2 ∧ D t ω^2≤M₀) :
    let J := fun ω (t : ℝ≥0) => I t ω+((t:ℝ)-↑(min t (σ ω)))
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
      ∃ M : ℝ≥0 → Ω → ℝ, IsFilteredBrownianReal 𝓕 M Q ∧ (∀ ω, Continuous (M · ω)) ∧
        (∀ ω t, t≤σ ω→M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω) ∧
        Martingale G 𝓕 Q ∧ Martingale (fun t ω => G t ω^2-I t ω) 𝓕 Q ∧
        Martingale (fun t ω => G t ω*M (min t (σ ω)) ω-
          ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) 𝓕 Q ∧
        ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock J u))
          (hmono : ∀ u v, u≤v→∀ ω, invClock J u ω ≤ invClock J v ω)
          (B : ℝ≥0 → Ω → ℝ),
          IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) B Q ∧
          (∀ ω, Continuous (B · ω)) ∧ (∀ ω t, t≤σ ω→B (I t ω).toNNReal ω=G t ω) := by
  intro J
  obtain ⟨Q,hQ,M,hM,hMc,hMK,hMβ⟩ := tilt_local_chart hβ hβc hC.adapted.adapted hC.continuous
    hL hA hCK hσK hβK hcap
  have hp : ∀ᵐ ω ∂Q, ∃ A B, 0≤A ∧ 0≤B ∧
      ControlledTrades (fun t ω => M (min t (σ ω)) ω)
        (fun t ω => M (min t (σ ω)) ω^2-↑(min t (σ ω)))
        (fun t ω => D t ω-2*H t ω*M (min t (σ ω)) ω) H G A B ω := by
    apply hQ.ac.ae_le
    filter_upwards [hforce,hWβ] with ω hf hw
    refine (p ω).region_trades (hWc ω) (hW0 ω) hl hr hra hK hφ (hXc ω) (hXI ω) hf hq b (hRc ω)
      ((hMc ω).comp (continuous_id.min continuous_const)) (fun t => by simp) (fun t => rfl) hw ?_
      (hDe ω) (hHe ω) (hGe ω) (zero_le_one.trans hM₀) (fun t => hMK t ω)
      (fun t => hDK t ω) (fun t => hHK t ω) (fun t => hGK t ω)
    intro t ht
    rw [min_eq_left ht,hMβ ω t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hle : u.toNNReal≤σ ω := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht
    change C u.toNNReal ω=chartDrift q b (canonicalChart a K (fun v => W v ω) u.toNNReal) (W u ω) (fun i => (X u ω i:ℂ)) (R u ω)
    rw [hCe ω u.toNNReal,min_eq_left hle,Real.coe_toNNReal _ hu.1]
  obtain ⟨hGm,hG2⟩ := stopped_local_chart_pair hM hMc hσ hM₀ hσK hMK hD.adapted hH.adapted hG.adapted hI.adapted
    hDK hHK hGK hIK hG.continuous hD.continuous (fun t ω => (hG.frozen t ω).symm)
    (fun t ω => (hD.frozen t ω).symm) (fun t ω => (hI.frozen t ω).symm) hIe hp
  have hcross := stopped_local_chart_cross hM hMc hσ hM₀ hσK hMK hD.adapted hH.adapted hG.adapted hI.adapted
    hDK hHK hGK hIK hG.continuous hD.continuous (fun t ω => (hG.frozen t ω).symm)
    (fun t ω => (hD.frozen t ω).symm) (fun t ω => (hI.frozen t ω).symm) hIe hp
  have hg0 (ω : Ω) : G 0 ω=0 := by simp [hGe,chartCompensator]
  obtain ⟨hτ,hmono,B,hB,hBc,hread⟩ := moving_local_chart_representation hM hMc hσ hM₀ hσK hMK
    hD.adapted hH.adapted hG.adapted hI.adapted hDK hHK hGK hIK hG.continuous hD.continuous
    (fun t ω => (hG.frozen t ω).symm) (fun t ω => (hD.frozen t ω).symm) (fun t ω => (hI.frozen t ω).symm)
    hIe hp hg0 hI.continuous hc hc1 hs
  exact ⟨Q,hQ,M,hM,hMc,hMβ,hGm,hG2,hcross,hτ,hmono,B,hB,hBc,hread⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.protected_region_innovations
