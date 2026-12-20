import IGBlueprint.Lib.N4_1AmbientActualCoeffLoss
import IGBlueprint.Lib.N4_1AmbientLocalDiscrepancy
import IGBlueprint.Lib.N4_1AmbientDriftProtectedRead
import IGBlueprint.Lib.N4_1AmbientClippedObservation
import IGBlueprint.Lib.N4_1AmbientLossLimitStop

/-! The actual chart point discrepancy has the full observed integral
limit on each measurable bounded-coefficient event. The stochastic
integral stops at loss, and the corrected mean at loss is zero. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Green N2_2Integrand Classical
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P ν : Measure Ω} [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    {F : Filtration ℝ≥0 mΩ} [Approximable F P]
    {W V D C M : ℝ≥0 → Ω → ℝ} {s : ℝ≥0 → Ω → ℝ≥0} {σ : Ω → ℝ≥0}
    {ζ ζ' : Ω → ℝ≥0∞} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 1000000 in
theorem ambient_actual_point_limit
    (hν : ν≤P) (hM : IsFilteredBrownianReal F M P) (hMc : ∀ ω, Continuous (M · ω))
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (hWc : ∀ ω, Continuous (W · ω)) (hVc : ∀ ω, Continuous (V · ω))
    (hsm : ∀ ω, StrictMono (s · ω))
    (p : ∀ ω, ProtectedChartGeometry (Ito.rpath (W · ω)) (σ ω) a l r K φ)
    (hφ : IsMapOut K φ) (d₀ : ℝ)
    (hclock : ∀ ω t, t≤σ ω → (s t ω:ℝ)=(p ω).s ((p ω).C t))
    (hVp : ∀ ω u, u ≤ s (σ ω) ω → V u ω=(p ω).U u-d₀)
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K)
    {L E : ℝ} (hL : 0≤L)
    {τ : ℕ → Ω → ℝ≥0} (hτ : ∀ n, IsStoppingTime F (fun ω => (τ n ω:WithTop ℝ≥0)))
    (hτm : Monotone τ) (hτle : ∀ n ω, τ n ω≤σ ω)
    (hτlim : ∀ᵐ ω ∂P, Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop
      (𝓝 (min (σ ω:ℝ≥0∞) (swallowTime (Ito.rpath (W · ω)) z))))
    {A A' : ℕ → Set Ω}
    (hA : ∀ n, ∀ᵐ ω ∂P, ω∈A n ∧ ω∈A' n ∧ (τ n ω:ℝ≥0∞)<ζ ω ∧ (s (τ n ω) ω:ℝ≥0∞)<ζ' ω)
    {m : ℝ} {mₙ : ℕ → Ω → ℝ} {d : Ω → ℝ}
    (hactive : ∀ᵐ ω ∂ν, z∉fwdHull (Ito.rpath (W · ω)) (σ ω) →
      Tendsto (fun n => mₙ n ω) atTop (𝓝 (d ω)))
    (hlost : ∀ᵐ ω ∂ν, z∈fwdHull (Ito.rpath (W · ω)) (σ ω) →
      Tendsto (fun n => mₙ n ω) atTop (𝓝 0)) :
    let J := H∩(Sec7.targetChange a) ⁻¹' Kᶜ
    let ψ := fun z => φ (Sec7.targetChange a z)-(d₀:ℂ)
    let G := fun ω u => ambientDiscrepancy W V D s σ J ψ ω z u
    let g := fun ω u => ambientClip L (G ω u)
    let b := fun ω u => ambientActualDrift W C σ ω z u
    let gLocal := fun n ω u =>
      -ambientProtectedCoeff W ζ (τ n) (A n) z ω u+
      ambientProtectedCoeff V ζ' (fun ω => s (τ n ω) ω) (A' n) (ψ z) ω
        (ambientRealClock (s · ω) u)*D u.toNNReal ω
    (IsIntegrand F g E) →
    (∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _ (fun p => g p.2 (min p.1 (t:ℝ)))) →
    Measurable (fun p : Ω × ℝ => g p.1 p.2) →
    Measurable (fun p : Ω × ℝ => b p.1 p.2) →
    (∀ᵐ ω ∂P, IntegrableOn (b ω) (Ioi 0)) →
    (∀ᵐ ω ∂ν, g ω=ᵐ[volume.restrict (Ioi 0)] G ω) →
    (∀ n, TendstoInMeasure P (predSum (stoppedProcess M (stopE (τ n))) (gLocal n)) atTop
      (fun ω => mₙ n ω-m+∫ u in below (stopE (τ n)) ω∩Ioi 0,
        -ambientProtectedCoeff W ζ (τ n) (A n) z ω u*C u.toNNReal ω)) →
    TendstoInMeasure ν (predSum (stoppedProcess M (stopE σ)) g) atTop
      (fun ω => {ω | z∉fwdHull (Ito.rpath (W · ω)) (σ ω)}.indicator d ω-m+
        ∫ u in below (stopE σ) ω∩Ioi 0,b ω u) := by
  intro J ψ G g b gLocal hg hgm hgj hbj hbi hclip hprotected
  let ρ (ω : Ω) := ⨆ n, (τ n ω:ℝ≥0∞)
  obtain ⟨hρ,hτρ,hρσ,hρloss,hρlim⟩ := ambient_loss_limit_stop hτ hτm hτle hτlim
  have hzero : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below (stopE σ) ω∩Ioi 0)),
      u∉below ρ ω → swallowTime (Ito.rpath (W · ω)) z≤ENNReal.ofReal u := by
    filter_upwards [hρloss] with ω hω
    apply ae_restrict_of_forall_mem ((measurableSet_below _ _).inter measurableSet_Ioi)
    intro u hu hn
    change ¬ ENNReal.ofReal u<ρ ω at hn
    have h := le_of_not_gt hn
    change (⨆ n, (τ n ω:ℝ≥0∞))≤ENNReal.ofReal u at h
    rw [hω] at h
    exact (min_le_iff.1 h).resolve_left (not_le.2 hu.1)
  have hzg : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below (stopE σ) ω∩Ioi 0)),
      u∉below ρ ω → g ω u=0 := by
    filter_upwards [hzero] with ω hω
    filter_upwards [hω,ae_restrict_mem ((measurableSet_below _ _).inter measurableSet_Ioi)] with u hu hmem hnot
    change ambientClip L (G ω u)=0
    rw [show G ω u=0 from ambient_actual_coeff_lost ω (hVc ω) (hsm ω) (p ω) hφ d₀
      (hclock ω) (hVp ω) hz hzK (show 0<u from hmem.2).le (hu hnot),ambientClip_zero hL]
  have hzv : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below (stopE σ) ω∩Ioi 0)),
      u∉below ρ ω → b ω u=0 := by
    filter_upwards [hzero] with ω hω
    filter_upwards [hω,ae_restrict_mem ((measurableSet_below _ _).inter measurableSet_Ioi)] with u hu hmem hnot
    have hcut : ENNReal.ofReal u<(σ ω:ℝ≥0∞) := hmem.1
    simp only [b,ambientActualDrift,ambientProtectedCoeff,pkW,mem_univ,true_and,hcut,ite_true,
      ENNReal.ofReal_lt_top,hz,max_eq_left (show 0<u from hmem.2).le,pk_eq_zero_of_le (hu hnot),neg_zero,zero_mul]
  have hlocal (n : ℕ) : ∀ᵐ ω ∂ν, ∀ᵐ u ∂volume.restrict (Ioi 0),
      (if u≤(τ n ω:ℝ) then g ω u else 0)=gLocal n ω u := by
    filter_upwards [hclip,(Measure.absolutelyContinuous_of_le hν).ae_le (hA n)] with ω he hω
    exact ambient_local_clip_read ω z hL he ⟨hz,hzK⟩ (hsm ω) (hτle n ω)
      hω.1 hω.2.1 hω.2.2.1 hω.2.2.2
  have hprotected' (n : ℕ) : TendstoInMeasure P (predSum (stoppedProcess M (stopE (τ n))) (gLocal n)) atTop
      (fun ω => mₙ n ω-m+∫ u in below (stopE (τ n)) ω∩Ioi 0,b ω u) := by
    refine (hprotected n).congr_right ?_
    filter_upwards [hA n] with ω hω
    congr 1
    exact ambient_drift_protected_read (W:=W) (C:=C) (z:=z) ω (hτle n ω) hω.2.2.1 hω.1
  have hlost' : ∀ᵐ ω ∂ν, ω∉{ω | z∉fwdHull (Ito.rpath (W · ω)) (σ ω)} →
      Tendsto (fun n => mₙ n ω) atTop (𝓝 0) := by
    filter_upwards [hlost] with ω hω
    intro hn
    exact hω (not_not.mp hn)
  exact ambient_clipped_point_observation hν hM hMc hg hgm hgj hbj hbi hτ hρ hσ hτm hτρ hρσ
    (ae_of_all _ hρlim) hzg hzv hlocal hprotected' hactive hlost'

end IGBlueprint.Lib.N4_1
