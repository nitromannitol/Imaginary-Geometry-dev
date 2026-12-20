import IGBlueprint.Lib.N4_1AmbientEvolutionShrink
import IGBlueprint.Lib.N4_1AmbientCommonExhaust
import IGBlueprint.Lib.N4_1AmbientActualLossEquiv

/-! The genuine original and normalized image integrated SLE
evolutions admit common singleton protection stops exhausting the actual
truncated point loss on the equivalent tilted law. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N2_2Green
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] {s a : ℝ≥0 → Ω → ℝ≥0} {σ : Ω → ℝ≥0}
    {W V β B : ℝ≥0 → Ω → ℝ} {q : ℝ} {w v : Word} {ζ ζ' : Ω → ℝ≥0∞}
    {WL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {WR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {VL : Fin v.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin v.right.length → ℝ≥0 → Ω → ℝ}
    {a₀ l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 1200000 in
theorem ambient_actual_common_protection
    (hQP : Q ≪ P) (hF : usualAugmentation F P=F)
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω=u) (hInv' : ∀ t ω, a (s t ω) ω=t)
    (hac : ∀ ω, Continuous (a · ω)) (hsc : ∀ ω, Continuous (s · ω))
    (hF' : usualAugmentation (samplingFiltration ha ham) Q=samplingFiltration ha ham)
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F W WL WR β ζ)
    (hE' : IsIntegratedSLEEvolution q v.xL v.xR v.ρL v.ρR Q (samplingFiltration ha ham) V VL VR B ζ')
    (hW : ∀ ω, Continuous (W · ω)) (hV : ∀ ω, Continuous (V · ω))
    (p : ∀ ω, ProtectedChartGeometry (Ito.rpath (W · ω)) (σ ω) a₀ l r K φ) (hφ : IsMapOut K φ) (d : ℝ)
    (hclock : ∀ ω t, t≤σ ω → (s t ω:ℝ)=(p ω).s ((p ω).C t))
    (hVp : ∀ ω u, u ≤ s (σ ω) ω → V u ω=(p ω).U u-d)
    {τ η : ℕ → Ω → ℝ≥0}
    (hτ : ∀ n, IsStoppingTime F (stopE (τ n)))
    (hη : ∀ n, IsStoppingTime (samplingFiltration ha ham) (stopE (η n)))
    (hτm : ∀ ω, Monotone (τ · ω)) (hηm : ∀ ω, Monotone (η · ω))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, (τ n ω:ℝ≥0∞)<ζ ω)
    (hηζ : ∀ n, ∀ᵐ ω ∂Q, (η n ω:ℝ≥0∞)<ζ' ω)
    (hτle : ∀ n ω, τ n ω≤σ ω) (hηle : ∀ n ω, η n ω ≤ s (σ ω) ω)
    (hτlim : ∀ᵐ ω ∂P, Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop (𝓝 (σ ω:ℝ≥0∞)))
    (hηlim : ∀ᵐ ω ∂Q, Tendsto (fun n => (η n ω:ℝ≥0∞)) atTop (𝓝 (s (σ ω) ω:ℝ≥0∞)))
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a₀ z∉K) :
    let y := φ (Sec7.targetChange a₀ z)-(d:ℂ)
    let loss := fun ω => min (σ ω:ℝ≥0∞) (swallowTime (Ito.rpath (W · ω)) z)
    ∃ (ρ : ℕ → Ω → ℝ≥0) (A A' : ℕ → Set Ω) (δ R N δ' R' N' : ℕ → ℝ),
      (∀ n, IsStoppingTime F (stopE (ρ n))) ∧ Monotone ρ ∧ (∀ n ω, ρ n ω≤σ ω) ∧
      (∀ n, 0<δ n ∧ 0<δ' n) ∧
      (∀ n, MeasurableSet[F 0] (A n) ∧ (∀ᵐ ω ∂P, ω∈A n) ∧
        ∀ ω∈A n, IsGoodTest q w.xL w.xR w.ρL w.ρR W WL WR β ζ
          (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) (ρ n) (δ n) (R n) (N n) ω) ∧
      (∀ n, MeasurableSet[samplingFiltration ha ham 0] (A' n) ∧ (∀ᵐ ω ∂Q, ω∈A' n) ∧
        ∀ ω∈A' n, IsGoodTest q v.xL v.xR v.ρL v.ρR V VL VR B ζ'
          (({y}:Set ℂ).indicator (fun _ => (1:ℝ))) (fun ω => s (ρ n ω) ω) (δ' n) (R' n) (N' n) ω) ∧
      (∀ᵐ ω ∂Q, Tendsto (fun n => (ρ n ω:ℝ≥0∞)) atTop (𝓝 (loss ω))) := by
  intro y loss
  have hy : y∈H := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    have h := hφ.1.2.mapsTo ⟨Sec7.targetChange_mem_H (p ω).pull.pos hz,hzK⟩
    change 0<(φ (Sec7.targetChange a₀ z)-(d:ℂ)).im
    simpa using (show 0<(φ (Sec7.targetChange a₀ z)).im from h)
  have hτ' (n : ℕ) : IsStoppingTime (usualAugmentation F P) (stopE (τ n)) := by rw [hF]; exact hτ n
  have hη' (n : ℕ) : IsStoppingTime (usualAugmentation (samplingFiltration ha ham) Q) (stopE (η n)) := by rw [hF']; exact hη n
  obtain ⟨ρ₀,A,δ,R,N,hρ₀,hδ,hρ₀m,hρ₀le,hA,hρ₀lim⟩ :=
    ambient_evolution_point_announcing_stops hE hz hτ' hτm hτζ
      (fun n => ae_of_all _ fun ω => ENNReal.coe_le_coe.2 (hτle n ω)) hτlim (ae_of_all _ hW)
  obtain ⟨ξ₀,A',δ',R',N',hξ₀,hδ',hξ₀m,hξ₀le,hA',hξ₀lim⟩ :=
    ambient_evolution_point_announcing_stops hE' hy hη' hηm hηζ
      (fun n => ae_of_all _ fun ω => ENNReal.coe_le_coe.2 (hηle n ω)) hηlim (ae_of_all _ hV)
  rw [hF] at hρ₀ hA
  rw [hF'] at hξ₀ hA'
  obtain ⟨ρ,ξ,hρ,hξ,hρm,hξm,hcommon,hρlim,hξlim⟩ :=
    ambient_common_exhaust_stops hQP ha ham hs hInv hInv' hac hsc hρ₀ hξ₀ hρ₀m hξ₀m
      hρ₀lim hξ₀lim (ae_of_all _ fun ω t ht =>
        ambient_actual_alive_iff ω (hV ω) (hs ω) (p ω) hφ d (hclock ω) (hVp ω) hz hzK ht.le)
  refine ⟨ρ,A,A',δ,R,N,δ',R',N',hρ,hρm,fun n ω => ((hcommon n ω).1.trans (hρ₀le n ω)).trans (hτle n ω),
    fun n => ⟨hδ n,hδ' n⟩,fun n => ?_,fun n => ?_,?_⟩
  · exact ⟨(hA n).1,(hA n).2.1,fun ω hω => ambient_evolution_good_of_le
      (by rw [singleton_point_tsupport]; exact singleton_subset_iff.2 hz)
      ((hA n).2.2 ω hω) (hcommon n ω).1⟩
  · refine ⟨(hA' n).1,(hA' n).2.1,fun ω hω => ?_⟩
    exact ambient_evolution_good_of_le (by rw [singleton_point_tsupport]; exact singleton_subset_iff.2 hy)
      ((hA' n).2.2 ω hω) (by rw [←(hcommon n ω).2.2]; exact (hcommon n ω).2.1)
  · filter_upwards [hρlim] with ω hω
    have hne : loss ω≠⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    have h : Tendsto (fun n => (ρ n ω:ℝ≥0∞)) atTop (𝓝 ((loss ω).toNNReal:ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp hω
    rwa [ENNReal.coe_toNNReal hne] at h

end IGBlueprint.Lib.N4_1
