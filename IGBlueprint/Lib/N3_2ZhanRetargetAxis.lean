import InteractingSLE.Spec.Zhan.TargetChangeProcessBrownian

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Zhan.Retarget

/-- A weight-zero old target can be discarded from a local evolution,
including its threshold predicate. -/
theorem remove_zero_left_axis {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {k ρ : ℝ} {W B : ℝ≥0→Ω→ℝ}
    {VL VR : Fin 1→ℝ≥0→Ω→ℝ} {τ : Ω→ℝ≥0∞}
    (h : IsSLEEvolutionUpTo k (fun _=>-1) (fun _=>0) (fun _=>0) (fun _=>ρ) P 𝓕 W VL VR B τ) :
    IsSLEEvolutionUpTo k (Fin.elim0 : Fin 0→ℝ) (fun _=>0) (Fin.elim0 : Fin 0→ℝ) (fun _=>ρ)
      P 𝓕 W (fun i=>i.elim0) VR B τ := by
  refine ⟨h.brownian,h.adapted_W,fun i=>i.elim0,h.adapted_VR,?_⟩
  filter_upwards [h.ae_path] with ω hh
  refine ⟨hh.w_zero,fun i=>i.elim0,hh.vR_zero,hh.continuousOn_w,fun i=>i.elim0,
    hh.continuousOn_vR,fun _ i=>i.elim0,fun _ i=>i.elim0,hh.w_le_vR,hh.monotone_vR,
    fun _ i=>i.elim0,hh.integrable_gapR,?_,fun _ i=>i.elim0,hh.vR_eq,fun i=>i.elim0,hh.volume_collisionR,?_⟩
  · intro t ht
    simpa using hh.w_eq ht
  · intro t ht
    have H := hh.not_threshold ht
    unfold ForceWord.ThresholdCondition at H ⊢
    simpa using H

/-- The actual direct-axis law from a finite target has the single-force
weight after the Möbius change to infinity. The old target coefficient
vanishes by the exact balance of the two original weights. -/
theorem actual_axis_retarget {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k ρ d : ℝ} (hk : 0<k) (hd : 0<d)
    {W B : ℝ≥0→Ω→ℝ} {VL : Fin 0→ℝ≥0→Ω→ℝ} {VR : Fin 2→ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞}
    (h : IsIntegratedSLEEvolution k (Fin.elim0 : Fin 0→ℝ) (![0,d] : Fin 2→ℝ)
      (Fin.elim0 : Fin 0→ℝ) (![ρ,k-6-ρ] : Fin 2→ℝ) P 𝓕 W VL VR B ζ) :
    let xR : Fin (1+1+0)→ℝ := ![0,d]
    ∃ (𝓘 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω×Ω)))
      (β : ℝ≥0→Ω×Ω→ℝ) (τ : Ω→ℝ≥0∞),
      (∀ p,Continuous (β · p)) ∧
      (∀ᵐ ω ∂P,τ ω=newHorizon d (fun t=>W t ω) (fun t=>VR 1 t ω)
        (sepTime (fun t=>W t ω) (fun t=>VR 1 t ω) (ζ ω))) ∧
      IsSLEEvolutionUpTo k (Fin.elim0 : Fin 0→ℝ) (fun _ : Fin 1=>0)
        (Fin.elim0 : Fin 0→ℝ) (fun _ : Fin 1=>ρ) (P.prod P) 𝓘
        (fun u p=>newW (j:=1) (m:=0) xR (fun t=>W t p.1) (fun i t=>VR i t p.1) u)
        (fun i=>i.elim0)
        (fun i u p=>newVR (j:=1) (m:=0) xR (fun t=>W t p.1) (fun i t=>VR i t p.1) i u)
        β (fun p=>τ p.1) := by
  intro xR
  have hdord : LP.IsDistinctForceWord (Fin.elim0 : Fin 0→ℝ) xR := by
    refine ⟨⟨fun i=>i.elim0,fun i=>i.elim0,?_,?_⟩,fun i=>i.elim0,?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [xR,hd.le]
    · intro i; fin_cases i <;> simp [xR,hd.le]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [xR,hd]
  obtain ⟨𝓘,β,τ,hβ,hhor,he⟩ := retargetEvolutionStatement P 𝓕 (Fin.elim0 : Fin 0→ℝ) xR (Fin.elim0 : Fin 0→ℝ) (![ρ,k-6-ρ])
    W VL VR B ζ hk hdord le_rfl h
  have hidx : LP.retargetIdx 1 0=(1:Fin 2) := rfl
  have hpos : LP.retargetPos xR=d := rfl
  have hXL : LP.retargetXL (Fin.elim0 : Fin 0→ℝ) xR=(fun _ : Fin 1=>-1) := by
    funext i; fin_cases i; rfl
  have hXR : LP.retargetXR xR=(fun _ : Fin 1=>0) := by
    funext i; fin_cases i; simp [LP.retargetXR,Sec7.targetChangeReal,hpos,xR]
  have hρL : LP.retargetρL (j:=1) (m:=0) k (Fin.elim0 : Fin 0→ℝ) (![ρ,k-6-ρ] : Fin 2→ℝ)=(fun _ : Fin 1=>(0:ℝ)) := by
    funext i; fin_cases i
    simp [LP.retargetρL,Fin.sum_univ_two]
  have hρR : LP.retargetρR (j:=1) (m:=0) (![ρ,k-6-ρ] : Fin 2→ℝ)=(fun _ : Fin 1=>ρ) := by
    funext i; fin_cases i; rfl
  rw [hXL,hXR,hρL,hρR] at he
  exact ⟨𝓘,β,τ,hβ,by simpa only [hidx,hpos] using hhor, remove_zero_left_axis he⟩

end IGBlueprint.Lib.N3_2
