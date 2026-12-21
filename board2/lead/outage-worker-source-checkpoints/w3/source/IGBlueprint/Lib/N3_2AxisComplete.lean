import IGBlueprint.Lib.N3_2AxisInfinite
import IGBlueprint.Lib.N3_2AxisContinuation
import IGBlueprint.Lib.N3_2AxisOldTarget
import InteractingSLE.Spec.Sec2.TerminalEvolution

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Zhan.Retarget

/-- For the actual finite-target word of the direct axis law, the new
capacity horizon is infinite almost surely. The transformed zero-weight
old target is used in the noncollision argument before it is discarded. -/
theorem actual_axis_retarget_horizon_top {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k ρ d : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d)
    {W B : ℝ≥0  →  Ω  →  ℝ} {VL : Fin 0  →  ℝ≥0  →  Ω  →  ℝ} {VR : Fin 2  →  ℝ≥0  →  Ω  →  ℝ} {ζ : Ω  →  ℝ≥0∞}
    (h : IsIntegratedSLEEvolution k (Fin.elim0 : Fin 0  →  ℝ) (![0,d] : Fin 2  →  ℝ)
      (Fin.elim0 : Fin 0  →  ℝ) (![ρ,k-6-ρ] : Fin 2  →  ℝ) P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P,newHorizon d (W · ω) (VR 1 · ω) (sepTime (W · ω) (VR 1 · ω) (ζ ω))=⊤ := by
  obtain ⟨𝓘,β,τ,hβ,hτ,he⟩ := actual_axis_retarget_with_old_target hk hd h
  let xL : Fin 1  →  ℝ := fun _ => -1
  let xR : Fin 1  →  ℝ := fun _ => 0
  let ρL : Fin 1  →  ℝ := fun _ => 0
  let ρR : Fin 1  →  ℝ := fun _ => ρ
  have hord : IsOrderedForceWord xL xR := by
    refine ⟨fun _ _ _=>le_rfl,fun _=>by norm_num [xL],fun _ _ _=>le_rfl,fun _=>by norm_num [xR]⟩
  have hsep : ∀ i j,xL i<xR j := by intro i j; norm_num [xL,xR]
  have hthr : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR := by
    unfold ForceWord.ThresholdCondition
    simp [ρL,ρR,xL,xR]
    linarith
  have hadm : Sec4.HasAdmissiblePartialSums k ρL ρR xL xR := by
    constructor
    · intro x hx h
      simp [ρL]
      linarith
    · intro x hx h
      simp [ρR,xR,hx]
      linarith
  have hglobal := local_axis_global_extension hk hsep hord hthr hadm he hβ
  have hglobal' := ae_ae_of_ae_prod hglobal
  have hleft : ∑ i : Fin 0,(Fin.elim0 : Fin 0  →  ℝ) i ≠ -2 := by simp
  have hright : ∑ i : Fin 2,(![ρ,k-6-ρ] : Fin 2  →  ℝ) i ≠ -2 := by
    rw [Fin.sum_univ_two]; simp; linarith
  filter_upwards [h.ae_isIntegratedSLEPath,h.ae_tendsto_threshold_of_ne hleft hright,hτ,hglobal']
    with ω hp hterm hτo hg
  obtain ⟨ω',w',l',r',hw',hl',hr',hpos,hw0,hl0,hr0,hag⟩ := hg.exists
  have hζ : 0<ζ ω := by
    by_contra hn
    have hz : ζ ω=0 := le_antisymm (le_of_not_gt hn) (zero_le _)
    have hth := hp.isForcePath.threshold_of_eq_zero hz
    unfold ForceWord.ThresholdCondition at hth
    simp [Fin.sum_univ_two,hd.ne',hd.ne] at hth
    linarith
  have hterminal (A : ℝ≥0) (hA : 0<A) (hAζ : (A:ℝ≥0∞)=ζ ω) :
      ∃ a : ℝ,∃ r : Fin 2  →  ℝ,Tendsto (W · ω) (𝓝[<] A) (𝓝 a) ∧
        (∀ i,Tendsto (VR i · ω) (𝓝[<] A) (𝓝 (r i))) ∧
        (r 0=a ∨ r 1=a) := by
    obtain ⟨a,l,r,hlim,hthr'⟩ := hterm A hA hAζ
    refine ⟨a,r,hlim.fst_nhds,fun i=>tendsto_pi_nhds.1 hlim.snd_nhds.snd_nhds i,?_⟩
    by_contra hc
    push Not at hc
    unfold ForceWord.ThresholdCondition at hthr'
    simp [Fin.sum_univ_two,hc.1,hc.2,Ne.symm hc.1,Ne.symm hc.2] at hthr'
  refine axis_horizon_top_of_global_extension hd (hp.isSLEPathUpTo le_rfl) hζ hterminal
    hw' (hl' 0) (hr' 0) ?_ (fun t ht=>⟨(hpos t ht).1 0,(hpos t ht).2 0⟩) ?_
  · rw [hl0 0,hw0]; norm_num [xL]
  · intro u hu
    have hh := hag u (by simpa only [hτo] using hu)
    exact ⟨hh.1,hh.2.1 0,hh.2.2 0⟩

end IGBlueprint.Lib.N3_2
