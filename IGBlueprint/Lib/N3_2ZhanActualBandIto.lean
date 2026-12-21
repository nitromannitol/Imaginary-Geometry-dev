import IGBlueprint.Lib.N3_2ZhanBandEnergy
import InteractingSLE.Spec.ZhanGT4.DualSeedFin2Coeff
import InteractingSLE.Spec.ZhanGT4.DualSeedFin2Agreement

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Girsanov

/-- Exhaustion of actual protected log fields. The endpoint coefficients and
compensated increments are derived from the local Itô fields. -/
theorem intermediate_actual_bandIto {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B D θ : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω,Continuous (B · ω))
    {σ : ℝ} (hσ : 0<σ) {C : ℝ} (hC : 0≤C)
    (hp : IsStronglyProgressive 𝓕 θ) (hb : ∀ u ω,|θ u ω|≤C)
    (hr : IsRiemannRegular P θ)
    {T : Ω→ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω=>(T ω:WithTop ℝ≥0))
    {ε t : ℝ≥0} (hε : 0<ε) (hεt : ε≤t)
    {b : Ω→ℝ→ℝ} {ℓ ℓx ℓxx ℓxxx ℓt : Ω→ℝ→ℝ→ℝ} {M : Ω→ℝ→ℝ}
    (hθ : ∀ u ω,θ u ω=if 0<u ∧ u≤T ω then
      -σ*ℓx ω u (driftDriver σ B D ω u) else 0)
    (hM : ∀ ω (u : ℝ≥0),0<u → u≤T ω →
      M ω u=ℓ ω u (driftDriver σ B D ω u))
    {E : ℕ→Set Ω} {S : ℕ→Ω→ℝ≥0} {ρ K : ℕ→ℝ}
    (hρ : ∀ k,0<ρ k)
    (hS : ∀ k,IsStoppingTime 𝓕 fun ω=>(onEvS (E k) ε (S k) ω:WithTop ℝ≥0))
    (hES : ∀ k ω,ω∈E k → ε≤S k ω)
    (hET : ∀ k ω,ω∈E k → ε≤T ω)
    (hex : ∀ ω,ε≤T ω → ∀ᶠ k in atTop,ω∈E k ∧ S k ω=T ω)
    (hfields : ∀ k,IsDriftLogField 𝓕 σ (ρ k) (K k) B D (onEvB (E k) b) ε
      (onEvS (E k) ε (S k)) (onEv (E k) ℓ) (onEv (E k) ℓx)
      (onEv (E k) ℓxx) (onEv (E k) ℓxxx) (onEv (E k) ℓt)) :
    (fun ω=>M ω (min t (T ω))-M ω (min ε (T ω)))=ᵐ[P]
      fun ω=> -(stochIntegral P 𝓕 B θ t ω-stochIntegral P 𝓕 B θ ε ω)-
        (quadInt θ t ω-quadInt θ ε ω)/2 := by
  classical
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure'
  let Sk k := onEvS (E k) ε (S k)
  let X k := onEv (E k) ℓx
  let L k := onEv (E k) ℓ
  let wk k := seedEndCoef ε (Ito.stopCoef (seedRestartDeriv 1 (X k) σ B D ε)
    (shiftBM B ε) (fun ω=>Sk k ω-ε))
  let fk k ω := L k ω (min t (Sk k ω)) (driftDriver σ B D ω (min t (Sk k ω)))-
    L k ω ε (driftDriver σ B D ω ε)+σ^2/2*
      (∫ u in (ε:ℝ)..(min t (Sk k ω):ℝ≥0),X k ω u (driftDriver σ B D ω u)^2)
  have hfacts k : StronglyAdapted 𝓕 (wk k) ∧ IsRiemannRegular P (wk k) ∧
      ∃ Ck : ℝ,0≤Ck ∧ ∀ u ω,|wk k u ω|≤Ck :=
    (hfields k).seed_original_coef_facts hBc hσ (hρ k) (hS k)
  choose Ck hCk hbk using fun k=>(hfacts k).2.2
  have hIto k : fk k=ᵐ[P] fun ω=>stochIntegral P 𝓕 B (wk k) t ω-
      stochIntegral P 𝓕 B (wk k) 0 ω :=
    (hfields k).seed_original_logIto hB hBc hσ (hρ k) (hS k) hεt
  have henergy ω := intermediate_noise_energy hp hb
    (σ:=σ) (L:=fun ω u=>ℓx ω u (driftDriver σ B D ω u)) hθ hεt ω
  have hnoise (u : ℝ≥0) (ω : Ω) :
      -θ u ω=positiveStopped (fun u ω=>σ*ℓx ω u (driftDriver σ B D ω u)) T u ω := by
    rw [hθ]
    unfold positiveStopped
    split_ifs <;> ring
  have hstage : ∀ᵐ ω∂P,∀ᶠ k in atTop,
      (∀ u≤t,wk k u ω=seedEndWindow ε (seedFin2Endpoint T (fun u ω=> -θ u ω)) u ω) ∧
      fk k ω=M ω (min t (T ω))-M ω (min ε (T ω))+
        (quadInt θ t ω-quadInt θ ε ω)/2 := by
    apply Eventually.of_forall
    intro ω
    by_cases hεT : ε≤T ω
    · filter_upwards [hex ω hεT] with k hk
      refine ⟨?_,?_⟩
      · intro u _
        have he := seed_band_coef_agreement (ℓx:=ℓx) (σ:=σ) (B:=B) (D:=D)
          hk.1 hε (hES k ω hk.1) hk.2 u
        have hn : (fun u ω=> -θ u ω)=positiveStopped
            (fun u ω=>σ*ℓx ω u (driftDriver σ B D ω u)) T := by
          funext u ω; exact hnoise u ω
        rw [hn]
        exact he
      · have hmin : 0<min t (T ω) := lt_min (hε.trans_le hεt) (hε.trans_le hεT)
        dsimp only [fk,L,X,Sk]
        rw [onEvS_of_mem hk.1,hk.2,onEv_of_mem hk.1,onEv_of_mem hk.1,
          min_eq_left hεT,hM ω ε hε hεT,hM ω (min t (T ω)) hmin (min_le_right _ _)]
        rw [henergy ω,min_eq_left hεT]
        ring
    · have hTε := le_of_not_ge hεT
      apply Eventually.of_forall
      intro k
      have hn : ω∉E k := fun hh=>hεT (hET k ω hh)
      refine ⟨?_,?_⟩
      · intro u _
        dsimp only [wk,X,Sk]
        rw [seed_restart_coef_eq _ _ _ _ _ _ _ (by rw [onEvS_of_notMem hn]),
          onEvS_of_notMem hn]
        unfold seedEndWindow seedFin2Endpoint
        by_cases hu : ε≤u
        · have hut : ¬u≤T ω := not_le_of_gt ((lt_of_not_ge hεT).trans_le hu)
          simp only [hu,not_lt_of_ge hu,and_false,ite_false,hθ,hut,neg_zero,ite_self]
        · simp only [hu,false_and,ite_false]
      · dsimp only [fk,L,X,Sk]
        rw [onEvS_of_notMem hn,onEv_of_notMem hn,onEv_of_notMem hn,
          min_eq_right hTε,min_eq_right (hTε.trans hεt),henergy ω,
          min_eq_right hTε,min_eq_right (hTε.trans hεt)]
        simp
  exact intermediate_logIto_of_bands (isFilteredPreBrownian_of_isFilteredBrownianReal hB)
    hBc hp hC hb hr hT hεt (fun k=>(hfacts k).1) (fun k=>(hfacts k).2.1)
    ⟨Ck,hbk⟩ hIto hstage

end IGBlueprint.Lib.N3_2
