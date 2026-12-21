import IGBlueprint.Lib.N3_2ZhanDriftCut
import IGBlueprint.Lib.N3_2LocalSimpleTrace
import IGBlueprint.Lib.ChartTrace
import InteractingSLE.Spec.Zhan.TargetChangeProcessTraceLocal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Sec2

/-- On a bounded stopping collar, the actual intermediate evolution
has a generating trace by equivalence to a local ordinary one-force
evolution under a bounded change of drift. The singular seed correction
is removed exactly by the continuous bounded function. -/
theorem intermediate_simple_trace_before_collar {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k ρ d ε M : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) (hε : 0<ε) (hM : ε≤M)
    {W B : ℝ≥0  →  Ω  →  ℝ} {V : Fin 2  →  ℝ≥0  →  Ω  →  ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P)
    (hWm : ∀ t, Measurable[𝓕 t] (W t)) (hVm : ∀ i t, Measurable[𝓕 t] (V i t))
    (hp : ∀ᵐ ω ∂P, Continuous (W · ω) ∧ (∀ i,Continuous (V i · ω)) ∧
      W 0 ω=0 ∧ V 0 0 ω=0 ∧ V 1 0 ω=d ∧
      (∀ t,0<t  →  W t ω<V 0 t ω ∧ V 0 t ω<V 1 t ω) ∧
      (∀ t,IntervalIntegrable (fun s : ℝ => (V 0 s.toNNReal ω-W s.toNNReal ω)⁻¹) volume 0 t) ∧
      (∀ t,W t ω=Real.sqrt k*B t ω+∫ s in (0:ℝ)..t,
        intermediateJ k ρ (V 0 s.toNNReal ω-W s.toNNReal ω) (V 1 s.toNNReal ω-W s.toNNReal ω)) ∧
      (∀ t,V 0 t ω=∫ s in (0:ℝ)..t,2/(V 0 s.toNNReal ω-W s.toNNReal ω)))
    {τ : Ω  →  ℝ≥0∞} {T : ℝ≥0}
    (hτ : ∀ s : ℝ≥0,MeasurableSet[𝓕 s] {ω | τ ω≤s}) (hτT : ∀ ω,τ ω≤T)
    (hcoll : ∀ᵐ ω ∂P,∀ t : ℝ≥0,(t:ℝ≥0∞)<τ ω  →
      V 0 t ω-W t ω∈Icc (0:ℝ) M ∧ V 1 t ω-V 0 t ω∈Icc ε M) :
    ∀ᵐ ω ∂P,∃ η : ℝ≥0  →  ℂ,IsGeneratingTrace (W · ω) (τ ω) η ∧
      Function.Injective η ∧ ∀ t : ℝ≥0,0<t→η t∈QuantumZipper.H := by
  obtain ⟨C,hC,⟨L,hL⟩,hCeq⟩ := intermediate_correction_clip hk hk4 hρ hε hM
  let F : ℝ  →  (Fin 2  →  ℝ)  →  ℝ := fun w v=>C (v 0-w,v 1-v 0)/Real.sqrt k
  have hF : Continuous fun p : ℝ  ×  (Fin 2  →  ℝ)=>F p.1 p.2 :=
    (hC.comp (by fun_prop : Continuous (fun p : ℝ  ×  (Fin 2  →  ℝ)=>
      (p.2 0-p.1,p.2 1-p.2 0)))).div_const _
  have hFb (w : ℝ) (v : Fin 2  →  ℝ) : |F w v|≤L/Real.sqrt k := by
    rw [show F w v=C (v 0-w,v 1-v 0)/Real.sqrt k from rfl,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (hL _) (Real.sqrt_nonneg _)
  have hWA : AdaptedBefore 𝓕 (fun _=>⊤) W := by
    intro t A hA
    rw [show {ω | (t:ℝ≥0∞)<(⊤:ℝ≥0∞) ∧ W t ω∈A}=W t ⁻¹' A by ext ω; simp [ENNReal.coe_lt_top]]
    exact hWm t hA
  have hVA (i : Fin 2) : AdaptedBefore 𝓕 (fun _=>⊤) (V i) := by
    intro t A hA
    rw [show {ω | (t:ℝ≥0∞)<(⊤:ℝ≥0∞) ∧ V i t ω∈A}=V i t ⁻¹' A by ext ω; simp [ENNReal.coe_lt_top]]
    exact hVm i t hA
  have hcont : ∀ᵐ ω ∂P,ContinuousOn (W · ω) {t | (t:ℝ≥0∞)<⊤} ∧
      ∀ i,ContinuousOn (V i · ω) {t | (t:ℝ≥0∞)<⊤} :=
    hp.mono fun ω hh=>⟨hh.1.continuousOn,fun i=> (hh.2.1 i).continuousOn⟩
  obtain ⟨hQ,hBQ,hshift⟩ := Girsanov.girsanov_cutDrift hB hF hFb hWA hVA hτ
    (fun _=>le_top) hτT hcont
  let Q := Girsanov.girsanovMeasure P 𝓕 B (Girsanov.cutDrift τ (fun _=>⊤) F W V) (T+1)
  let B' := Girsanov.girsanovProcess B (Girsanov.cutDrift τ (fun _=>⊤) F W V)
  letI : IsProbabilityMeasure Q := hQ.isProb
  let xL : Fin 0  →  ℝ := Fin.elim0
  let xR : Fin 1  →  ℝ := fun _=>0
  let ρL : Fin 0  →  ℝ := Fin.elim0
  let ρR : Fin 1  →  ℝ := fun _=>ρ
  let VL : Fin 0  →  ℝ≥0  →  Ω  →  ℝ := Fin.elim0
  let VR : Fin 1  →  ℝ≥0  →  Ω  →  ℝ := fun _=>V 0
  have he : IsSLEEvolutionUpTo k xL xR ρL ρR Q 𝓕 W VL VR B' τ := by
    refine ⟨hBQ,hWA.of_le hτ (fun _=>le_top),fun i=>i.elim0,
      fun _=>(hVA 0).of_le hτ (fun _=>le_top),?_⟩
    filter_upwards [hQ.ac.ae_le hp,hQ.ac.ae_le hcoll,hQ.ac.ae_le hshift] with ω h hc hsh
    obtain ⟨hWc,hVc,hw0,hv0,hv1,hsep,hI,hWe,hVe⟩ := h
    have hge (t : ℝ≥0) : W t ω≤V 0 t ω := by
      rcases eq_zero_or_pos t with ht|ht
      · rw [ht,hw0,hv0]
      · exact (hsep t ht).1.le
    refine ⟨hw0,fun i=>i.elim0,fun _=>hv0,hWc.continuousOn,fun i=>i.elim0,
      fun _=>(hVc 0).continuousOn,fun _ i=>i.elim0,fun _ i=>i.elim0,
      fun {t} _ _=>hge t,fun _=>Subsingleton.monotone _,fun _ i=>i.elim0,
      ?_,?_,fun _ i=>i.elim0,?_,fun i=>i.elim0,?_,?_⟩
    · intro t ht i
      refine (hI t).neg.congr fun s _=>?_
      change -(V 0 s.toNNReal ω-W s.toNNReal ω)⁻¹=(W s.toNNReal ω-V 0 s.toNNReal ω)⁻¹
      rw [←inv_neg,neg_sub]
    · intro t ht
      have hsh' := hsh t ht.le
      change B' t ω=_ at hsh'
      have hFc : Continuous (fun s : ℝ=>F (W s.toNNReal ω) (fun j=>V j s.toNNReal ω)) :=
        hF.comp ((hWc.comp continuous_real_toNNReal).prodMk (continuous_pi fun i=>(hVc i).comp continuous_real_toNNReal))
      have hIF := hFc.intervalIntegrable (μ:=volume) 0 t
      have hIρ : IntervalIntegrable (fun s : ℝ=>ρ/(W s.toNNReal ω-V 0 s.toNNReal ω)) volume 0 t := by
        refine ((hI t).const_mul (-ρ)).congr fun s _=>?_
        rw [div_eq_mul_inv,←neg_sub (V 0 s.toNNReal ω),inv_neg]
        ring
      have hEq : ∀ᵐ s ∂volume,s∈uIoc (0:ℝ) t  →
          intermediateJ k ρ (V 0 s.toNNReal ω-W s.toNNReal ω) (V 1 s.toNNReal ω-W s.toNNReal ω)=
            ρ/(W s.toNNReal ω-V 0 s.toNNReal ω)+Real.sqrt k*F (W s.toNNReal ω) (fun j=>V j s.toNNReal ω) := by
        refine ae_of_all _ (fun s hs=>?_)
        rw [uIoc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hs
        have hsτ := (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans_lt ht
        have hps := hsep s.toNNReal (Real.toNNReal_pos.2 hs.1)
        obtain ⟨hx,hd'⟩ := hc _ hsτ
        dsimp [F]
        rw [hCeq _ _ hx hd',show V 0 s.toNNReal ω-W s.toNNReal ω+
          (V 1 s.toNNReal ω-V 0 s.toNNReal ω)=V 1 s.toNNReal ω-W s.toNNReal ω by ring,
          intermediateLaunchDrift_eq (sub_pos.mpr hps.1) (by linarith [hps.2])]
        field_simp [(Real.sqrt_pos.2 hk).ne',(sub_ne_zero.mpr hps.1.ne'),sub_ne_zero.mpr hps.1.ne]
        ring
      rw [hWe t,hsh',intervalIntegral.integral_congr_ae hEq,
        intervalIntegral.integral_add hIρ (hIF.const_mul _),intervalIntegral.integral_const_mul]
      simp only [ρL,ρR,VR,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.sum_univ_one]
      ring
    · intro t ht i
      simpa [VR,xR] using hVe t
    · intro i
      apply measure_mono_null (t:={0}) _ (by simp)
      intro s hs
      rcases eq_or_lt_of_le hs.1 with he|hlt
      · simpa using he.symm
      · exact (False.elim ((hsep s.toNNReal (Real.toNNReal_pos.2 hlt)).1.ne hs.2.2))
    · intro t ht
      rw [OneForce.thresholdCondition_right_iff]
      exact fun h=>by linarith [h.2]
  have hord : IsOrderedForceWord xL xR :=
    ⟨fun i=>i.elim0,fun i=>i.elim0,fun _ _ _=>le_rfl,fun _=>le_rfl⟩
  have hadm : Sec4.HasAdmissiblePartialSums k ρL ρR xL xR := by
    refine ⟨fun x hx ⟨i,_⟩=>i.elim0,fun x hx _=>?_⟩
    simp [ρR,xR,hx]
    linarith
  exact hQ.ac'.ae_le (local_admissible_simple_trace hk hk4 hord (fun i=>i.elim0) hadm he)

end IGBlueprint.Lib.N3_2
