import IGBlueprint.Lib.N1_3Increment

/-! The target driving process has stationary independent increments. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_3
open IGBlueprint N1_1 N1_1.GapCutoff
variable {E : Set Curve} {Φ : Curve → ℝ≥0∞} {μ : Measure Curve}

theorem target_increment (hdil : ∀ a, 0 < a → inChart (dilation a) μ = μ)
    (hr : RestartU μ (fun _ _ ν => ν = μ))
    (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c) (ha : ∀ᵐ c ∂μ, c ∈ E)
    (he : ∀ c ∈ E, ∀ v ∈ unitInterval, Φ (c.part 0 v) = capU c v)
    (hs : ∀ ℓ, (passStop Φ ℓ).Valid)
    (u v : ℝ≥0) (huv : u ≤ v) (B : Set Curve) (A : Set ℝ)
    (hB : MeasurableSet[aeComap μ (passStop Φ u).cut] B) (hA : MeasurableSet A) :
    μ (B ∩ (fun c => WE E c v - WE E c u) ⁻¹' A) =
      μ B * μ ((fun c => WE E c (v-u)) ⁻¹' A) := by
  haveI : IsProbabilityMeasure μ := hr.1
  obtain ⟨C,hC,hBC⟩ := hB
  have hw := measurable_WE_at hE (fun c hc => (hg c hc).2.1)
  rcases (show 0 ≤ u from bot_le).eq_or_lt with h0|hu
  · subst u
    let a := Curve.ofFun fun _ => pt 0
    have heq : B =ᵐ[μ] { _c : Curve | a ∈ C } := by
      refine hBC.trans ?_
      filter_upwards [ha] with c hc
      simp only [mem_preimage,ENNReal.coe_zero,cut_zeroP,(hg c hc).1.1.1,mem_setOf_eq,a]
    have hi : (fun c => WE E c v - WE E c 0) ⁻¹' A =ᵐ[μ]
        ((fun c => WE E c (v-0)) ⁻¹' A : Set Curve) := by
      filter_upwards [ha] with c hc
      simp only [mem_preimage,WE_zero hc (hg c hc).2.1 (hg c hc).2.2,sub_zero,tsub_zero]
    rw [measure_congr (heq.inter hi),measure_congr heq]
    by_cases h : a ∈ C <;> simp [h]
  have hb' : B =ᵐ[μ] ((passStop Φ u).live ∩ (passStop Φ u).cut ⁻¹' C : Set Curve) := by
    refine hBC.trans ?_
    filter_upwards [ha] with c hc
    exact propext ⟨fun h => ⟨(capacity_pass hg he hc u).2.2,h⟩,fun h => h.2⟩
  rw [measure_congr (hb'.inter (Filter.EventuallyEq.rfl)),measure_congr hb']
  refine restart_mul hr (hs _) hE ha (capacity_cutAt hg he hu) ((hw v).sub (hw u)) hA ?_ hC
  intro a U f ν hU hf hν hp
  change ν = μ at hν
  subst ν
  obtain ⟨d₀,hp₀⟩ := hp.exists
  obtain ⟨α,b,hα,hab⟩ := (pre_of_capacity_pair hg he hu hp₀).chart hU hf
  let k : ℝ≥0 := ⟨α,hα.le⟩
  have hk : 0 < k := hα
  have hd := dilation_read hdil hE hg ha hk (v-u)
  have hmk := (hw ((v-u)/k^2)).const_mul (k : ℝ)
  have heq := congrArg (fun M : Measure ℝ => M A) hd
  rw [Measure.map_apply hmk hA, Measure.map_apply (hw _) hA] at heq
  refine Eq.trans (measure_congr ?_) heq
  filter_upwards [ha,hp] with d hd hp'
  have h := driver_on_tail hg he hu huv hf hk hab hd hp'
  exact propext (show WE E (N1_1J.joinC (a,d.map f)) v - WE E (N1_1J.joinC (a,d.map f)) u ∈ A ↔
    (k : ℝ) * WE E d ((v-u)/k^2) ∈ A from by rw [h])

theorem target_levy (hdil : ∀ a, 0 < a → inChart (dilation a) μ = μ)
    (hr : RestartU μ (fun _ _ ν => ν = μ))
    (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c) (ha : ∀ᵐ c ∂μ, c ∈ E)
    (hm : ∀ t, Measurable fun c => WE E c t)
    (hz : ∀ c, WE E c 0 = 0) :
    ∃ m σ : ℝ, 0 ≤ σ ∧
      Martingale (fun t c => WE E c t - m*t) (ContinuousLevy.filt hm) μ ∧
      Martingale (fun t c => (WE E c t - m*t)^2 - σ^2*t) (ContinuousLevy.filt hm) μ := by
  haveI : IsProbabilityMeasure μ := hr.1
  obtain ⟨Ψ,hv,he⟩ := exists_cap_cut hE hg
  let Φ := envL Ψ
  have hmono := monotoneOn_envL Ψ
  have hcm := fun ℓ => (hv ℓ).2.1
  let F := cutFilt μ Φ hmono hcm
  obtain ⟨-,hw,-⟩ := capacity_observations hE ha hg he hmono hcm 0
  refine levy_of_restart hm (continuous_WE E) hz F ?_ ?_
  · intro u v huv
    exact (hw u).mono (F.mono huv) le_rfl
  · intro u v huv B A hb hA
    exact target_increment hdil hr hE hg ha he hv u v huv B A
      (cutFilt_le_aeComap μ hmono hcm u B hb) hA

end IGBlueprint.Lib.N1_3
