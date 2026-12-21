import IGBlueprint.Lib.N3_2FrozenGeneratorBox
import IGBlueprint.Lib.N3_2ZhanAdaptedJets
import IGBlueprint.Lib.N3_2RandomCornerMeasurable
import Mathlib.Analysis.Calculus.FDeriv.Measurable

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open InteractingSLE.ZhanGT4 QuantumZipper Girsanov

/-- Evaluating a differential on its velocity is a Borel operation
for the actual scalar jet reads. -/
theorem measurable_jetLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E→ℝ) :
    Measurable (jetLift f) := by
  have hc : Continuous (fun z : (E→L[ℝ]ℝ)×E=>z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.measurable.comp (((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd)

/-- The masked positive-time log value and its first two spatial
jets are adapted from the actual measurable raw parameter read.
The value can be taken from its smooth-domain Borel extension,
while the ordinary differential jets already have Borel total
versions. -/
theorem intermediate_raw_read_measurable {Ω : Type*} [MeasurableSpace Ω]
    {G : Set Ω} (hG : MeasurableSet G) {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {v v₁ v₂ : Ω→Fin 13→ℝ}
    (hv : Measurable (G.indicator v)) (hv₁ : Measurable (G.indicator v₁))
    (hv₂ : Measurable (G.indicator v₂))
    (hsafe : ∀ ω∈G,v ω∈safeRawLog) :
    let f := intermediateRawLog k ρ
    Measurable (G.indicator fun ω=>f (v ω)) ∧
    Measurable (G.indicator fun ω=>jetLift f (v ω,v₁ ω)) ∧
    Measurable (G.indicator fun ω=>jetLift (jetLift f) ((v ω,v₁ ω),(v₁ ω,v₂ ω))) := by
  intro f
  have hf : Measurable (safeRawLog.indicator f) := by
    have h := (intermediateRawLog_smooth hk hk4 hρ).continuousOn.measurable_piecewise
      (continuousOn_const (c:=(0:ℝ))) isOpen_safeRawLog.measurableSet
    exact h
  have hval := (hf.comp hv).indicator hG
  have hdx := ((measurable_jetLift f).comp (hv.prodMk hv₁)).indicator hG
  have hdxx := ((measurable_jetLift (jetLift f)).comp ((hv.prodMk hv₁).prodMk (hv₁.prodMk hv₂))).indicator hG
  refine ⟨hval.congr ?_,hdx.congr ?_,hdxx.congr ?_⟩ <;>
    intro ω <;> by_cases hω : ω∈G <;> simp [hω,hsafe]

/-- Full adapted log jets of a frozen column on any measurable
alive event, from the native adapted continuous driver and actual
remote/seed force reads. -/
theorem actual_frozen_log_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0→Ω→ℝ}
    (hXm : ∀ t,Measurable[𝓕 t] (X t)) (hXc : ∀ ω,Continuous (X · ω))
    {W U a V Q J : Ω→ℝ→ℝ} (hW : ∀ ω,W ω=Ito.rpath (X · ω))
    {K : Set ℂ} {φ : ℂ→ℂ} {T : Ω→ℝ} {G : Set Ω} {s : ℝ≥0}
    (hG : MeasurableSet[𝓕 s] G) (hown : ∀ ω∈G,OwnData (W ω) K φ (T ω) (a ω) (U ω))
    (hmem : ∀ ω∈G,(s:ℝ)≤T ω)
    {ζ ζ₀ : ℝ}
    (hζ : ∀ ω∈G,∃ v,IsForwardSol (U ω) (ζ:ℂ) (a ω (T ω)) v)
    (hζ₀ : ∀ ω∈G,∃ v,IsForwardSol (U ω) (ζ₀:ℂ) (a ω (T ω)) v)
    (hV : Measurable[𝓕 s] (G.indicator fun ω=>V ω s))
    (hQ : Measurable[𝓕 s] (G.indicator fun ω=>Q ω s))
    (hJ : Measurable[𝓕 s] (G.indicator fun ω=>J ω s))
    (hclear : ∀ ω∈G,∃ r>0,Disjoint (ball (V ω s:ℂ) r) (imgHull (W ω) K s))
    {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hsafe : ∀ ω∈G,Fin.append (intermediateFixedParameter (W ω) (U ω) (a ω)
      (V ω) (Q ω) (J ω) φ ζ ζ₀ s)
      ![frzA (W ω) (U ω) (a ω) φ 0 s,frzA (W ω) (U ω) (a ω) φ 1 s,W ω s]∈safeRawLog) :
    let L (ω : Ω) := actualFrozenLogField k ρ (W ω) (U ω) (a ω) (V ω) (Q ω) (J ω) φ ζ ζ₀
    Measurable[𝓕 s] (G.indicator fun ω=>(L ω).val s (W ω s)) ∧
    Measurable[𝓕 s] (G.indicator fun ω=>(L ω).dx s (W ω s)) ∧
    Measurable[𝓕 s] (G.indicator fun ω=>(L ω).dxx s (W ω s)) := by
  intro L
  letI : MeasurableSpace Ω := 𝓕 s
  have hM (u : ℝ) (hu : u∈Icc 0 (s:ℝ)) : FrzMeas W U a K φ T G u :=
    frzMeas_of_adaptedX hXm hXc hW hG hown hu (fun ω hω=>⟨hu.1,hu.2.trans (hmem ω hω)⟩)
  obtain ⟨hv,hv₁,hv₂⟩ := intermediate_adapted_raw_jets (NNReal.coe_nonneg s) hM hV hQ hJ hclear hζ hζ₀
  have hh := intermediate_raw_read_measurable hG hk hk4 hρ hv hv₁ hv₂ hsafe
  simpa [L,actualFrozenLogField,frzA] using hh

/-- The actual extended correction has a predictable regular
positive-time version. Its value at zero is immaterial, so the
adaptation requirement is only on strictly positive alive times. -/
theorem actual_noise_from_positive_jets {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {S : Ω→ℝ≥0} {k : ℝ} (hk : 0<k)
    {q : Ω→ℝ→ℝ} {C : ℝ} (hC : 0≤C)
    (hc : ∀ ω,ContinuousOn (q ω) (Icc 0 (S ω:ℝ)))
    (hb : ∀ ω t,0<t→t≤S ω→|q ω t|≤C)
    (hm : ∀ t : ℝ≥0,0<t→Measurable[𝓕 t] ({ω|t≤S ω}.indicator fun ω=>q ω t)) :
    let θ := positiveStopped (fun t ω=> -q ω t/Real.sqrt k) S
    IsStronglyPredictable 𝓕 θ ∧ IsRiemannRegular P θ ∧
    ∀ u ω,|θ u ω|≤C/Real.sqrt k := by
  intro θ
  let Z (t : ℝ≥0) (ω : Ω) := if 0<t then -q ω t/Real.sqrt k else 0
  have hZc (ω : Ω) : ContinuousOn (Z · ω) (Ioc 0 (S ω)) := by
    apply (((hc ω).comp NNReal.continuous_coe.continuousOn
      (fun t ht=>⟨t.coe_nonneg,ht.2⟩)).neg.div_const _).congr
    intro t ht
    simp [Z,ht.1]
  have hZm (t : ℝ≥0) : Measurable[𝓕 t] ({ω|t≤S ω}.indicator (Z t)) := by
    by_cases ht : 0<t
    · apply (((hm t ht).neg.div_const (Real.sqrt k)).congr)
      intro ω
      by_cases hω : t≤S ω <;> simp [Z,ht,hω]
    · simp [Z,ht]
  have hθ : θ=positiveStopped Z S := by
    funext u ω
    by_cases hu : 0<u <;> simp [θ,Z,positiveStopped,hu]
  rw [hθ]
  refine ⟨isStronglyPredictable_positiveStopped 𝓕 hZm hZc,isRiemannRegular_positiveStopped P hZc,?_⟩
  intro u ω
  by_cases hU : 0<u ∧ u≤S ω
  · simp only [positiveStopped,hU,if_pos,Z,hU.1,abs_div,abs_neg,abs_of_pos (Real.sqrt_pos.2 hk)]
    exact div_le_div_of_nonneg_right (hb ω u (NNReal.coe_pos.2 hU.1) hU.2) (Real.sqrt_nonneg k)
  · simp [positiveStopped,hU];positivity

end IGBlueprint.Lib.N3_2
