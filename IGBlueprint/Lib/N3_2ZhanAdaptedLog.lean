import IGBlueprint.Lib.N3_2ZhanAdaptedJets

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2

/-- A smooth read of protected alive parameters is adapted after
localization. The zero extension is measurable on the full space. -/
theorem measurable_protected_read {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {G : Set Ω} (hG : MeasurableSet G) {U : Set E} (hU : IsOpen U)
    {v : Ω→E} (hv : Measurable (G.indicator v)) (hMem : ∀ ω∈G,v ω∈U)
    {f : E→ℝ} (hf : ContinuousOn f U) :
    Measurable (G.indicator fun ω=>f (v ω)) := by
  classical
  let F := U.piecewise f (fun _=>0)
  have hF : Measurable F := hf.measurable_piecewise continuousOn_const hU.measurableSet
  have he : G.indicator (fun ω=>f (v ω))=G.indicator (fun ω=>F (G.indicator v ω)) := by
    funext ω
    by_cases hω : ω∈G
    · simp [indicator_of_mem hω,F,piecewise_eq_of_mem _ (hMem ω hω)]
    · simp [indicator_of_notMem hω]
  rw [he]
  exact (hF.comp hv).indicator hG

/-- The actual density and its first two spatial derivatives have
the required adapted alive observations. -/
theorem intermediate_adapted_log_jets {Ω : Type} [MeasurableSpace Ω]
    {G : Set Ω} (hG : MeasurableSet G) {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {v v₁ v₂ : Ω→Fin 13→ℝ}
    (hv : Measurable (G.indicator v)) (hv₁ : Measurable (G.indicator v₁))
    (hv₂ : Measurable (G.indicator v₂)) (hSafe : ∀ ω∈G,v ω∈safeRawLog) :
    let f := intermediateRawLog k ρ
    Measurable (G.indicator fun ω=>f (v ω)) ∧
    Measurable (G.indicator fun ω=>jetLift f (v ω,v₁ ω)) ∧
    Measurable (G.indicator fun ω=>jetLift (jetLift f) ((v ω,v₁ ω),(v₁ ω,v₂ ω))) := by
  intro f
  have h₀ := intermediateRawLog_smooth hk hk4 hρ
  have h₁ := jetLift_smooth isOpen_safeRawLog h₀
  have h₂ := jetLift_smooth (isOpen_safeRawLog.prod isOpen_univ) h₁
  have hpair {E F : Type} [Zero E] [Zero F] [MeasurableSpace E] [MeasurableSpace F]
      {u : Ω→E} {w : Ω→F} (hu : Measurable (G.indicator u))
      (hw : Measurable (G.indicator w)) :
      Measurable (G.indicator fun ω=>(u ω,w ω)) := by
    convert hu.prodMk hw using 1
    funext ω
    by_cases hω : ω∈G <;> simp [indicator_of_mem hω,indicator_of_notMem hω]
  exact ⟨measurable_protected_read hG isOpen_safeRawLog hv hSafe h₀.continuousOn,
    measurable_protected_read hG (isOpen_safeRawLog.prod isOpen_univ) (hpair hv hv₁)
      (fun ω hω=>⟨hSafe ω hω,mem_univ _⟩) h₁.continuousOn,
    measurable_protected_read hG ((isOpen_safeRawLog.prod isOpen_univ).prod isOpen_univ)
      (hpair (hpair hv hv₁) (hpair hv₁ hv₂))
      (fun ω hω=>⟨⟨hSafe ω hω,mem_univ _⟩,mem_univ _⟩) h₂.continuousOn⟩

end IGBlueprint.Lib.N3_2
