import InteractingSLE.Spec.Sec2.T26PvLevy

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.T26Pv
open InteractingSLE.MartChar

/-- The absolute center, after subtracting its initial value, has an
independent Brownian continuation past the exit. The general stopped
driver continuation theorem applies with no force coordinates. -/
theorem center_brownian_continuation {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0→Ω→ℝ} {T : Ω→ℝ≥0}
    (hT : IsStoppingTime 𝓕 (fun ω=>(T ω:WithTop ℝ≥0)))
    (hW0 : ∀ ω,W 0 ω=0) (hWc : ∀ ω,Continuous (W · ω))
    (hstop : ∀ t ω,W (min t (T ω)) ω=W t ω)
    (hM : Martingale W 𝓕 P)
    (hQ : Martingale (fun t ω=>W t ω^2-(min t (T ω):ℝ)) 𝓕 P) :
    ∃ (Q : Measure (ℕ→ℝ)) (_ : IsProbabilityMeasure Q)
      (𝓦 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ→ℝ)))
      (B : ℝ≥0→Ω×(ℕ→ℝ)→ℝ),
      IsFilteredBrownianReal (WholeField.prodFiltration 𝓕 𝓦) B (P.prod Q) ∧
      (∀ p,Continuous (B · p)) ∧
      ∀ p t,t≤T p.1 → B t p=W t p.1 := by
  let ρ : Fin 0→ℝ := Fin.elim0
  let V : Fin 0→ℝ≥0→Ω→ℝ := Fin.elim0
  let τ (ω : Ω) : WithTop ℝ≥0 := T ω
  have hun (a : ℝ≥0) : ((a:WithTop ℝ≥0)).untopA=a := rfl
  have he : martProc (jointρ ρ ρ) W (jointV V V)=W := by
    funext t ω
    simp [martProc,martValue,Fintype.sum_sum_type,hW0]
  have hLoc : IsLocalMartingaleBefore 𝓕 P τ (martProc (jointρ ρ ρ) W (jointV V V)) := by
    rw [he]
    refine ⟨fun _=>τ,fun _=>hT,fun _ _=>le_rfl,ae_of_all _ fun ω r hr=>Filter.Eventually.of_forall fun _=>hr,?_⟩
    intro n
    have he' : stoppedProcess W τ=W := by
      funext t ω
      simp only [stoppedProcess,τ,←WithTop.coe_min,hun]
      exact hstop t ω
    rw [he']
    exact hM
  have hLoc₂ : IsLocalMartingaleBefore 𝓕 P τ
      (fun t ω=>martProc (jointρ ρ ρ) W (jointV V V) t ω^2-1*t) := by
    rw [he]
    refine ⟨fun _=>τ,fun _=>hT,fun _ _=>le_rfl,ae_of_all _ fun ω r hr=>Filter.Eventually.of_forall fun _=>hr,?_⟩
    intro n
    have he' : stoppedProcess (fun t ω=>W t ω^2-1*t) τ=
        (fun t ω=>W t ω^2-(min t (T ω):ℝ)) := by
      funext t ω
      simp only [stoppedProcess,τ,←WithTop.coe_min,hun,hstop,one_mul,NNReal.coe_min]
    rw [he']
    exact hQ
  obtain ⟨Q,hQprob,𝓦,B,hB,hBc,hBeq⟩ :=
    exists_brownian_continuation_of_martProc (κ:=1) one_pos hWc hM.stronglyAdapted
      (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
      (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) hT hLoc hLoc₂
  refine ⟨Q,hQprob,𝓦,B,hB,hBc,?_⟩
  intro p t ht
  rw [hBeq p t (WithTop.coe_le_coe.2 ht),he,Real.sqrt_one,div_one]

end IGBlueprint.Lib.N22_1
