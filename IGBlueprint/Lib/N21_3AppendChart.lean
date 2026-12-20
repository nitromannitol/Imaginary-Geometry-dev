import IGBlueprint.Lib.N21_3KFlow

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

def chartCLM (i : Fin 2) : ℂ →L[ℝ] ℝ := ![Complex.reCLM,Complex.imCLM] i

theorem chartCLM_norm_le (i : Fin 2) : ‖chartCLM i‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  fin_cases i
  · simpa [chartCLM,Real.norm_eq_abs] using abs_re_le_norm z
  · simpa [chartCLM,Real.norm_eq_abs] using abs_im_le_norm z

theorem clock_primitive (t τ T : ℝ≥0) (hτ : τ≤T) :
    (∫ u in (0:ℝ)..t,trunc τ ((Icc 0 (T:ℝ)).indicator (fun _=>(1:ℝ))) u)=((min t τ:ℝ≥0):ℝ) := by
  have hcut := cut_facts (T:=(T:ℝ)) (f:=fun _=>(1:ℝ)) (D:=1) zero_le_one continuousOn_const (by simp)
  rw [integral_trunc τ hcut.1 zero_le_one hcut.2.1 t]
  let z : ℝ := min (t:ℝ) (τ:ℝ)
  have hz : 0≤z := le_min t.2 τ.2
  have hle : z≤(T:ℝ) := (min_le_right _ _).trans (NNReal.coe_le_coe.2 hτ)
  have hI := integral_indicator_Icc (T:=(T:ℝ)) (t:=z) T.2 hz hcut.2.2
  rw [min_eq_left hle] at hI
  change (∫ u in (0:ℝ)..z,(Icc 0 (T:ℝ)).indicator (fun _=>(1:ℝ)) u)=z
  rw [hI]
  simp

/-- Append the capacity clock and the two true chart-coefficient
coordinates to the already stopped martingale vector. -/
theorem append_chart_ItoData {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {S : Set (PlanePair p)} (hS : MeasurableSet[recFilt J p.ρ 0] S)
    (hSa : ∀ x∈S,x.1.admissible) (hKm : ∀ u,0≤u→Measurable[recFilt J p.ρ u] (S.indicator (fun x=>kCoef x.1 u)))
    (T : ℝ≥0) {τ : PlanePair p → ℝ≥0} (hτ : IsStoppingTime (recFiltNN J p.ρ) (fun x=>(τ x:WithTop ℝ≥0)))
    (hτT : ∀ x,τ x≤T) {R : ℝ} (hR : 0≤R) (hR1 : 1≤R) (hRT : 2*Real.exp T≤R)
    (hK0 : ∀ x∈S,‖kCoef x.1 0‖≤R)
    {ι : Type} [Fintype ι] [DecidableEq ι] {X : ℝ≥0 → PlanePair p → ι → ℝ}
    {M : ι → ℝ≥0 → PlanePair p → ℝ} {a : ι → ι → ℝ → PlanePair p → ℝ} {K : ℝ}
    (hData : ItoData J (recFiltNN J p.ρ) X M (fun _ _ _=>0) a K) :
    let g : Option (Fin 2) → PlanePair p → ℝ := fun j=>j.elim (fun _=>0) (fun j=>S.indicator (fun x=>chartCLM j (kCoef x.1 0)))
    let d (j : Option (Fin 2)) (u : ℝ) (x : PlanePair p) := trunc (τ x) (fun v=>j.elim (S.indicator (fun _ : PlanePair p=>(Icc 0 (T:ℝ)).indicator (fun _=>(1:ℝ)) v) x)
      (fun j=>S.indicator (fun y : PlanePair p=>(Icc 0 (T:ℝ)).indicator (fun w=>chartCLM j (kVel y.1 w)) v) x)) u
    let H (t : ℝ≥0) (x : PlanePair p) (j : Option (Fin 2)) := j.elim (S.indicator (fun _ : PlanePair p=>((min t (τ x):ℝ≥0):ℝ)) x)
      (fun j=>S.indicator (fun y=>chartCLM j (kCoef y.1 ((min t (τ x):ℝ≥0):ℝ))) x)
    ItoData J (recFiltNN J p.ρ) (fun t x=>Sum.elim (X t x) (H t x))
      (Sum.elim M (fun j _=>g j)) (Sum.elim (fun _ _ _=>0) d)
      (fun i j=>match i,j with | .inl i,.inl j=>a i j | _,_=>fun _ _=>0) (max K R) := by
  intro g d H
  haveI := hJ.1
  have hKj (j : Fin 2) := k_coordinate_stopped hJ hS hSa hKm T hτ hτT (chartCLM j)
  have hg (j : Option (Fin 2)) : StronglyMeasurable[recFiltNN J p.ρ 0] (g j) := by
    cases j with
    | none=>exact stronglyMeasurable_const
    | some j=>exact (hKj j).1
  have hgb (j : Option (Fin 2)) (x : PlanePair p) : |g j x|≤R := by
    cases j with
    | none=>simp [g,hR]
    | some j=>
      by_cases hx:x∈S
      · simp only [g,Option.elim_some,indicator_of_mem hx]
        calc |chartCLM j (kCoef x.1 0)| ≤ ‖chartCLM j‖*‖kCoef x.1 0‖ := (chartCLM j).le_opNorm _
          _ ≤ R := by nlinarith [chartCLM_norm_le j,hK0 x hx,norm_nonneg (chartCLM j),norm_nonneg (kCoef x.1 0)]
      · simp [g,hx,hR]
  have hdb (j : Option (Fin 2)) (u : ℝ) (x : PlanePair p) : |d j u x|≤R := by
    cases j with
    | none=>
      apply abs_trunc_le _ hR _ u
      intro w
      by_cases hx:x∈S <;> by_cases hw:w∈Icc 0 (T:ℝ) <;> simp [hx,hw,hR,hR1]
    | some j=>exact ((hKj j).2.2.1 u x).trans (by nlinarith [chartCLM_norm_le j,norm_nonneg (chartCLM j),Real.exp_pos (T:ℝ)])
  have hdm (j : Option (Fin 2)) (x : PlanePair p) : Measurable fun u=>d j u x := by
    cases j with
    | none=>
      apply measurable_trunc
      by_cases hx:x∈S
      · simpa [hx] using (measurable_const.indicator measurableSet_Icc : Measurable ((Icc 0 (T:ℝ)).indicator fun _=>(1:ℝ)))
      · simpa [hx] using (measurable_const : Measurable fun _ : ℝ=>(0:ℝ))
    | some j=>exact (hKj j).2.1 x
  have he (j : Option (Fin 2)) (t : ℝ≥0) (x : PlanePair p) : g j x+(∫ u in (0:ℝ)..t,d j u x)=H t x j := by
    cases j with
    | none=>
      by_cases hx:x∈S
      · simpa [g,d,H,hx] using clock_primitive t (τ x) T (hτT x)
      · simp [g,d,H,hx,trunc]
    | some j=>exact (hKj j).2.2.2.1 t x
  have had (j : Option (Fin 2)) (t : ℝ≥0) : StronglyMeasurable[recFiltNN J p.ρ t] (fun x=>g j x+∫ u in (0:ℝ)..t,d j u x) := by
    cases j with
    | none=>
      have hc := stronglyAdapted_stop (𝓕:=recFiltNN J p.ρ) (f:=fun t _=> (t:ℝ)) (fun _=>stronglyMeasurable_const) (fun _=>NNReal.continuous_coe) hτ t
      have hE : (fun x=>g none x+∫ u in (0:ℝ)..t,d none u x)=S.indicator (fun x=>((min t (τ x):ℝ≥0):ℝ)) := by
        funext x
        convert he none t x using 1
        by_cases hx:x∈S <;> simp [H,hx]
      rw [hE]
      exact hc.indicator ((recFiltNN J p.ρ).mono (zero_le : (0:ℝ≥0)≤t) S hS)
    | some j=>exact (hKj j).2.2.2.2 t
  have hh := ItoData_append_fv hData hR hg hgb hdb hdm had
  dsimp only at hh
  have hE : (fun t x=>Sum.elim (X t x) (fun j=>g j x+∫ u in (0:ℝ)..t,d j u x))=(fun t x=>Sum.elim (X t x) (H t x)) := by
    funext t x i
    cases i with
    | inl i=>rfl
    | inr j=>exact he j t x
  rw [hE] at hh
  convert hh using 1
  funext i j
  cases i <;> cases j <;> rfl

end IGBlueprint.Lib.N21_3
