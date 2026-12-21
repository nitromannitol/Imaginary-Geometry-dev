import IGBlueprint.Lib.N21_3AppendChart
import IGBlueprint.Lib.N21_3SlopePhysical

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib Semimart N21_3

/-- Append the stopped actual capacity and complex Loewner coefficient
to the constant and first modes, at an arbitrary real base cut. The
coefficient is read at the base and evolves by its known local primitive. -/
theorem relative_append_chart {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {S : Set Ω} (hS : MeasurableSet[ℱ 0] S) (e : Ω→PlaneRay) (s : ℝ)
    {τ : Ω→ℝ≥0} {T : ℝ≥0} (hτT : ∀ x,τ x≤T)
    (hτ : IsStoppingTime ℱ (fun x=>(τ x:WithTop ℝ≥0)))
    (hgeo : ∀ x∈S,(e x).geometricTo (s+τ x))
    (hU : ∀ x∈S,Continuous (e x).U)
    {K₀ : Ω→ℂ} (hK₀ : StronglyMeasurable[ℱ 0] K₀)
    (hK₀eq : ∀ x∈S,K₀ x=kCoef (e x) s)
    {R : ℝ} (hR : 0≤R) (hRs : |s|≤R) (hR1 : 1≤R) (hRT : 2*Real.exp (s+T)≤R)
    (hK₀b : ∀ x∈S,‖K₀ x‖≤R)
    (hread : ∀ (t : ℝ≥0),StronglyMeasurable[ℱ t] (S.indicator (fun x=>kCoef (e x) (s+min t (τ x)))))
    {X : ℝ≥0→Ω→ModeIndex→ℝ} {M : ModeIndex→ℝ≥0→Ω→ℝ}
    {a : ModeIndex→ModeIndex→ℝ→Ω→ℝ} {K : ℝ}
    (hData : ItoData P ℱ X M (fun _ _ _=>0) a K) :
    let g (j : Option (Fin 2)) := j.elim (S.indicator (fun _ : Ω=>s))
      (fun j=>S.indicator (fun x=>chartCLM j (K₀ x)))
    let d (j : Option (Fin 2)) (u : ℝ) (x : Ω) :=
      if x∈S ∧ u∈Icc 0 (τ x:ℝ) then chartDrift (e x) (s+u) (.inr j) else 0
    let H (t : ℝ≥0) (x : Ω) (j : Option (Fin 2)) :=
      S.indicator (fun x=>j.elim (s+(min t (τ x):ℝ)) (fun j=>chartCLM j (kCoef (e x) (s+min t (τ x))))) x
    ItoData P ℱ (fun t x=>Sum.elim (X t x) (H t x))
      (Sum.elim M (fun j _=>g j)) (Sum.elim (fun _ _ _=>0) d)
      (fun i j=>match i,j with | .inl i,.inl j=>a i j | _,_=>fun _ _=>0) (max K R) := by
  intro g d H
  have hg (j : Option (Fin 2)) : StronglyMeasurable[ℱ 0] (g j) := by
    cases j with
    | none=>exact stronglyMeasurable_const.indicator hS
    | some j=>exact ((chartCLM j).continuous.comp_stronglyMeasurable hK₀).indicator hS
  have hgb (j : Option (Fin 2)) (x : Ω) : |g j x|≤R := by
    by_cases hx:x∈S
    · cases j with
      | none=>simpa [g,hx] using hRs
      | some j=>
        simp only [g,Option.elim_some,indicator_of_mem hx]
        calc |chartCLM j (K₀ x)|≤‖chartCLM j‖*‖K₀ x‖ := (chartCLM j).le_opNorm _
           _≤R := by nlinarith [chartCLM_norm_le j,hK₀b x hx,norm_nonneg (chartCLM j),norm_nonneg (K₀ x)]
    · cases j <;> simp [g,hx,hR]
  have hdb (j : Option (Fin 2)) (u : ℝ) (x : Ω) : |d j u x|≤R := by
    by_cases hx:x∈S ∧ u∈Icc 0 (τ x:ℝ)
    · cases j with
      | none=>
        rw [show d none u x=1 from by unfold d;rw [if_pos hx];rfl]
        simpa using hR1
      | some j=>
        simp only [d,hx,if_true,chartDrift,Sum.elim_inr,Option.elim_some]
        calc |chartCLM j (kVel (e x) (s+u))|≤‖chartCLM j‖*‖kVel (e x) (s+u)‖ :=
              (chartCLM j).le_opNorm _
           _≤R := by
             rw [norm_kVel]
             have hE : Real.exp (s+u)≤Real.exp (s+T) := Real.exp_le_exp.2 (by linarith [hx.2.2,show (τ x:ℝ)≤T from NNReal.coe_le_coe.2 (hτT x)])
             nlinarith [chartCLM_norm_le j,norm_nonneg (chartCLM j),Real.exp_pos (s+u)]
    · rw [show d j u x=0 from by unfold d;rw [if_neg hx]]
      simpa using hR
  have hdEq (j : Option (Fin 2)) (x : Ω) (hx : x∈S) :
      (fun u=>d j u x)=(Icc 0 (τ x:ℝ)).indicator (fun u=>chartDrift (e x) (s+u) (.inr j)) := by
    funext u
    by_cases hu : u∈Icc 0 (τ x:ℝ)
    · change (if x∈S ∧ u∈Icc 0 (τ x:ℝ) then _ else 0)=_
      rw [if_pos ⟨hx,hu⟩,indicator_of_mem hu]
    · change (if x∈S ∧ u∈Icc 0 (τ x:ℝ) then _ else 0)=_
      rw [if_neg (fun hh=>hu hh.2),indicator_of_notMem hu]
  have hdm (j : Option (Fin 2)) (x : Ω) : Measurable fun u=>d j u x := by
    by_cases hx : x∈S
    · rw [hdEq j x hx]
      apply Measurable.indicator _ measurableSet_Icc
      cases j with
      | none=>exact measurable_const
      | some j=>
        change Measurable (fun u : ℝ=>chartCLM j (kVel (e x) (s+u)))
        have hc : Continuous (fun u : ℝ=>chartCLM j (kVel (e x) (s+u))) := by
          have hUc := hU x hx
          unfold kVel cis
          fun_prop
        exact hc.measurable
    · have he : (fun u=>d j u x)=fun _=>0 := by
        funext u
        unfold d
        rw [if_neg (fun hh=>hx hh.1)]
      rw [he]
      exact measurable_const
  have he (j : Option (Fin 2)) (t : ℝ≥0) (x : Ω) : g j x+(∫ u in (0:ℝ)..t,d j u x)=H t x j := by
    by_cases hx:x∈S
    · have hI (f : ℝ→ℝ) (hi : ∀ a b,IntervalIntegrable f volume a b) :
          (∫ u in (0:ℝ)..t,(Icc 0 (τ x:ℝ)).indicator f u)=∫ u in (0:ℝ)..(min t (τ x):ℝ≥0),f u := by
        have hIi (a b : ℝ) : IntervalIntegrable ((Icc 0 (τ x:ℝ)).indicator f) volume a b :=
          ⟨(hi a b).1.indicator measurableSet_Icc,(hi a b).2.indicator measurableSet_Icc⟩
        rw [NNReal.coe_min]
        exact integral_indicator_Icc (T:=(τ x:ℝ)) (τ x).2 t.2 hIi
      cases j with
      | none=>
        have hi := hI (fun _=>1) (fun _ _=>intervalIntegrable_const)
        have hd : (fun u=>d none u x)=(Icc 0 (τ x:ℝ)).indicator (fun _=>1) := by
          rw [hdEq _ x hx]
          rfl
        simp only [g,H,indicator_of_mem hx,Option.elim_none]
        rw [hd] 
        rw [hi]
        simp
      | some j=>
        have hc : Continuous (fun u : ℝ=>kVel (e x) (s+u)) := by
          have hUc := hU x hx
          unfold kVel cis
          fun_prop
        have hi := hI (fun u=>chartCLM j (kVel (e x) (s+u))) (fun a b=>((chartCLM j).continuous.comp hc).intervalIntegrable a b)
        have hk := kCoef_sub_eq_integral (hgeo x hx) (s:=s) (t:=s+(min t (τ x):ℝ≥0)) (le_add_of_nonneg_right (min t (τ x)).2) (by have hh : ((min t (τ x):ℝ≥0):ℝ)≤τ x := NNReal.coe_le_coe.2 (min_le_right _ _); linarith)
        change kCoef (e x) (s+(min t (τ x):ℝ≥0))=kCoef (e x) s+∫ v in s..(s+(min t (τ x):ℝ≥0)),kVel (e x) v at hk
        have hd : (fun u=>d (some j) u x)=(Icc 0 (τ x:ℝ)).indicator (fun u=>chartCLM j (kVel (e x) (s+u))) := by
          rw [hdEq _ x hx]
          rfl
        simp only [g,H,indicator_of_mem hx,Option.elim_some]
        rw [hd]
        rw [hi,hK₀eq x hx,hk,map_add]
        have hshift : (∫ u in (0:ℝ)..((min t (τ x):ℝ≥0):ℝ),kVel (e x) (s+u))=
          ∫ v in s..(s+((min t (τ x):ℝ≥0):ℝ)),kVel (e x) v := by
          simpa [add_comm] using intervalIntegral.integral_comp_add_right (kVel (e x)) s (a:=0) (b:=((min t (τ x):ℝ≥0):ℝ))
        rw [←hshift,(chartCLM j).intervalIntegral_comp_comm (hc.intervalIntegrable 0 ((min t (τ x):ℝ≥0):ℝ))]
    · cases j <;> simp [g,d,H,hx]
  have had (j : Option (Fin 2)) (t : ℝ≥0) :
      StronglyMeasurable[ℱ t] (fun x=>g j x+∫ u in (0:ℝ)..t,d j u x) := by
    rw [show (fun x=>g j x+∫ u in (0:ℝ)..t,d j u x)=fun x=>H t x j from funext (he j t)]
    cases j with
    | none=>
      have hc := stronglyAdapted_stop (𝓕:=ℱ) (f:=fun t _=>s+(t:ℝ))
        (fun _=>stronglyMeasurable_const) (fun _=>continuous_const.add NNReal.continuous_coe) hτ t
      simpa [H] using hc.indicator (ℱ.mono bot_le _ hS)
    | some j=>
      have hh := (chartCLM j).continuous.comp_stronglyMeasurable (hread t)
      have hEq : (fun x=>H t x (some j))=chartCLM j ∘ S.indicator (fun x=>kCoef (e x) (s+min t (τ x))) := by
        funext x
        by_cases hx:x∈S <;> simp [H,hx]
      rw [hEq]
      exact hh
  have hh := ItoData_append_fv hData hR hg hgb hdb hdm had
  dsimp only at hh
  have hEq : (fun t x=>Sum.elim (X t x) (fun j=>g j x+∫ u in (0:ℝ)..t,d j u x))=
      (fun t x=>Sum.elim (X t x) (H t x)) := by
    funext t x i
    cases i with
    | inl i=>rfl
    | inr j=>exact he j t x
  rw [hEq] at hh
  convert hh using 1
  funext i j
  cases i <;> cases j <;> rfl

end IGBlueprint.Lib.N22_1
