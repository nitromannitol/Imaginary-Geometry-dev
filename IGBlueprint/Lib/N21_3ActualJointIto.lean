import IGBlueprint.Lib.N21_3JointCenterModes
import IGBlueprint.Lib.N21_3JointItoStop
import IGBlueprint.Lib.N21_3HitBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito Semimart InteractingSLE

/-- The actual physical first modes and the center Brownian coordinate
carry joint stopped Itô data, with the full prescribed covariance matrix. -/
theorem actual_joint_ItoData {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {T : ℝ≥0} {S : Set (PlanePair p)} (hS : MeasurableSet[recFilt J p.ρ 0] S)
    (hSa : ∀ x∈S,x.1.admissible) {L : ℝ → PlanePair p → ℝ} (hLc : ∀ x,Continuous fun u=>L u x)
    (hB : IsFilteredBrownianReal (recFiltNN J p.ρ) (fun t x=>L t x-L 0 x) J)
    {Y : Fin 2 → ℝ → PlanePair p → ℝ} {c K : ℝ}
    (hData : ItoData J (recFiltNN J p.ρ) (fun t x i=>S.indicator (Y i (min (t:ℝ) T)) x)
      (fun i t=>S.indicator (Y i (min (t:ℝ) T))) (fun _ _ _=>0)
      (fun i j u=>S.indicator (fun x=>(Icc 0 (T:ℝ)).indicator (pairDens c x.1 i j) u)) K)
    (hCross : ∀ i : Fin 2,Martingale (fun (t : ℝ≥0) x=>S.indicator (Y i (min (t:ℝ) T)) x*
      S.indicator (fun y=>L (min (t:ℝ) T) y-L 0 y) x-
      ∫ u in (0:ℝ)..t,S.indicator (fun y=>(Icc 0 (T:ℝ)).indicator
        (centerCrossDens (![Real.cos,Real.sin] i) c y.1) u) x) (recFiltNN J p.ρ) J)
    {R : ℝ} (hR : 0 < R) (hR1 : 1 ≤ R) (hRc : Real.exp T*|c|≤R) :
    let B (t : ℝ≥0) := S.indicator (fun x=>L (min (t:ℝ) T) x-L 0 x)
    let τ := hitTime (fun t x=>B t x/R) T
    let M : Option (Fin 2) → ℝ≥0 → PlanePair p → ℝ := fun i=>i.elim B (fun i t=>S.indicator (Y i (min (t:ℝ) T)))
    let A : Option (Fin 2) → Option (Fin 2) → ℝ → PlanePair p → ℝ := fun i j u=>S.indicator (fun x=>(Icc 0 (T:ℝ)).indicator
      (fun u=>match i,j with
        | none,none=>1
        | none,some j=>centerCrossDens (![Real.cos,Real.sin] j) c x.1 u
        | some i,none=>centerCrossDens (![Real.cos,Real.sin] i) c x.1 u
        | some i,some j=>pairDens c x.1 i j u) u)
    IsStoppingTime (recFiltNN J p.ρ) (fun x=>(τ x:WithTop ℝ≥0)) ∧
    ItoData J (recFiltNN J p.ρ) (Mv (fun i t x=>M i (min t (τ x)) x))
      (fun i t x=>M i (min t (τ x)) x) (fun _ _ _=>0)
      (fun i j u x=>trunc (τ x) (fun w=>A i j w x) u) (max K R) := by
  intro B τ M A
  haveI := hJ.1
  have hBs := filtered_brownian_sqMart hB (fun t N hm h0=>recFilt_null (t:=(t:ℝ)) hm h0)
  have hBs' := isSqMart_indicator_initial (isSqMart_min_const hBs T) hS
  have hBc (x : PlanePair p) : Continuous fun t : ℝ≥0=>B t x := by
    by_cases hx:x∈S
    · have hh : Continuous fun t : ℝ≥0=>L (min (t:ℝ) T) x-L 0 x :=
        ((hLc x).comp (NNReal.continuous_coe.min continuous_const)).sub continuous_const
      simpa [B,hx] using hh
    · simpa [B,hx] using (continuous_const : Continuous fun _ : ℝ≥0=>(0:ℝ))
  have hB0 (x : PlanePair p) : B 0 x=0 := by simp [B,T.2]
  have hBm : Martingale B (recFiltNN J p.ρ) J := hBs'.mart
  let d (u : ℝ) := S.indicator (fun _ : PlanePair p=>(Icc 0 (T:ℝ)).indicator (fun _=> (1:ℝ)) u)
  let v (i : Fin 2) (u : ℝ) := S.indicator (fun x : PlanePair p=>(Icc 0 (T:ℝ)).indicator (centerCrossDens (![Real.cos,Real.sin] i) c x.1) u)
  have hdI (t : ℝ≥0) (x : PlanePair p) : (∫ u in (0:ℝ)..t,d u x)=S.indicator (fun _ : PlanePair p=>((min t T:ℝ≥0):ℝ)) x := by
    by_cases hx:x∈S
    · simp only [d,indicator_of_mem hx]
      have hh := integral_indicator_Icc (f:=fun _=> (1:ℝ)) T.2 t.2 (cut_facts (D:=1) (by norm_num) continuousOn_const (fun _ _=>by norm_num)).2.2
      simpa using hh
    · simp [d,hx]
  have hds : Martingale (fun t x=>B t x*B t x-∫ u in (0:ℝ)..t,d u x) (recFiltNN J p.ρ) J := by
    simpa only [hdI,sq,NNReal.coe_min] using hBs'.sq
  have hd (u : ℝ) (x : PlanePair p) : 0≤d u x ∧ |d u x|≤R := by
    by_cases hx:x∈S <;> by_cases hu:u∈Icc 0 (T:ℝ) <;> simp [d,hx,hu,hR.le,hR1]
  have hdm (x : PlanePair p) : Measurable fun u=>d u x := by
    by_cases hx:x∈S
    · simpa [d,hx] using (measurable_const.indicator measurableSet_Icc : Measurable ((Icc 0 (T:ℝ)).indicator (fun _=>(1:ℝ))))
    · simpa [d,hx] using (measurable_const : Measurable fun _ : ℝ=>(0:ℝ))
  have hv (i : Fin 2) (u : ℝ) (x : PlanePair p) : |v i u x|≤R := by
    by_cases hx:x∈S <;> by_cases hu:u∈Icc 0 (T:ℝ)
    · simp only [v,indicator_of_mem hx,indicator_of_mem hu]
      apply le_trans _ hRc
      apply centerCrossDens_abs _ c x.1 hu.2
      fin_cases i <;> simp [Real.abs_cos_le_one,Real.abs_sin_le_one]
    all_goals simp [v,hx,hu,hR.le]
  have hvm (i : Fin 2) (x : PlanePair p) : Measurable fun u=>v i u x := by
    by_cases hx:x∈S
    · have hc : Continuous (![Real.cos,Real.sin] i) := by fin_cases i <;> simp [Real.continuous_cos,Real.continuous_sin]
      simpa [v,hx] using (cut_facts (D:=Real.exp T*|c|) (by positivity) (continuousOn_centerCrossDens hc c (hSa x hx) T.2) (fun u hu=>centerCrossDens_abs (by intro y; fin_cases i <;> simp [Real.abs_cos_le_one,Real.abs_sin_le_one]) c x.1 hu.2)).1
    · simpa [v,hx] using (measurable_const : Measurable fun _ : ℝ=>(0:ℝ))
  have hτ : IsStoppingTime (recFiltNN J p.ρ) (fun x=>(τ x:WithTop ℝ≥0)) :=
    isStoppingTime_hitTime (fun t=>((hBm.1 t).measurable.div_const R)) (fun x=>(hBc x).div_const R) T
  refine ⟨hτ,?_⟩
  have hh := joint_ItoData_stop hData hR.le hBm hBc hds hCross hd hv hdm hvm hτ (abs_at_capped_hit hBc hB0 hR T)
  have he : (fun i j u x=>trunc (τ x) (fun w=>A i j w x) u) =
      (fun i j u x=>trunc (τ x) (fun w=> (match i,j with
         | none,none=>d
         | none,some j=>v j
         | some i,none=>v i
         | some i,some j=>fun u=>S.indicator (fun x : PlanePair p=>(Icc 0 (T:ℝ)).indicator (pairDens c x.1 i j) u)) w x) u) := by
    funext i j u x
    cases i <;> cases j <;> rfl
  rw [he]
  dsimp only at hh
  have hM : (fun (i : Option (Fin 2)) (t : ℝ≥0) (x : PlanePair p)=>
      M i (min t (τ x)) x) = (fun (i : Option (Fin 2)) (t : ℝ≥0) (x : PlanePair p)=>
        (i.elim B (fun i t=>S.indicator (Y i (min (t:ℝ) T)))) (min t (τ x)) x) := by rfl
  rw [hM]
  convert hh using 1 <;> first | rfl | (funext i j u x; cases i <;> cases j <;> rfl)

end IGBlueprint.Lib.N21_3
