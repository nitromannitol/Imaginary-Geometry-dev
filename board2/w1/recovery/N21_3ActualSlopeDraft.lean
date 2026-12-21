import IGBlueprint.Lib.N21_3SlopeIto
import IGBlueprint.Lib.N21_3ActualJointIto

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart InteractingSLE

/-- The original process has the stated joint S and center Itô data on
any prescribed common initial localization with bounded initial chart coefficient. -/
theorem actual_slope_ItoData {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {T : ℝ≥0} {S : Set (PlanePair p)} (hS : MeasurableSet[recFilt J p.ρ 0] S)
    (hSa : ∀ x∈S,x.1.admissible) (hKm : ∀ u,0≤u→Measurable[recFilt J p.ρ u] (S.indicator (fun x=>kCoef x.1 u)))
    {L : ℝ → PlanePair p → ℝ} (hLc : ∀ x,Continuous fun u=>L u x)
    (hB : IsFilteredBrownianReal (recFiltNN J p.ρ) (fun t x=>L t x-L 0 x) J)
    {Y : Fin 2 → ℝ → PlanePair p → ℝ} {C K : ℝ} (hC : C≠0)
    (hYe : ∀ x∈S,∀ u∈Icc 0 (T:ℝ),Y 0 u x=(actualFirst p x.1 u).im/2*C ∧ Y 1 u x=(actualFirst p x.1 u).re/2*C)
    (hData : ItoData J (recFiltNN J p.ρ) (fun t x i=>S.indicator (Y i (min (t:ℝ) T)) x)
      (fun i t=>S.indicator (Y i (min (t:ℝ) T))) (fun _ _ _=>0)
      (fun i j u=>S.indicator (fun x=>(Icc 0 (T:ℝ)).indicator (pairDens C x.1 i j) u)) K)
    (hCross : ∀ i : Fin 2,Martingale (fun (t : ℝ≥0) x=>S.indicator (Y i (min (t:ℝ) T)) x*
      S.indicator (fun y=>L (min (t:ℝ) T) y-L 0 y) x-
      ∫ u in (0:ℝ)..t,S.indicator (fun y=>(Icc 0 (T:ℝ)).indicator
        (centerCrossDens (![Real.cos,Real.sin] i) C y.1) u) x) (recFiltNN J p.ρ) J)
    {R : ℝ} (hR : 0 < R) (hR1 : 1 ≤ R) (hRC : Real.exp T*|C|≤R)
    (hRT : 2*Real.exp T≤R) (hK0 : ∀ x∈S,‖kCoef x.1 0‖≤R) :
    let B (t : ℝ≥0) := S.indicator (fun x=>L (min (t:ℝ) T) x-L 0 x)
    let τ := hitTime (fun t x=>B t x/R) T
    IsStoppingTime (recFiltNN J p.ρ) (fun x=>(τ x:WithTop ℝ≥0)) ∧
    ∃ M' K',ItoData J (recFiltNN J p.ρ)
      (fun t x i=>S.indicator (fun y=>i.elim (L ((min t (τ x):ℝ≥0):ℝ) y-L 0 y)
        (fun j=>chartCLM j (physicalSlope p y.1 ((min t (τ x):ℝ≥0):ℝ)))) x) M'
      (fun i u x=>if chartActive S τ u x then slopeDrift p x.1 u i else 0)
      (fun i j u x=>if chartActive S τ u x then slopeNoise x.1 u i*slopeNoise x.1 u j else 0) K' := by
  intro B τ
  haveI := hJ.1
  obtain ⟨hτ,hJData⟩ := actual_joint_ItoData hJ hS hSa hLc hB hData hCross hR hR1 hRC
  have hτT (x : PlanePair p) : τ x≤T := hitTime_le _ _ _
  let N : ModeIndex → ℝ≥0 → PlanePair p → ℝ := fun i t x=>i.elim (B (min t (τ x)) x)
      (fun j=>S.indicator (Y j (min ((min t (τ x):ℝ≥0):ℝ) T)) x)
  let A (i j : ModeIndex) (u : ℝ) (x : PlanePair p) := trunc (τ x) (fun v=>S.indicator (fun y : PlanePair p=>(Icc 0 (T:ℝ)).indicator
      (fun v=>match i,j with
        | none,none=>1
        | none,some j=>centerCrossDens (![Real.cos,Real.sin] j) C y.1 v
        | some i,none=>centerCrossDens (![Real.cos,Real.sin] i) C y.1 v
        | some i,some j=>pairDens C y.1 i j v) v) x) u
  have hN : ItoData J (recFiltNN J p.ρ) (Mv N) N (fun _ _ _=>0) A (max K R) := by
    dsimp only at hJData
    convert hJData using 1 <;> first | rfl | (funext i t x; cases i <;> rfl) | (funext t x i; cases i <;> rfl)
  let g : ModeIndex → PlanePair p → ℝ := fun j=>j.elim (fun _=>0) (fun j=>S.indicator (fun x=>chartCLM j (kCoef x.1 0)))
  let d (j : ModeIndex) (u : ℝ) (x : PlanePair p) := trunc (τ x) (fun v=>j.elim
    (S.indicator (fun _ : PlanePair p=>(Icc 0 (T:ℝ)).indicator (fun _=>(1:ℝ)) v) x)
    (fun j=>S.indicator (fun y : PlanePair p=>(Icc 0 (T:ℝ)).indicator (fun w=>chartCLM j (kVel y.1 w)) v) x)) u
  let H (t : ℝ≥0) (x : PlanePair p) (j : ModeIndex) := j.elim (S.indicator (fun _ : PlanePair p=>((min t (τ x):ℝ≥0):ℝ)) x)
      (fun j=>S.indicator (fun y=>chartCLM j (kCoef y.1 ((min t (τ x):ℝ≥0):ℝ))) x)
  let X (t : ℝ≥0) (x : PlanePair p) : ChartIndex → ℝ := Sum.elim (Mv N t x) (H t x)
  let a (i j : ChartIndex) := match i,j with | .inl i,.inl j=>A i j | _,_=>fun _ _=> (0:ℝ)
  let b : ChartIndex → ℝ → PlanePair p → ℝ := Sum.elim (fun _ _ _=>0) d
  have hAug : ItoData J (recFiltNN J p.ρ) X (Sum.elim N (fun j _=>g j)) b a (max (max K R) R) := by
    have hh := append_chart_ItoData hJ hS hSa hKm T hτ hτT hR.le hR1 hRT hK0 hN
    dsimp only at hh
    convert hh using 1 <;> first | rfl | (funext i j; cases i <;> cases j <;> rfl)
  have hXfreeze (t : ℝ≥0) (x : PlanePair p) : X t x=X (min t (τ x)) x := by
    funext i
    cases i with
    | inl i=>cases i <;> simp [X,Mv,N,min_assoc]
    | inr i=>cases i <;> simp [X,H,min_assoc]
  have hclock (t : ℝ≥0) (x : PlanePair p) (hx : chartActive S τ t x) : clockCLM (X t x)=t := by
    have hle : t≤τ x := NNReal.coe_le_coe.1 hx.2.2
    simp [clockCLM,coord,X,H,hx.1,min_eq_left (NNReal.coe_le_coe.2 hle)]
  have hphys (t : ℝ≥0) (x : PlanePair p) (hx : chartActive S τ t x) (j : Fin 2) : slopeMap p C j (X t x)=chartCLM j (physicalSlope p x.1 t) := by
    have hle : t≤τ x := NNReal.coe_le_coe.1 hx.2.2
    have hleT := hle.trans (hτT x)
    have hY := hYe x hx.1 t ⟨t.2,NNReal.coe_le_coe.2 hleT⟩
    apply slopeMap_physical p x.1 t C hC (X t x) (hclock t x hx) _ _ _ _ j
    · simpa [X,Mv,N,hx.1,min_eq_left (NNReal.coe_le_coe.2 hle),min_eq_left (NNReal.coe_le_coe.2 hleT)] using hY.1
    · simpa [X,Mv,N,hx.1,min_eq_left (NNReal.coe_le_coe.2 hle),min_eq_left (NNReal.coe_le_coe.2 hleT)] using hY.2
    · simp [X,H,hx.1,min_eq_left (NNReal.coe_le_coe.2 hle),chartCLM]
    · simp [X,H,hx.1,min_eq_left (NNReal.coe_le_coe.2 hle),chartCLM]
  have hb (i : ChartIndex) (u : ℝ) (x : PlanePair p) : b i u x=if chartActive S τ u x then chartDrift x.1 u i else 0 := by
    have ht : (τ x:ℝ)≤T := NNReal.coe_le_coe.2 (hτT x)
    cases i with
    | inl i=>simp [b,chartDrift]
    | inr j=>
      by_cases hx:x∈S <;> by_cases h0:0≤u <;> by_cases hτu:u≤(τ x:ℝ)
      all_goals cases j <;> simp [b,d,trunc,chartActive,chartDrift,hx,h0,hτu,(fun h : u≤(τ x:ℝ)=>h.trans ht)]
  have ha (i j : ChartIndex) (u : ℝ) (x : PlanePair p) : a i j u x=if chartActive S τ u x then chartNoise C x.1 u i*chartNoise C x.1 u j else 0 := by
    have ht : (τ x:ℝ)≤T := NNReal.coe_le_coe.2 (hτT x)
    cases i <;> cases j
    · rename_i i j
      by_cases hx:x∈S <;> by_cases h0:0≤u <;> by_cases hτu:u≤(τ x:ℝ)
      all_goals simp [a,A,trunc,chartActive,chartNoise,hx,h0,hτu,(fun h : u≤(τ x:ℝ)=>h.trans ht),jointDens_rank_one]
      all_goals cases i <;> cases j <;> simp [jointNoise,pairDens_rank_one]
    all_goals simp [a,chartNoise]
  obtain ⟨M',K',hSlope⟩ := slope_ItoData_of_chart hτT hC hAug hXfreeze hclock hphys hb ha
  refine ⟨hτ,M',K',?_⟩
  have he : (fun t x i=>transformed p C i (X t x)) = (fun (t : ℝ≥0) (x : PlanePair p) (i : ModeIndex)=>S.indicator (fun y=>i.elim
      (L ((min t (τ x):ℝ≥0):ℝ) y-L 0 y) (fun j=>chartCLM j (physicalSlope p y.1 ((min t (τ x):ℝ≥0):ℝ)))) x) := by
    funext t x i
    rw [hXfreeze t x]
    by_cases hx:x∈S
    · have hact : chartActive S τ (min t (τ x):ℝ≥0) x := ⟨hx,(min t (τ x)).2,NNReal.coe_le_coe.2 (min_le_right _ _)⟩
      cases i with
      | none=>simp [transformed,coord,X,Mv,N,B,hx,min_assoc,min_eq_left (NNReal.coe_le_coe.2 (hτT x))]
      | some j=>simpa [transformed,hx] using hphys (min t (τ x)) x hact j
    · have hz : X (min t (τ x)) x=0 := by funext i;cases i <;> rename_i i <;> cases i <;> simp [X,Mv,N,B,H,hx]
      rw [hz]
      cases i <;> simp [transformed,slopeMap,coord,hx]
  rw [he] at hSlope
  exact hSlope

end IGBlueprint.Lib.N21_3
