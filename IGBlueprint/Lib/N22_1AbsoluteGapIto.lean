import IGBlueprint.Lib.N22_1StoppedModePhysical
import IGBlueprint.Lib.N22_1StoppedItoData
import IGBlueprint.Lib.N22_1RelativeChartAppend
import IGBlueprint.Lib.N22_1RelativeChartRead
import IGBlueprint.Lib.N22_1RelativeSlope

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 Semimart

/-- On a uniformly bounded localization of the three actual exterior
mode martingales, the relative chart Itô transform gives the physical
gap sine and cosine with their exact drift and mixed bracket. -/
theorem absolute_gap_Ito {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (p : Seed) (hp : p.good) (hu : uu p≠0)
    (R : Ω→PlaneRay) (s : ℝ) {C : ℝ} (hC : C≠0)
    {E S : Set Ω} (hES : S⊆E) (hS : MeasurableSet[F 0] S)
    {T τ : Ω→ℝ≥0} {H : ℝ≥0} (hτT : ∀ x,τ x≤T x) (hτH : ∀ x,τ x≤H)
    (hτ : IsStoppingTime F (fun x=>(τ x:WithTop ℝ≥0)))
    (hGeo : ∀ x∈S,(R x).geometricTo (s+τ x))
    (hCont : ∀ x∈S,Continuous (R x).U)
    {U : ℝ≥0→Ω→ℝ} (hU : StronglyAdapted F U) (hUc : ∀ x,Continuous (U · x))
    (hUeq : ∀ x∈S,∀ t : ℝ≥0,t≤τ x→U t x=(R x).U (s+t))
    (hℓ : ∀ t,Measurable[F t] (fun x=>min t (τ x)))
    {K₀ : Ω→ℂ} (hK₀ : StronglyMeasurable[F 0] K₀) (hK₀eq : ∀ x∈S,K₀ x=kCoef (R x) s)
    {L : ℝ} (hL : 0≤L) (hLs : |s|≤L) (hL1 : 1≤L) (hLH : 2*Real.exp (s+H)≤L)
    (hK₀b : ∀ x∈S,‖K₀ x‖≤L)
    (M : Fin 3→ℝ≥0→Ω→ℝ)
    (hM : ∀ i,Martingale (M i) F P) (hMc : ∀ i x,Continuous (M i · x))
    (hMeq : ∀ x∈S,∀ t i,t≤τ x→M i t x=stoppedPhysicalMode p C (R x) (s+t) i)
    (a : Fin 3→Fin 3→ℝ→Ω→ℝ)
    (hA : ∀ i j,Martingale (fun t x=>M i t x*M j t x-Semimart.Ab a i j t x) F P)
    (ha : ∀ i j u x,|a i j u x|≤L) (han : ∀ i u x,0≤a i i u x)
    (ham : ∀ i j x,Measurable (a i j · x))
    (haNeg : ∀ i j u x,u<0→a i j u x=0)
    (hNoise : ∀ i j u x,relativeActive S τ u x→
      a (modeFin i) (modeFin j) u x=
        relativeChartNoise C (R x) (s+u) (.inl i)*relativeChartNoise C (R x) (s+u) (.inl j))
    (hb : ∀ i t x,x∈S→|M i (min t (τ x)) x|≤L) :
    ∃ Z : ℝ≥0→Ω→Fin 2→ℝ,∃ M' K',
      (∀ t x,Z t x=Z (min t (τ x)) x) ∧
      (∀ t : ℝ≥0,∀ x,relativeActive S τ t x→
        Z t x 0=centerValue (R x) p (s+t) ∧ Z t x 1=1-Real.cos ((R x).X (s+t))) ∧
      ItoData P F Z M'
        (fun i u x=>if relativeActive S τ u x then gapDriftVec p (R x) (s+u) i else 0)
        (fun i j u x=>if relativeActive S τ u x then gapNoiseVec p (R x) (s+u) i*
          gapNoiseVec p (R x) (s+u) j else 0) K' := by
  let Mv₀ (i : ModeIndex) := M (modeFin i)
  let a₀ (i j : ModeIndex) := a (modeFin i) (modeFin j)
  have hN := stopped_ItoData hL (fun i=>hM (modeFin i)) (fun i=>hMc (modeFin i))
    (fun i j=>hA (modeFin i) (modeFin j)) (fun i j=>ha (modeFin i) (modeFin j))
    (fun i=>han (modeFin i)) (fun i j=>ham (modeFin i) (modeFin j)) hτ hS (fun i=>hb (modeFin i))
  let N (i : ModeIndex) (t : ℝ≥0) := S.indicator (fun x=>Mv₀ i (min t (τ x)) x)
  let A₀ (i j : ModeIndex) (u : ℝ) := S.indicator (fun x=>trunc (τ x) (a₀ i j · x) u)
  have hN' : ItoData P F (Mv N) N (fun _ _ _=>0) A₀ L := hN
  have hread := relative_chart_read hS R s hGeo hCont U hU hUc hUeq hℓ hK₀ hK₀eq
  have hAppend := relative_append_chart hS R s hτH hτ hGeo hCont hK₀ hK₀eq hL hLs hL1 hLH hK₀b hread hN'
  let H₀ (t : ℝ≥0) (x : Ω) (j : ModeIndex) :=
    S.indicator (fun x=>j.elim (s+(min t (τ x):ℝ)) (fun j=>chartCLM j (kCoef (R x) (s+min t (τ x))))) x
  let X (t : ℝ≥0) (x : Ω) : ChartIndex→ℝ := Sum.elim (Mv N t x) (H₀ t x)
  let d (j : ModeIndex) (u : ℝ) (x : Ω) := if x∈S ∧ u∈Icc 0 (τ x:ℝ)
    then chartDrift (R x) (s+u) (.inr j) else 0
  let A₁ (i j : ChartIndex) (u : ℝ) (x : Ω) :=
    if relativeActive S τ u x then relativeChartNoise C (R x) (s+u) i*relativeChartNoise C (R x) (s+u) j else 0
  have hA₁ : (fun i j : ChartIndex=>match i,j with | .inl i,.inl j=>A₀ i j | _,_=>fun _ _=>0)=A₁ := by
    funext i j u x
    cases i <;> cases j
    · rename_i i j
      by_cases hx:relativeActive S τ u x
      · have h₁ : A₀ i j u x=a₀ i j u x := by
          unfold A₀ trunc
          rw [indicator_of_mem hx.1,if_pos hx.2.2]
        rw [show A₁ (.inl i) (.inl j) u x=_ from if_pos hx]
        exact h₁.trans (hNoise i j u x hx)
      · have h₁ : A₀ i j u x=0 := by
          by_cases hSx:x∈S
          · rw [show A₀ i j u x=trunc (τ x) (a₀ i j · x) u from indicator_of_mem hSx _]
            by_cases ht:u≤(τ x:ℝ)
            · rw [trunc,if_pos ht]
              exact haNeg _ _ _ _ (lt_of_not_ge (fun h0=>hx ⟨hSx,h0,ht⟩))
            · rw [trunc,if_neg ht]
          · exact indicator_of_notMem hSx _
        rw [show A₁ (.inl i) (.inl j) u x=0 from if_neg hx]
        exact h₁
    all_goals simp [A₁,relativeChartNoise]
  let g (j : ModeIndex) := j.elim (S.indicator (fun _ : Ω=>s))
    (fun j=>S.indicator (fun x=>chartCLM j (K₀ x)))
  have hAppend' : ItoData P F X (Sum.elim N (fun j _=>g j))
      (Sum.elim (fun _ _ _=>0) d)
      (fun i j : ChartIndex=>match i,j with | .inl i,.inl j=>A₀ i j | _,_=>fun _ _=>0) (max L L) := hAppend
  rw [hA₁] at hAppend'
  have hFreeze (t : ℝ≥0) (x : Ω) : X t x=X (min t (τ x)) x := by
    funext i
    cases i with
    | inl i=>by_cases hx:x∈S <;> simp [X,Mv,N,hx,min_assoc]
    | inr i=>by_cases hx:x∈S <;> simp [X,H₀,hx,min_assoc]
  have hClock (t : ℝ≥0) (x : Ω) (hx : relativeActive S τ t x) : clockCLM (X t x)=s+t := by
    have ht : t≤τ x := NNReal.coe_le_coe.1 hx.2.2
    simp [clockCLM,coord,X,H₀,hx.1,min_eq_left ht,min_eq_left (NNReal.coe_le_coe.2 ht)]
  have hPhys (t : ℝ≥0) (x : Ω) (hx : relativeActive S τ t x) (j : Fin 2) :
      slopeMap p C j (X t x)=chartCLM j (physicalSlope p (R x) (s+t)) := by
    have ht : t≤τ x := NNReal.coe_le_coe.1 hx.2.2
    apply slopeMap_physical p (R x) (s+t) C hC (X t x) (hClock t x hx) _ _ _ _ j
    · simpa [X,Mv,N,Mv₀,modeFin,stoppedPhysicalMode,hx.1,min_eq_left ht,min_eq_left (NNReal.coe_le_coe.2 ht)] using hMeq x hx.1 t 1 ht
    · simpa [X,Mv,N,Mv₀,modeFin,stoppedPhysicalMode,hx.1,min_eq_left ht,min_eq_left (NNReal.coe_le_coe.2 ht)] using hMeq x hx.1 t 2 ht
    · simp [X,H₀,hx.1,min_eq_left ht,min_eq_left (NNReal.coe_le_coe.2 ht),chartCLM]
    · simp [X,H₀,hx.1,min_eq_left ht,min_eq_left (NNReal.coe_le_coe.2 ht),chartCLM]
  obtain ⟨M₁,K₁,hSlope⟩ := relative_slope_ItoData_of_chart R s hτH hC hAppend' hFreeze hClock hPhys
    (fun i u x=>by cases i <;> simp [d,relativeActive,chartDrift]) (fun _ _ _ _=>rfl)
  let Y (t : ℝ≥0) (x : Ω) (i : ModeIndex) := transformed p C i (X t x)
  have hYfreeze (t : ℝ≥0) (x : Ω) : Y t x=Y (min t (τ x)) x := by simp [Y,hFreeze t x]
  have hYphys (t : ℝ≥0) (x : Ω) (hx : relativeActive S τ t x) :
      Y t x (some 0)=(physicalSlope p (R x) (s+t)).re ∧ Y t x (some 1)=(physicalSlope p (R x) (s+t)).im := by
    exact ⟨hPhys t x hx 0,hPhys t x hx 1⟩
  obtain ⟨M₂,K₂,hGap⟩ := relative_gap_ItoData hp hu R s hτH hYfreeze hYphys hSlope
  let Z (t : ℝ≥0) (x : Ω) (i : Fin 2) := gapTransform p i (Y t x)
  refine ⟨Z,M₂,K₂,fun t x=>by simp [Z,hYfreeze t x],?_,hGap⟩
  intro t x hx
  obtain ⟨hy₀,hy₁⟩ := hYphys t x hx
  -- The two real gap coordinates are the algebraic transforms of the
  -- actual physical slope.
  have ht : t≤τ x := NNReal.coe_le_coe.1 hx.2.2
  refine ⟨?_,gapMap_physical p (R x) (s+t) (ne_of_gt (cc_pos p hp.1)) hu (Y t x) hy₀ hy₁⟩
  simpa [Z,gapTransform,Y,transformed,coord,X,Mv,N,Mv₀,modeFin,stoppedPhysicalMode,hx.1,min_eq_left ht,min_eq_left (NNReal.coe_le_coe.2 ht)] using hMeq x hx.1 t 0 ht

end IGBlueprint.Lib.N22_1
