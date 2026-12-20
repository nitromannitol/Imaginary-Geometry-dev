import IGBlueprint.Lib.N21_3GapIto

set_option autoImplicit false
noncomputable section
open Set Complex MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib Semimart N21_3

def relativeActive {Ω : Type} (S : Set Ω) (τ : Ω → ℝ≥0) (u : ℝ) (x : Ω) : Prop :=
  x∈S ∧ u∈Icc 0 (τ x:ℝ)

def relativeChartNoise (C : ℝ) (e : PlaneRay) (u : ℝ) : ChartIndex → ℝ :=
  Sum.elim (fun i => i.elim 1 (fun j => Real.exp u * (![Real.cos (e.U u), -Real.sin (e.U u)] : Fin 2 → ℝ) j * C)) (fun _=>0)

theorem relativeChartNoise_inward (C : ℝ) (e : PlaneRay) (s u : ℝ) (hu : 0≤u) :
    relativeChartNoise C e (s+u) = Sum.elim
      (fun i => i.elim 1 (fun j => Real.exp (s+u)*(![Real.cos,Real.sin] : Fin 2 → ℝ→ℝ) j ((e.inward s).W u.toNNReal)*C))
      (fun _=>0) := by
  have h := cis_neg_inward e s u.toNNReal
  rw [Real.coe_toNNReal _ hu] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [cis,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im] at hr hi
  funext i
  cases i with
  | inl i =>
    cases i with
    | none => rfl
    | some j => fin_cases j <;> simp [relativeChartNoise,←hr,←hi]
  | inr i => rfl

theorem transformed_noise_absolute (p : Seed) (e : PlaneRay) (u C : ℝ) (hC : C≠0)
    (x : ChartIndex → ℝ) (ht : clockCLM x=u) (i : ModeIndex) :
    fderiv ℝ (transformed p C i) x (relativeChartNoise C e u)=slopeNoise e u i := by
  rw [fderiv_transformed_noise _ _ _ _ _ (by rfl),ht]
  cases i with
  | none=>rfl
  | some j=>
    fin_cases j <;> simp [slopeNoise,slopeLinear,coord,relativeChartNoise,chartCLM,Complex.mul_re,Complex.mul_im,Real.exp_neg,cis,Complex.exp_re,Complex.exp_im]
    all_goals field_simp [hC,(Real.exp_pos u).ne']

theorem relative_slope_ItoData_of_chart {Ω : Type} [MeasurableSpace Ω] {p : Seed} {J : Measure Ω} [IsProbabilityMeasure J]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (e : Ω → PlaneRay) (s : ℝ)
    {S : Set (Ω)} {τ : Ω → ℝ≥0} {T : ℝ≥0} (hτT : ∀ x,τ x≤T)
    {C : ℝ} (hC : C≠0) {X : ℝ≥0 → Ω → ChartIndex → ℝ}
    {M : ChartIndex → ℝ≥0 → Ω → ℝ} {b : ChartIndex → ℝ → Ω → ℝ}
    {a : ChartIndex → ChartIndex → ℝ → Ω → ℝ} {K : ℝ}
    (hData : ItoData J ℱ X M b a K)
    (hXfreeze : ∀ t x,X t x=X (min t (τ x)) x)
    (hclock : ∀ (t : ℝ≥0) x,relativeActive S τ t x→clockCLM (X t x)=s+t)
    (hphys : ∀ (t : ℝ≥0) x,relativeActive S τ t x→∀ j,slopeMap p C j (X t x)=chartCLM j (physicalSlope p (e x) (s+t)))
    (hb : ∀ i u x,b i u x=if relativeActive S τ u x then chartDrift (e x) (s+u) i else 0)
    (ha : ∀ i j u x,a i j u x=if relativeActive S τ u x then relativeChartNoise C (e x) (s+u) i*relativeChartNoise C (e x) (s+u) j else 0) :
    ∃ M' K',ItoData J ℱ (fun t x i=>transformed p C i (X t x)) M'
      (fun i u x=>if relativeActive S τ u x then slopeDrift p (e x) (s+u) i else 0)
      (fun i j u x=>if relativeActive S τ u x then slopeNoise (e x) (s+u) i*slopeNoise (e x) (s+u) j else 0) K' := by
  have hR : 0≤K+K*T := by have := hData.K_nonneg;positivity
  have hX (t : ℝ≥0) (x : Ω) : ‖X t x‖≤K+K*T := by
    rw [hXfreeze t x]
    exact hData.norm_X_le_of_le ((min_le_right _ _).trans (hτT x)) x
  have hvan (u : ℝ) (x : Ω) (hu : (T:ℝ)<u) : ¬ relativeActive S τ u x := by
    intro hh
    exact (not_le.2 hu) (hh.2.2.trans (NNReal.coe_le_coe.2 (hτT x)))
  have hbT (i : ChartIndex) (u : ℝ) (x : Ω) (hu : (T:ℝ)<u) : b i u x=0 := by rw [hb,if_neg (hvan u x hu)]
  have haT (i j : ChartIndex) (u : ℝ) (x : Ω) (hu : (T:ℝ)<u) : a i j u x=0 := by rw [ha,if_neg (hvan u x hu)]
  have hpsd (u : ℝ) (x : Ω) (v : ChartIndex → ℝ) : 0≤∑ i,∑ j,a i j u x*(v i*v j) := by
    by_cases hx:relativeActive S τ u x
    · simp_rw [ha,if_pos hx]
      exact rank_one_psd _ _
    · simp [ha,hx]
  obtain ⟨K',hh⟩ := ItoData_comp_smooth_bdd hData hbT haT hpsd hR hX (contDiff_transformed p C)
  have he (i : ModeIndex) (u : ℝ) (x : Ω) :
      itoGen (transformed p C i) (X u.toNNReal x) (fun j=>b j u x) (fun j l=>a j l u x)=
        if relativeActive S τ u x then slopeDrift p (e x) (s+u) i else 0 := by
    by_cases hx:relativeActive S τ u x
    · simp_rw [hb,ha,if_pos hx]
      have hpos := hx.2.1
      have hhx : relativeActive S τ (u.toNNReal:ℝ) x := by simpa [Real.coe_toNNReal _ hpos] using hx
      rw [itoGen_rank_one,fderiv2_transformed_noise _ _ _ _ _ (by rfl),mul_zero,add_zero]
      have hclock' := hclock u.toNNReal x hhx
      have hphys' := hphys u.toNNReal x hhx
      rw [Real.coe_toNNReal _ hpos] at hclock' hphys'
      exact transformed_drift_physical p (e x) (s+u) C _ hclock' hphys' i
    · simp [itoGen,hb,ha,hx]
      exact map_zero _
  have he2 (i j : ModeIndex) (u : ℝ) (x : Ω) :
      brGen (transformed p C i) (transformed p C j) (X u.toNNReal x) (fun k l=>a k l u x)=
        if relativeActive S τ u x then slopeNoise (e x) (s+u) i*slopeNoise (e x) (s+u) j else 0 := by
    by_cases hx:relativeActive S τ u x
    · simp_rw [ha,if_pos hx]
      have hpos := hx.2.1
      have hhx : relativeActive S τ (u.toNNReal:ℝ) x := by simpa [Real.coe_toNNReal _ hpos] using hx
      have hclock' := hclock u.toNNReal x hhx
      rw [Real.coe_toNNReal _ hpos] at hclock'
      rw [brGen_rank_one,transformed_noise_absolute p (e x) (s+u) C hC _ hclock',transformed_noise_absolute p (e x) (s+u) C hC _ hclock']
      try rfl
    · simp [brGen,ha,hx]
  rw [show (fun i u x=>itoGen (transformed p C i) (X u.toNNReal x) (fun j=>b j u x) (fun j l=>a j l u x))=_ from funext fun i=>funext fun u=>funext fun x=>he i u x] at hh
  rw [show (fun i j u x=>brGen (transformed p C i) (transformed p C j) (X u.toNNReal x) (fun k l=>a k l u x))=_ from funext fun i=>funext fun j=>funext fun u=>funext fun x=>he2 i j u x] at hh
  exact ⟨_,K',hh⟩

theorem relative_gap_ItoData {p : Seed} (hp : p.good) (hu : uu p≠0)
    {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (e : Ω → PlaneRay) (s : ℝ) {S : Set (Ω)} {τ : Ω → ℝ≥0}
    {T : ℝ≥0} (hτT : ∀ x,τ x≤T) {X : ℝ≥0 → Ω → ModeIndex → ℝ}
    (hfreeze : ∀ t x,X t x=X (min t (τ x)) x)
    (hphys : ∀ (t : ℝ≥0) x,relativeActive S τ t x→
      X t x (some 0)=(physicalSlope p (e x) (s+t)).re ∧
      X t x (some 1)=(physicalSlope p (e x) (s+t)).im)
    {M : ModeIndex → ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hData : ItoData J ℱ X M
      (fun i u x=>if relativeActive S τ u x then slopeDrift p (e x) (s+u) i else 0)
      (fun i j u x=>if relativeActive S τ u x then slopeNoise (e x) (s+u) i*slopeNoise (e x) (s+u) j else 0) K) :
    ∃ M' K',ItoData J ℱ (fun t x i=>gapTransform p i (X t x)) M'
      (fun i u x=>if relativeActive S τ u x then gapDriftVec p (e x) (s+u) i else 0)
      (fun i j u x=>if relativeActive S τ u x then gapNoiseVec p (e x) (s+u) i*gapNoiseVec p (e x) (s+u) j else 0) K' := by
  have hR : 0≤K+K*T := by have := hData.K_nonneg;positivity
  have hX (t : ℝ≥0) (x : Ω) : ‖X t x‖≤K+K*T := by
    have he := hfreeze t x
    rw [he]
    exact hData.norm_X_le_of_le ((min_le_right _ _).trans (hτT x)) x
  have hvan (u : ℝ) (x : Ω) (hu : (T:ℝ)<u) : ¬ relativeActive S τ u x := fun hx=>(not_le.2 hu) (hx.2.2.trans (NNReal.coe_le_coe.2 (hτT x)))
  let b (i : ModeIndex) (u : ℝ) (x : Ω) := if relativeActive S τ u x then slopeDrift p (e x) (s+u) i else 0
  let a (i j : ModeIndex) (u : ℝ) (x : Ω) := if relativeActive S τ u x then slopeNoise (e x) (s+u) i*slopeNoise (e x) (s+u) j else 0
  have hbT (i : ModeIndex) (u : ℝ) (x : Ω) (hu : (T:ℝ)<u) : b i u x=0 := by simp [b,hvan u x hu]
  have haT (i j : ModeIndex) (u : ℝ) (x : Ω) (hu : (T:ℝ)<u) : a i j u x=0 := by simp [a,hvan u x hu]
  have hpsd (u : ℝ) (x : Ω) (v : ModeIndex→ℝ) : 0≤∑ i,∑ j,a i j u x*(v i*v j) := by
    by_cases hx:relativeActive S τ u x
    · simpa [a,hx] using rank_one_psd (slopeNoise (e x) (s+u)) v
    · simp [a,hx]
  have hD : ItoData J ℱ X M b a K := hData
  obtain ⟨K',hh⟩ := ItoData_comp_smooth_bdd hD hbT haT hpsd hR hX (gapTransform_smooth p)
  have hcoord (u : ℝ) (x : Ω) (hx : relativeActive S τ u x) :
      X u.toNNReal x (some 0)=(physicalSlope p (e x) (s+u)).re ∧
      X u.toNNReal x (some 1)=(physicalSlope p (e x) (s+u)).im := by
    have he : (u.toNNReal:ℝ)=u := Real.coe_toNNReal _ hx.2.1
    have hh : relativeActive S τ (u.toNNReal:ℝ) x := by rw [he]; exact hx
    simpa only [he] using hphys u.toNNReal x hh
  have hb' : (fun i u x=>itoGen (gapTransform p i) (X u.toNNReal x) (fun j=>b j u x) (fun j l=>a j l u x))=
      (fun i u x=>if relativeActive S τ u x then gapDriftVec p (e x) (s+u) i else 0) := by
    funext i u x
    by_cases hx:relativeActive S τ u x
    · simpa [b,a,hx] using gapTransform_gen p hp (e x) (s+u) hu _ (hcoord u x hx).1 (hcoord u x hx).2 i
    · simp [itoGen,b,a,hx]
      exact map_zero _
  have ha' : (fun i j u x=>brGen (gapTransform p i) (gapTransform p j) (X u.toNNReal x) (fun k l=>a k l u x))=
      (fun i j u x=>if relativeActive S τ u x then gapNoiseVec p (e x) (s+u) i*gapNoiseVec p (e x) (s+u) j else 0) := by
    funext i j u x
    by_cases hx:relativeActive S τ u x
    · simp only [a,hx,if_true]
      rw [brGen_rank_one,gapTransform_noise p (e x) (s+u) hu _ (hcoord u x hx).1 (hcoord u x hx).2 i,
        gapTransform_noise p (e x) (s+u) hu _ (hcoord u x hx).1 (hcoord u x hx).2 j]
    · simp [brGen,a,hx]
  rw [hb',ha'] at hh
  exact ⟨_,K',hh⟩

end IGBlueprint.Lib.N22_1
