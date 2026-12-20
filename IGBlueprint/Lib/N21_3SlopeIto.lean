import IGBlueprint.Lib.N21_3SlopePhysical
import IGBlueprint.Lib.N21_3SmoothBounded

set_option autoImplicit false
noncomputable section
open Set Complex MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

def slopeNoise (e : PlaneRay) (u : ℝ) (i : ModeIndex) : ℝ := i.elim 1 (fun j=>chartCLM j (I*cis (e.U u)))

def slopeDrift (p : Seed) (e : PlaneRay) (u : ℝ) (i : ModeIndex) : ℝ :=
    i.elim 0 (fun j=> -chartCLM j (physicalSlope p e u+((p.A:ℂ)+I*p.b)*cis (e.U u)))

def chartActive {p : Seed} (S : Set (PlanePair p)) (τ : PlanePair p → ℝ≥0) (u : ℝ) (x : PlanePair p) : Prop := x∈S ∧ u∈Icc 0 (τ x:ℝ)

/-- Convert actual augmented chart data into the slope and center Itô
process, with the geometric drift and rank-one noise. -/
theorem slope_ItoData_of_chart {p : Seed} {J : Measure (PlanePair p)} [IsProbabilityMeasure J]
    {S : Set (PlanePair p)} {τ : PlanePair p → ℝ≥0} {T : ℝ≥0} (hτT : ∀ x,τ x≤T)
    {C : ℝ} (hC : C≠0) {X : ℝ≥0 → PlanePair p → ChartIndex → ℝ}
    {M : ChartIndex → ℝ≥0 → PlanePair p → ℝ} {b : ChartIndex → ℝ → PlanePair p → ℝ}
    {a : ChartIndex → ChartIndex → ℝ → PlanePair p → ℝ} {K : ℝ}
    (hData : ItoData J (recFiltNN J p.ρ) X M b a K)
    (hXfreeze : ∀ t x,X t x=X (min t (τ x)) x)
    (hclock : ∀ (t : ℝ≥0) x,chartActive S τ t x→clockCLM (X t x)=t)
    (hphys : ∀ (t : ℝ≥0) x,chartActive S τ t x→∀ j,slopeMap p C j (X t x)=chartCLM j (physicalSlope p x.1 t))
    (hb : ∀ i u x,b i u x=if chartActive S τ u x then chartDrift x.1 u i else 0)
    (ha : ∀ i j u x,a i j u x=if chartActive S τ u x then chartNoise C x.1 u i*chartNoise C x.1 u j else 0) :
    ∃ M' K',ItoData J (recFiltNN J p.ρ) (fun t x i=>transformed p C i (X t x)) M'
      (fun i u x=>if chartActive S τ u x then slopeDrift p x.1 u i else 0)
      (fun i j u x=>if chartActive S τ u x then slopeNoise x.1 u i*slopeNoise x.1 u j else 0) K' := by
  have hR : 0≤K+K*T := by have := hData.K_nonneg;positivity
  have hX (t : ℝ≥0) (x : PlanePair p) : ‖X t x‖≤K+K*T := by
    rw [hXfreeze t x]
    exact hData.norm_X_le_of_le ((min_le_right _ _).trans (hτT x)) x
  have hvan (u : ℝ) (x : PlanePair p) (hu : (T:ℝ)<u) : ¬ chartActive S τ u x := by
    intro hh
    exact (not_le.2 hu) (hh.2.2.trans (NNReal.coe_le_coe.2 (hτT x)))
  have hbT (i : ChartIndex) (u : ℝ) (x : PlanePair p) (hu : (T:ℝ)<u) : b i u x=0 := by rw [hb,if_neg (hvan u x hu)]
  have haT (i j : ChartIndex) (u : ℝ) (x : PlanePair p) (hu : (T:ℝ)<u) : a i j u x=0 := by rw [ha,if_neg (hvan u x hu)]
  have hpsd (u : ℝ) (x : PlanePair p) (v : ChartIndex → ℝ) : 0≤∑ i,∑ j,a i j u x*(v i*v j) := by
    by_cases hx:chartActive S τ u x
    · simp_rw [ha,if_pos hx]
      exact rank_one_psd _ _
    · simp [ha,hx]
  obtain ⟨K',hh⟩ := ItoData_comp_smooth_bdd hData hbT haT hpsd hR hX (contDiff_transformed p C)
  have he (i : ModeIndex) (u : ℝ) (x : PlanePair p) :
      itoGen (transformed p C i) (X u.toNNReal x) (fun j=>b j u x) (fun j l=>a j l u x)=
        if chartActive S τ u x then slopeDrift p x.1 u i else 0 := by
    by_cases hx:chartActive S τ u x
    · simp_rw [hb,ha,if_pos hx]
      have hpos := hx.2.1
      have hhx : chartActive S τ (u.toNNReal:ℝ) x := by simpa [Real.coe_toNNReal _ hpos] using hx
      rw [itoGen_rank_one,fderiv2_transformed_noise _ _ _ _ _ (by rfl),mul_zero,add_zero]
      have hclock' := hclock u.toNNReal x hhx
      have hphys' := hphys u.toNNReal x hhx
      rw [Real.coe_toNNReal _ hpos] at hclock' hphys'
      exact transformed_drift_physical p x.1 u C _ hclock' hphys' i
    · simp [itoGen,hb,ha,hx]
      exact map_zero _
  have he2 (i j : ModeIndex) (u : ℝ) (x : PlanePair p) :
      brGen (transformed p C i) (transformed p C j) (X u.toNNReal x) (fun k l=>a k l u x)=
        if chartActive S τ u x then slopeNoise x.1 u i*slopeNoise x.1 u j else 0 := by
    by_cases hx:chartActive S τ u x
    · simp_rw [ha,if_pos hx]
      have hpos := hx.2.1
      have hhx : chartActive S τ (u.toNNReal:ℝ) x := by simpa [Real.coe_toNNReal _ hpos] using hx
      have hclock' := hclock u.toNNReal x hhx
      rw [Real.coe_toNNReal _ hpos] at hclock'
      rw [brGen_rank_one,transformed_noise_physical p x.1 u C hpos hC _ hclock',transformed_noise_physical p x.1 u C hpos hC _ hclock']
      rfl
    · simp [brGen,ha,hx]
  rw [show (fun i u x=>itoGen (transformed p C i) (X u.toNNReal x) (fun j=>b j u x) (fun j l=>a j l u x))=_ from funext fun i=>funext fun u=>funext fun x=>he i u x] at hh
  rw [show (fun i j u x=>brGen (transformed p C i) (transformed p C j) (X u.toNNReal x) (fun k l=>a k l u x))=_ from funext fun i=>funext fun j=>funext fun u=>funext fun x=>he2 i j u x] at hh
  exact ⟨_,K',hh⟩

end IGBlueprint.Lib.N21_3
