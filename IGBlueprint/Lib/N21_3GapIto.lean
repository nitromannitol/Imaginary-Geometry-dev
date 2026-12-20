import IGBlueprint.Lib.N21_3GapPhysical
import IGBlueprint.Lib.N21_3SlopeExhaust

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

def gapTransform (p : Seed) (i : Fin 2) : (ModeIndex → ℝ) → ℝ := ![fun x=>x none,gapMap p] i

def gapNoiseVec (p : Seed) (e : PlaneRay) (u : ℝ) (i : Fin 2) : ℝ := ![1,gapNoise p e u] i

def gapDriftVec (p : Seed) (e : PlaneRay) (u : ℝ) (i : Fin 2) : ℝ := ![0,gapDrift p e u] i

theorem gapTransform_smooth (p : Seed) (i : Fin 2) : ContDiff ℝ 3 (gapTransform p i) := by
  fin_cases i
  · exact contDiff_apply ℝ ℝ none
  · exact contDiff_gapMap p

theorem gapTransform_noise (p : Seed) (e : PlaneRay) (u : ℝ) (hu : uu p≠0)
    (x : ModeIndex → ℝ) (hR : x (some 0)=(physicalSlope p e u).re) (hI : x (some 1)=(physicalSlope p e u).im) (i : Fin 2) :
    fderiv ℝ (gapTransform p i) x (slopeNoise e u)=gapNoiseVec p e u i := by
  fin_cases i
  · change fderiv ℝ (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ModeIndex=>ℝ) none) x (slopeNoise e u)=1
    rw [(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ModeIndex=>ℝ) none).hasFDerivAt.fderiv]
    rfl
  · exact fderiv_gap_physical p e u hu x hR hI

theorem gapTransform_gen (p : Seed) (hp : p.good) (e : PlaneRay) (u : ℝ) (hu : uu p≠0)
    (x : ModeIndex → ℝ) (hR : x (some 0)=(physicalSlope p e u).re) (hI : x (some 1)=(physicalSlope p e u).im) (i : Fin 2) :
    itoGen (gapTransform p i) x (slopeDrift p e u) (fun k l=>slopeNoise e u k*slopeNoise e u l)=gapDriftVec p e u i := by
  fin_cases i
  · let ℓ : (ModeIndex→ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj none
    change itoGen ℓ x _ _=0
    rw [itoGen_rank_one]
    have hder : fderiv ℝ ℓ=fun _=>ℓ := funext fun y=>ℓ.hasFDerivAt.fderiv
    rw [hder,(hasFDerivAt_const ℓ x).fderiv]
    simp [ℓ,slopeDrift]
  · exact itoGen_gap_physical p hp e u hu x hR hI

/-- The actual bounded localized center and cosine gap have exactly the
prescribed drift and the joint rank-one bracket. -/
theorem actual_gap_ItoData {p : Seed} (hp : p.good) (hu : uu p≠0)
    {J : Measure (PlanePair p)} [IsProbabilityMeasure J] {S : Set (PlanePair p)} {τ : PlanePair p → ℝ≥0}
    {T : ℝ≥0} (hτT : ∀ x,τ x≤T) {L : ℝ → PlanePair p → ℝ}
    {M : ModeIndex → ℝ≥0 → PlanePair p → ℝ} {K : ℝ}
    (hData : ItoData J (recFiltNN J p.ρ) (slopeProcess S τ L) M
      (fun i u x=>if chartActive S τ u x then slopeDrift p x.1 u i else 0)
      (fun i j u x=>if chartActive S τ u x then slopeNoise x.1 u i*slopeNoise x.1 u j else 0) K) :
    ∃ M' K',ItoData J (recFiltNN J p.ρ) (fun t x i=>gapTransform p i (slopeProcess S τ L t x)) M'
      (fun i u x=>if chartActive S τ u x then gapDriftVec p x.1 u i else 0)
      (fun i j u x=>if chartActive S τ u x then gapNoiseVec p x.1 u i*gapNoiseVec p x.1 u j else 0) K' := by
  have hR : 0≤K+K*T := by have := hData.K_nonneg;positivity
  have hX (t : ℝ≥0) (x : PlanePair p) : ‖slopeProcess S τ L t x‖≤K+K*T := by
    have he : slopeProcess S τ L t x=slopeProcess S τ L (min t (τ x)) x := by funext i;simp [slopeProcess,min_assoc]
    rw [he]
    exact hData.norm_X_le_of_le ((min_le_right _ _).trans (hτT x)) x
  have hvan (u : ℝ) (x : PlanePair p) (hu : (T:ℝ)<u) : ¬ chartActive S τ u x := fun hx=>(not_le.2 hu) (hx.2.2.trans (NNReal.coe_le_coe.2 (hτT x)))
  let b (i : ModeIndex) (u : ℝ) (x : PlanePair p) := if chartActive S τ u x then slopeDrift p x.1 u i else 0
  let a (i j : ModeIndex) (u : ℝ) (x : PlanePair p) := if chartActive S τ u x then slopeNoise x.1 u i*slopeNoise x.1 u j else 0
  have hbT (i : ModeIndex) (u : ℝ) (x : PlanePair p) (hu : (T:ℝ)<u) : b i u x=0 := by simp [b,hvan u x hu]
  have haT (i j : ModeIndex) (u : ℝ) (x : PlanePair p) (hu : (T:ℝ)<u) : a i j u x=0 := by simp [a,hvan u x hu]
  have hpsd (u : ℝ) (x : PlanePair p) (v : ModeIndex→ℝ) : 0≤∑ i,∑ j,a i j u x*(v i*v j) := by
    by_cases hx:chartActive S τ u x
    · simpa [a,hx] using rank_one_psd (slopeNoise x.1 u) v
    · simp [a,hx]
  have hD : ItoData J (recFiltNN J p.ρ) (slopeProcess S τ L) M b a K := hData
  obtain ⟨K',hh⟩ := ItoData_comp_smooth_bdd hD hbT haT hpsd hR hX (gapTransform_smooth p)
  have hcoord (u : ℝ) (x : PlanePair p) (hx : chartActive S τ u x) :
      slopeProcess S τ L u.toNNReal x (some 0)=(physicalSlope p x.1 u).re ∧
      slopeProcess S τ L u.toNNReal x (some 1)=(physicalSlope p x.1 u).im := by
    simp [slopeProcess,hx.1,chartCLM,Real.coe_toNNReal _ hx.2.1,min_eq_left hx.2.2]
  have hb' : (fun i u x=>itoGen (gapTransform p i) (slopeProcess S τ L u.toNNReal x) (fun j=>b j u x) (fun j l=>a j l u x))=
      (fun i u x=>if chartActive S τ u x then gapDriftVec p x.1 u i else 0) := by
    funext i u x
    by_cases hx:chartActive S τ u x
    · simpa [b,a,hx] using gapTransform_gen p hp x.1 u hu _ (hcoord u x hx).1 (hcoord u x hx).2 i
    · simp [itoGen,b,a,hx]
      exact map_zero _
  have ha' : (fun i j u x=>brGen (gapTransform p i) (gapTransform p j) (slopeProcess S τ L u.toNNReal x) (fun k l=>a k l u x))=
      (fun i j u x=>if chartActive S τ u x then gapNoiseVec p x.1 u i*gapNoiseVec p x.1 u j else 0) := by
    funext i j u x
    by_cases hx:chartActive S τ u x
    · simp only [a,hx,if_true]
      rw [brGen_rank_one,gapTransform_noise p x.1 u hu _ (hcoord u x hx).1 (hcoord u x hx).2 i,
        gapTransform_noise p x.1 u hu _ (hcoord u x hx).1 (hcoord u x hx).2 j]
    · simp [brGen,a,hx]
  rw [hb',ha'] at hh
  exact ⟨_,K',hh⟩

end IGBlueprint.Lib.N21_3
