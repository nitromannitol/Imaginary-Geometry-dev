import IGBlueprint.Lib.N21_3GapIto
import IGBlueprint.Lib.SemimartZero

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

theorem gap_value_active {p : Seed} (hp : p.good) (hu : uu p≠0)
    {S : Set (PlanePair p)} {τ : PlanePair p → ℝ≥0} {L : ℝ → PlanePair p → ℝ}
    (u : ℝ) (x : PlanePair p) (hx : chartActive S τ u x) :
    gapTransform p 1 (slopeProcess S τ L u.toNNReal x)=1-Real.cos (x.1.X u) := by
  apply gapMap_physical p x.1 u (cc_pos p hp.1).ne' hu
  all_goals simp [slopeProcess,hx.1,chartCLM,Real.coe_toNNReal _ hx.2.1,min_eq_left hx.2.2]

theorem gapDrift_at_collision {p : Seed} (e : PlaneRay) (u : ℝ) (h : Real.cos (e.X u)=1) :
    gapDrift p e u=2*(cc p+uu p)/cc p+1/(2*cc p^2) := by
  have hs : Real.sin (e.X u)=0 := by nlinarith [Real.sin_sq_add_cos_sq (e.X u)]
  simp [gapDrift,h,hs]
  ring

/-- The actual collision set has zero occupation on each localization that
survives the entire prescribed horizon. -/
theorem ae_gap_zero_occupation {p : Seed} (hp : p.good) (hu : uu p≠0) {J : Measure (PlanePair p)} [IsProbabilityMeasure J]
    {S : Set (PlanePair p)} {τ : PlanePair p → ℝ≥0} {T : ℝ≥0} {L : ℝ → PlanePair p → ℝ}
    {M : Fin 2 → ℝ≥0 → PlanePair p → ℝ} {K : ℝ}
    (hData : ItoData J (recFiltNN J p.ρ) (fun t x i=>gapTransform p i (slopeProcess S τ L t x)) M
      (fun i u x=>if chartActive S τ u x then gapDriftVec p x.1 u i else 0)
      (fun i j u x=>if chartActive S τ u x then gapNoiseVec p x.1 u i*gapNoiseVec p x.1 u j else 0) K) :
    ∀ᵐ x∂J,x∈S→τ x=T→∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)),Real.cos (x.1.X u)≠1 := by
  let c := cc p
  let d := cc p+uu p
  let β := 2*d/c+1/(2*c^2)
  have hc : 0<c := cc_pos p hp.1
  have hd : 0<d := dd_pos p hp
  have hβ : 0<β := Y_drift_at_zero hc hd
  let X (t : ℝ≥0) (x : PlanePair p) (i : Fin 2) := gapTransform p i (slopeProcess S τ L t x)
  let b (i : Fin 2) (u : ℝ) (x : PlanePair p) := if chartActive S τ u x then gapDriftVec p x.1 u i else 0
  let a (i j : Fin 2) (u : ℝ) (x : PlanePair p) := if chartActive S τ u x then gapNoiseVec p x.1 u i*gapNoiseVec p x.1 u j else 0
  have hD : ItoData J (recFiltNN J p.ρ) X M b a K := hData
  have ha (u : ℝ) (_ : u∈Icc 0 (T:ℝ)) (x : PlanePair p) : a 1 1 u x≤(2/c^2)*|X u.toNNReal x 1| := by
    by_cases hx:chartActive S τ u x
    · simp only [a,hx,if_true,gapNoiseVec,Matrix.cons_val_one,Matrix.cons_val_zero]
      change gapNoise p x.1 u*gapNoise p x.1 u≤2/c^2*|gapTransform p 1 (slopeProcess S τ L u.toNNReal x)|
      rw [gap_value_active (L:=L) hp hu u x hx]
      have hY : 0≤1-Real.cos (x.1.X u) := sub_nonneg.2 (Real.cos_le_one _)
      rw [abs_of_nonneg hY,gapNoise]
      have he := Y_bracket (x.1.X u)
      change (-Real.sin (x.1.X u)/c)*(-Real.sin (x.1.X u)/c)≤_
      have hs : Real.sin (x.1.X u)^2≤2*(1-Real.cos (x.1.X u)) := by
        nlinarith [he,sq_nonneg (1-Real.cos (x.1.X u))]
      calc (-Real.sin (x.1.X u)/c)*(-Real.sin (x.1.X u)/c)=Real.sin (x.1.X u)^2/c^2 := by ring
        _ ≤ (2*(1-Real.cos (x.1.X u)))/c^2 := div_le_div_of_nonneg_right hs (sq_nonneg _)
        _ = _ := by ring
    · simp [a,hx];positivity
  have hb (u : ℝ) (_ : u∈Icc 0 (T:ℝ)) (x : PlanePair p) (h0 : X u.toNNReal x 1=0) : 0≤b 1 u x := by
    by_cases hx:chartActive S τ u x
    · have h' := gap_value_active (L:=L) hp hu u x hx
      change gapTransform p 1 (slopeProcess S τ L u.toNNReal x)=0 at h0
      rw [h0] at h'
      have hcos : Real.cos (x.1.X u)=1 := by linarith
      simpa [b,hx,gapDriftVec,gapDrift_at_collision x.1 u hcos,β,c,d] using hβ.le
    · simp [b,hx]
  have hocc := hD.ae_occ_eq_zero (i:=1) (C:=2/c^2) (t:=T) ha hb
  filter_upwards [hocc] with x hocc hx ht
  let f (u : ℝ) := if X u.toNNReal x 1=0 then b 1 u x else 0
  have hfm : Measurable f := by
    exact Measurable.ite (measurableSet_eq_fun ((continuous_apply 1).comp ((hD.continuous_X x).comp continuous_real_toNNReal)).measurable measurable_const) (hD.b_meas 1 x) measurable_const
  have hfb (u : ℝ) : |f u|≤K := by unfold f; split_ifs; exact hD.b_bdd 1 u x; simpa using hD.K_nonneg
  have hfi := intervalIntegrable_of_bdd hfm hfb 0 (T:ℝ)
  have hfi' : Integrable f (volume.restrict (Icc 0 (T:ℝ))) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hfi.1
  have hzero : ∫ u,f u∂(volume.restrict (Icc 0 (T:ℝ)))=0 := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (intervalIntegral.integral_of_le (f:=f) (μ:=volume) T.2).symm.trans hocc
  have hnn : ∀ᵐ u∂volume.restrict (Icc 0 (T:ℝ)),0≤f u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    unfold f
    split_ifs with hg
    · exact hb u hu x hg
    · exact le_rfl
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hfi').1 hzero,ae_restrict_mem measurableSet_Icc] with u hf hu
  intro hc'
  have hact : chartActive S τ u x := ⟨hx,by simpa [ht] using hu⟩
  have hval := gap_value_active (L:=L) hp (‹uu p≠0›) u x hact
  rw [hc',sub_self] at hval
  have hf' : f u=β := by
    simp [f,X,hval,b,hact,gapDriftVec,gapDrift_at_collision x.1 u hc',β,c,d]
  exact hβ.ne' (hf'.symm.trans hf)

end IGBlueprint.Lib.N21_3
