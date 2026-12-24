import IGBlueprint.Lib.N76_8FinTgt
import IGBlueprint.Lib.N75_0Fin
import IGBlueprint.Lib.N73_1FinKer

/-!
# Node 76.8: the readout and the noise of a ray

`readout_err`: the readout plus the increment of the reciprocal center over `[-n,n]` is bounded by three quantities which are one fixed function of
the ray, seen from the times `n` and `-n`, and a constant. `shift_tail`: since the law of the ray is stationary these quantities are tight.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib

variable {e : PlaneRay} {ρ : ℝ}

/-! ### The ray seen from another time -/

theorem view_norm (e : PlaneRay) (v t : ℝ) : ‖(e.viewedAt v).η t‖ = Real.exp (-v)*‖e.η (t+v)‖ := by
  show ‖(Real.exp (-v) : ℂ)*e.η (t+v)‖ = _
  rw [norm_mul,show (Real.exp (-v) : ℂ) = ((Real.exp (-v) : ℝ) : ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem view_one (e : PlaneRay) (v t : ℝ) : ‖(e.viewedAt v).η t‖ = 1 ↔ ‖e.η (t+v)‖ = Real.exp v := by
  rw [view_norm,Real.exp_neg,inv_mul_eq_iff_eq_mul₀ (Real.exp_pos v).ne',mul_one]

theorem view_first (h : RG e) (v : ℝ) : (e.viewedAt v).firstRadius 1 = e.firstRadius (Real.exp v)-v := by
  have g := first_least h (Real.exp_pos v)
  refine IsLeast.csInf_eq ⟨(view_one e v _).2 (by rw [sub_add_cancel]; exact g.1),fun t ht => ?_⟩
  linarith [g.2 (show t+v ∈ _ from (view_one e v t).1 ht)]

theorem view_lst (h : RG e) (v : ℝ) : lst (e.viewedAt v) 1 = lst e (Real.exp v)-v := by
  have g := lst_great h (Real.exp_pos v)
  refine IsGreatest.csSup_eq ⟨(view_one e v _).2 (by rw [sub_add_cancel]; exact g.1),fun t ht => ?_⟩
  linarith [g.2 (show t+v ∈ _ from (view_one e v t).1 ht)]

theorem view_arg {θ : ℝ → ℝ} (h : e.physicalArg θ) (v : ℝ) : (e.viewedAt v).physicalArg fun t => θ (t+v) := by
  have hE : (Real.exp (-v) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-v)).ne'
  refine ⟨h.1.comp (continuous_id.add continuous_const),fun t => ⟨mul_ne_zero hE (h.2 _).1,?_⟩⟩
  rw [(h.2 (t+v)).2,view_norm]
  show _ = (Real.exp (-v) : ℂ)*e.η (t+v)/_
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hE)]

theorem view_ag (h : RG e) (v s t : ℝ) : ag (e.viewedAt v) s-ag (e.viewedAt v) t = ag e (s+v)-ag e (t+v) := by
  obtain ⟨θ,hθ⟩ := h.exists_arg
  rw [ag_eq (view_arg hθ v),ag_eq (view_arg hθ v),ag_eq hθ,ag_eq hθ]
  ring

theorem view_cen (e : PlaneRay) (v s t : ℝ) : (e.viewedAt v).reciprocalCenter ρ s-(e.viewedAt v).reciprocalCenter ρ t =
    e.reciprocalCenter ρ (s+v)-e.reciprocalCenter ρ (t+v) := by
  simp only [PlaneRay.reciprocalCenter,PlaneRay.reciprocalU,PlaneRay.reciprocalGap,PlaneRay.viewedAt]
  ring

/-! ### The errors -/

/-- The angle between the first and the last visit of the unit circle. -/
def wE (e : PlaneRay) : ℝ := ag e (lst e 1)-ag e (e.firstRadius 1)

/-- The center between time zero and the first visit of the unit circle. -/
def vE (ρ : ℝ) (e : PlaneRay) : ℝ := e.reciprocalCenter ρ (e.firstRadius 1)-e.reciprocalCenter ρ 0

theorem wE_view (h : RG e) (v : ℝ) : wE (e.viewedAt v) = ag e (lst e (Real.exp v))-ag e (e.firstRadius (Real.exp v)) := by
  unfold wE
  rw [view_ag h,view_lst h,view_first h,sub_add_cancel,sub_add_cancel]

theorem vE_view (h : RG e) (v : ℝ) : vE ρ (e.viewedAt v) = e.reciprocalCenter ρ (e.firstRadius (Real.exp v))-e.reciprocalCenter ρ v := by
  unfold vE
  rw [view_cen,view_first h,sub_add_cancel,zero_add]

theorem cen_meas (ρ t : ℝ) : Measurable fun e : PlaneRay => e.reciprocalCenter ρ t := by
  have h1 : Measurable fun e : PlaneRay => e.U t := (measurable_pi_apply t).comp N20_0.measurable_planeU
  have h2 : Measurable fun e : PlaneRay => e.X t := (measurable_pi_apply t).comp N20_0.measurable_planeX
  exact h1.neg.add (((measurable_const.sub h2).const_mul ρ).div_const _)

theorem cen_cont (h : RG e) : Continuous (e.reciprocalCenter ρ) := by
  have h1 := N24_5.continuous_U_of_generated h.gen
  exact h1.neg.add (((continuous_const.sub h.gap).const_mul ρ).div_const _)

variable {P : Measure PlaneRay}

theorem wE_aem (hP : ∀ᵐ e ∂P, RG e) : AEMeasurable wE P :=
  (aem_good hP (u := fun t e => ag e t) (fun _ h => ag_cont h) ag_meas (lst_aem hP one_pos)).sub
    (aem_good hP (u := fun t e => ag e t) (fun _ h => ag_cont h) ag_meas (first_aem hP one_pos))

theorem vE_aem (hP : ∀ᵐ e ∂P, RG e) : AEMeasurable (vE ρ) P :=
  (aem_good hP (u := fun t e => e.reciprocalCenter ρ t) (fun _ h => cen_cont h) (cen_meas ρ) (first_aem hP one_pos)).sub (cen_meas ρ 0).aemeasurable

theorem readout_aem (hP : ∀ᵐ e ∂P, RG e) (n : ℕ) : AEMeasurable (fun e : PlaneRay => windingReadout e.path n) P := by
  have h1 := (aem_good hP (u := fun t e => ag e t) (fun _ h => ag_cont h) ag_meas (lst_aem hP (Real.exp_pos (n:ℝ)))).sub
    (aem_good hP (u := fun t e => ag e t) (fun _ h => ag_cont h) ag_meas (first_aem hP (Real.exp_pos (-(n:ℝ)))))
  exact h1.congr (hP.mono fun e h => (path_readout h n).symm)

/-- **The readout and the center.** -/
theorem readout_err (hρ : -2 < ρ) : ∃ C : ℝ, ∀ e : PlaneRay, RG e → ∀ n : ℕ,
    |windingReadout e.path n+(e.reciprocalCenter ρ n-e.reciprocalCenter ρ (-(n:ℝ)))| ≤
      |wE (e.viewedAt n)|+|vE ρ (e.viewedAt n)|+|vE ρ (e.viewedAt (-(n:ℝ)))|+C := by
  obtain ⟨C,hC,H⟩ := N75_0Fin.first_visits
  refine ⟨2*(C+fullTurn*|ρ|/(ρ+2)),fun e h n => ?_⟩
  obtain ⟨θ,hθ⟩ := h.exists_arg
  obtain ⟨b₀,-,hb⟩ := H e h.gen h.trans (-θ) (by unfold negativeAngle; rwa [neg_neg])
  have key (S : ℝ) (hS : 0 < S) : |e.reciprocalCenter ρ (e.firstRadius S)+θ (e.firstRadius S)+b₀| ≤ C+fullTurn*|ρ|/(ρ+2) := by
    have h1 := (hb S hS).2.2
    have h2 := N75_0Fin.center_le h.gen hρ (e.firstRadius S)
    simp only [Pi.neg_apply] at h1
    rw [show e.reciprocalCenter ρ (e.firstRadius S)+θ (e.firstRadius S)+b₀ =
        (e.reciprocalCenter ρ (e.firstRadius S)-e.reciprocalU (e.firstRadius S))-(-θ (e.firstRadius S)-e.reciprocalU (e.firstRadius S)-b₀) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have k1 := key _ (Real.exp_pos (n:ℝ))
  have k2 := key _ (Real.exp_pos (-(n:ℝ)))
  rw [path_readout h,wE_view h,vE_view h,vE_view h,ag_eq hθ,ag_eq hθ,ag_eq hθ]
  set x1 := e.reciprocalCenter ρ (e.firstRadius (Real.exp n))+θ (e.firstRadius (Real.exp n))+b₀
  set x2 := e.reciprocalCenter ρ (e.firstRadius (Real.exp (-(n:ℝ))))+θ (e.firstRadius (Real.exp (-(n:ℝ))))+b₀
  set a := θ (lst e (Real.exp n))-θ 0-(θ (e.firstRadius (Real.exp n))-θ 0)
  set b := e.reciprocalCenter ρ (e.firstRadius (Real.exp n))-e.reciprocalCenter ρ n
  set c := e.reciprocalCenter ρ (e.firstRadius (Real.exp (-(n:ℝ))))-e.reciprocalCenter ρ (-(n:ℝ))
  have e1 : θ (lst e (Real.exp n))-θ 0-(θ (e.firstRadius (Real.exp (-(n:ℝ))))-θ 0)+(e.reciprocalCenter ρ n-e.reciprocalCenter ρ (-(n:ℝ))) =
      a-b+c+(x1-x2) := by simp only [a,b,c,x1,x2]; ring
  rw [e1]
  have a1 := abs_add_le (a-b+c) (x1-x2)
  have a2 := abs_add_le (a-b) c
  have a3 := abs_sub a b
  have a4 := abs_sub x1 x2
  linarith

/-! ### Stationary quantities are tight -/

/-- **A fixed function of the ray, seen from other times**, is small against numbers which tend to infinity. -/
theorem shift_tail [IsProbabilityMeasure P] {T : ℕ → PlaneRay → PlaneRay} (hTm : ∀ n, AEMeasurable (T n) P) (hT : ∀ n, P.map (T n) = P) {X : PlaneRay → ℝ} (hX : AEMeasurable X P)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) : Tendsto (fun n => P {e | M n < |X (T n e)|}) atTop (𝓝 0) := by
  set Y := hX.mk X
  have hY : Measurable Y := hX.measurable_mk
  let S : ℝ → Set PlaneRay := fun k => {e | k < |Y e|}
  have hS : ∀ k, MeasurableSet (S k) := fun k => measurableSet_lt measurable_const (continuous_abs.measurable.comp hY)
  have h1 : ∀ n, P {e | M n < |X (T n e)|} = P (S (M n)) := fun n => by
    have h2 : ∀ᵐ e ∂P, X (T n e) = Y (T n e) := ae_of_ae_map (hTm n) (by rw [hT]; exact hX.ae_eq_mk)
    conv_rhs => rw [←hT n]
    rw [Measure.map_apply_of_aemeasurable (hTm n) (hS _)]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [h2] with e he
    show M n < |X (T n e)| ↔ M n < |Y (T n e)|
    rw [he]
  simp_rw [h1]
  have h3 : Tendsto (fun k : ℕ => P (S k)) atTop (𝓝 0) := by
    have h4 := tendsto_measure_iInter_atTop (μ := P) (s := fun k : ℕ => S k) (fun k => (hS k).nullMeasurableSet)
      (fun i j hij e he => lt_of_le_of_lt (by exact_mod_cast hij) (show (j:ℝ) < |Y e| from he)) ⟨0,measure_ne_top _ _⟩
    have h5 : ⋂ k : ℕ, S k = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun e he => ?_
      obtain ⟨k,hk⟩ := exists_nat_gt |Y e|
      exact lt_asymm hk (Set.mem_iInter.1 he k)
    rwa [h5,measure_empty] at h4
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 h3 δ hδ)
  filter_upwards [hM.eventually_ge_atTop (k:ℝ)] with n hn
  exact (measure_mono fun e he => lt_of_le_of_lt hn (show M n < |Y e| from he)).trans (hk k le_rfl)

end IGBlueprint.Lib.N76_8Fin
