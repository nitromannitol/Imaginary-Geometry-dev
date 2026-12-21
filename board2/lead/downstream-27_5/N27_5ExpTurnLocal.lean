import IGBlueprint.Lib.N27_5GateLift
import IGBlueprint.Lib.N27_5Deck

/-! The frozen exponential correction is an actual continuous divided
argument on every sufficiently small log-plane neighborhood. This is
the local form needed after the global real log secant comparison. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5ExpTurnLocal
open N4_2 N27_5GateLift

/-- The frozen exponential turn uses the divided difference through
zero, with its derivative value at zero. -/
theorem expTurn_eq_dd (u v : ℂ) :
    expTurn u v=u.im+Complex.arg (dd Complex.exp 0 (v-u)) := by
  unfold expTurn
  by_cases h : u=v
  · subst v
    simp [dd,Complex.deriv_exp,Complex.arg_one]
  · have hd : (0:ℂ)≠v-u := fun he=>h (sub_eq_zero.1 he.symm).symm
    have he : dd Complex.exp 0 (v-u)=(Complex.exp (v-u)-1)/(v-u) := by
      rw [dd,if_neg hd,Complex.exp_zero,zero_sub]
      field_simp [sub_ne_zero.2 h.symm] <;> ring
    rw [if_neg h,he]

theorem dd_exp_factor (u v : ℂ) :
    dd Complex.exp u v=Complex.exp u*dd Complex.exp 0 (v-u) := by
  by_cases h : u=v
  · subst v
    simp [dd,Complex.deriv_exp]
  · have hd : (0:ℂ)≠v-u := fun he=>h (sub_eq_zero.1 he.symm).symm
    rw [dd,if_neg h,dd,if_neg hd,Complex.exp_sub,Complex.exp_zero,zero_sub]
    field_simp [sub_ne_zero.2 h,sub_ne_zero.2 h.symm,Complex.exp_ne_zero] <;> ring

/-- The divided difference at zero is continuous and equals one there,
so all sufficiently short differences have the principal argument on a
single right half-plane. -/
theorem exists_exp_slope_room : ∃ ε : ℝ,0<ε ∧ ∀ d : ℂ,‖d‖<ε→0<(dd Complex.exp 0 d).re := by
  have h : Continuous (fun d : ℂ=>dd Complex.exp 0 d) := by
    apply continuousOn_univ.1
    exact (continuousOn_dd isOpen_univ Complex.differentiable_exp.differentiableOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ _=>⟨mem_univ _,mem_univ _⟩)
  have h0 : dd Complex.exp 0 0=1 := by simp [dd,Complex.deriv_exp]
  have hh : ContinuousAt (fun d : ℂ=>(dd Complex.exp 0 d).re) 0 :=
    Complex.continuous_re.continuousAt.comp h.continuousAt
  have hpos : ∀ᶠ d in 𝓝 (0:ℂ),0<(dd Complex.exp 0 d).re := hh (Ioi_mem_nhds (by rw [h0];norm_num))
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.1 hpos
  refine ⟨ε,hε,fun d hd=>hεs ?_⟩
  rwa [mem_ball,dist_zero_right]

/-- The real exponential turn is a continuous symmetric argument on a
small open log ball, with exactly `u.im` on its diagonal. -/
theorem exists_expTurn_room (c : ℂ) :
    ∃ r : ℝ,0<r ∧
      ContinuousOn (Function.uncurry expTurn) (ball c r×ˢ ball c r) ∧
      (∀ u∈ball c r,∀ v∈ball c r,ArgOf (expTurn u v) (dd Complex.exp u v)) ∧
      (∀ u∈ball c r,∀ v∈ball c r,expTurn u v=expTurn v u) ∧
      ∀ u∈ball c r,expTurn u u=u.im := by
  obtain ⟨ε,hε,hpos⟩ := exists_exp_slope_room
  let r := ε/2
  have hr : 0<r := half_pos hε
  let U := ball c r
  have hD (u v : ℂ) (hu : u∈U) (hv : v∈U) : ‖v-u‖<ε := by
    have hu' := mem_ball.1 hu
    have hv' := mem_ball.1 hv
    have hd : ‖v-u‖≤dist v c+dist u c := by rw [←dist_eq_norm,dist_comm u c];exact dist_triangle _ _ _
    dsimp [r] at hu' hv'
    linarith
  have hDD : Continuous (fun p : ℂ×ℂ=>dd Complex.exp 0 (p.2-p.1)) := by
    apply continuousOn_univ.1
    exact (continuousOn_dd isOpen_univ Complex.differentiable_exp.differentiableOn).comp
      (continuous_const.prodMk (continuous_snd.sub continuous_fst)).continuousOn (fun _ _=>⟨mem_univ _,mem_univ _⟩)
  have hc : ContinuousOn (Function.uncurry expTurn) (U×ˢ U) := by
    have hArg := Complex.continuousOn_arg.comp hDD.continuousOn (fun p hp=>Or.inl (hpos _ (hD _ _ hp.1 hp.2)))
    exact ((Complex.continuous_im.comp continuous_fst).continuousOn.add hArg).congr fun p hp=>(expTurn_eq_dd p.1 p.2)
  have ha (u v : ℂ) (hu : u∈U) (hv : v∈U) : ArgOf (expTurn u v) (dd Complex.exp u v) := by
    rw [expTurn_eq_dd,dd_exp_factor]
    exact N4_5X.argOf_mul (N4_5X.argOf_exp u) (argOf_arg (fun he=>by
      have h := hpos (v-u) (hD u v hu hv)
      rw [he,Complex.zero_re] at h
      exact lt_irrefl _ h))
  have hs : ∀ u∈U,∀ v∈U,expTurn u v=expTurn v u := by
    have hSwap : ContinuousOn (fun p : ℂ×ℂ=>expTurn p.2 p.1) (U×ˢ U) :=
      hc.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun p hp=>⟨hp.2,hp.1⟩)
    have hArgSwap (p : ℂ×ℂ) (hp : p∈U×ˢ U) : ArgOf (expTurn p.2 p.1) (dd Complex.exp p.1 p.2) := by
      rw [dd_eq_dslope,dslope_pair_symm,←dd_eq_dslope]
      exact ha p.2 p.1 hp.2 hp.1
    have he := N5_3LiftBase.arg_lifts_eqOn ((convex_ball c r).prod (convex_ball c r)).isPreconnected
      hc hSwap (fun p hp=>ha p.1 p.2 hp.1 hp.2) hArgSwap
      (show (c,c)∈U×ˢ U from ⟨mem_ball_self hr,mem_ball_self hr⟩) rfl
    exact fun u hu v hv=>he (show (u,v)∈U×ˢ U from ⟨hu,hv⟩)
  exact ⟨r,hr,hc,ha,hs,fun u hu=>by simp [expTurn]⟩

end IGBlueprint.Lib.N27_5ExpTurnLocal

#print axioms IGBlueprint.Lib.N27_5ExpTurnLocal.expTurn_eq_dd
#print axioms IGBlueprint.Lib.N27_5ExpTurnLocal.dd_exp_factor
#print axioms IGBlueprint.Lib.N27_5ExpTurnLocal.exists_exp_slope_room
#print axioms IGBlueprint.Lib.N27_5ExpTurnLocal.exists_expTurn_room
