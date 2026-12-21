import IGBlueprint.Lib.N28_2ChartDiagonalBank

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- Unlike a long projected chord, the exponential divided
 difference has a continuous real argument through the diagonal
when both logarithmic coordinates are sufficiently close. -/
theorem expTurn_small_diagonal : ∃ ε>0,
    ContinuousOn (Function.uncurry expTurn) {p : ℂ×ℂ|‖p.2-p.1‖<ε} ∧
    (∀ u : ℂ,expTurn u u=u.im) ∧
    ∀ u v : ℂ,‖v-u‖<ε → u≠v →
      ArgOf (expTurn u v) ((Complex.exp v-Complex.exp u)/(v-u)) := by
  let Q := Function.update (fun z : ℂ=>(Complex.exp z-Complex.exp 0)/(z-0)) 0 (Complex.exp 0)
  have hQ : Continuous Q := by
    intro z
    by_cases hz : z=0
    · subst z
      exact (Complex.hasDerivAt_exp 0).continuousAt_div
    · have hEq : Q=ᶠ[𝓝 z] fun w=>(Complex.exp w-Complex.exp 0)/(w-0) := by
        filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hz] with w hw
        simp [Q,Function.update_of_ne hw]
      exact ((Complex.continuous_exp.continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hz)).congr hEq.symm
  obtain ⟨ε,hε,hPos⟩ := exp_slope_pos
  have hp (z : ℂ) (hz : ‖z‖<ε) : 0<(Q z).re := by
    by_cases he : z=0
    · simp [Q,he]
    · simpa [Q,Function.update_of_ne he] using hPos z hz he
  let D : Set (ℂ×ℂ) := {p|‖p.2-p.1‖<ε}
  have hQc : ContinuousOn (fun p : ℂ×ℂ=>Q (p.2-p.1)) D :=
    (hQ.comp (continuous_snd.sub continuous_fst)).continuousOn
  have hAc : ContinuousOn (fun p : ℂ×ℂ=>(Q (p.2-p.1)).arg) D :=
    Complex.continuousOn_arg.comp hQc (fun p hz=>Complex.mem_slitPlane_iff.2 (Or.inl (hp _ hz)))
  have hRead (u v : ℂ) : expTurn u v=u.im+(Q (v-u)).arg := by
    by_cases he : u=v
    · simp [expTurn,he,Q]
    · simp [expTurn,he,Q,sub_ne_zero.2 he.symm]
  refine ⟨ε,hε,((Complex.continuous_im.comp continuous_fst).continuousOn.add hAc).congr
    (fun p _=>(hRead p.1 p.2)),fun u=>by simp [expTurn],?_⟩
  intro u v huv hne
  rw [hRead]
  have hv : v-u≠0 := sub_ne_zero.2 hne.symm
  have hQne : Q (v-u)≠0 := fun he=>by simpa [he] using hp _ huv
  have hProd := argOf_product (argOf_exp_im u)
    (show ArgOf (Q (v-u)).arg (Q (v-u)) from ⟨hQne,(Complex.norm_mul_exp_arg_mul_I _).symm⟩)
  have he : Complex.exp u*Q (v-u)=(Complex.exp v-Complex.exp u)/(v-u) := by
    simp only [Q,Function.update_of_ne hv,Complex.exp_zero,sub_zero,Complex.exp_sub]
    field_simp [hv,Complex.exp_ne_zero]
    ring
  rwa [he] at hProd

end IGBlueprint.Lib.N28_2
