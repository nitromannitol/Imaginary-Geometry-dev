import IGBlueprint.OuterArcs
import IGBlueprint.Lib.N53_2FinAcc
import IGBlueprint.Lib.N36_2FinWidDck

/-!
# Node 53.2: the boundary function of an outer view

`imp_eq`: the impression of the view is `imp`. `imp_cont`: it is continuous, also at the points which go to the outer end. `imp_deck`: a turn is a deck
transformation. `Phi_eq`: the function `Φ` of the view is `I * psi`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lift lift_deck cis_eq bd lg)
open IGBlueprint.Lib.N29_5Fin (pk tendsto_pk_right continuous_pk)
open IGBlueprint.Lib.N36_2Fin (dk dk_pk dk_vertex)

variable {U : Window} {f : SphereMap} {s w v : ℝ}

theorem imp_eq (x : ℝ) : (⟨s, f, w, v⟩ : OuterView).impression x = imp f s x := by
  show (if f (cpt x) = pole then pt 1 else packed (x * Complex.I + limUnder (𝓝[D] (cis x)) (logRatio D (localCoord f) (-s)))) = _
  unfold imp
  congr 1
  show pt (pk _) = pt (pk _)
  unfold N45_1Fin.lift N45_1Fin.bd N45_1Fin.lg
  rw [cis_eq, mul_comm]

theorem cpt_cont : Continuous fun x : ℝ => cpt x :=
  OnePoint.continuous_coe.comp (by unfold cis; fun_prop)

theorem f_cont (h : Chart U s f) : Continuous fun x : ℝ => f (cpt x) :=
  h.cont.comp_continuous cpt_cont fun x => N45_1Fin.pt_mem_cl (cis_cl x)

/-- **The impression is continuous.** -/
theorem imp_cont (h : Chart U s f) : Continuous (imp f s) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hO : IsOpen {y : ℝ | f (cpt y) ≠ pole} := (isOpen_ne (x := pole)).preimage (f_cont h)
  have hL : ContinuousOn (fun y : ℝ => pt (pk (lift f s y))) {y : ℝ | f (cpt y) ≠ pole} := by
    refine (OnePoint.continuous_coe.comp continuous_pk).comp_continuousOn ?_
    refine h.lift_cont.comp Complex.continuous_ofReal.continuousOn fun y hy => ⟨by simp, ?_⟩
    show f (pt (Complex.exp (Complex.I * (y : ℂ)))) ≠ pole
    rw [cis_eq]; exact hy
  by_cases hx : f (cpt x) = pole
  · -- near a point which goes to infinity
    have h0 : imp f s x = pt 1 := ite_eq_left hx
    show Tendsto (imp f s) (𝓝 x) (𝓝 (imp f s x))
    rw [h0]
    have h1 : Tendsto (fun y : ℝ => pt (pk (lift f s y))) (𝓝[{y : ℝ | f (cpt y) ≠ pole}] x) (𝓝 (pt 1)) := by
      refine (OnePoint.continuous_coe.tendsto _).comp (tendsto_pk_right ?_)
      have h2 : Tendsto (fun y : ℝ => pt (Complex.exp (lift f s y))) (𝓝[{y : ℝ | f (cpt y) ≠ pole}] x) (𝓝 pole) := by
        have h6 := (f_cont h).continuousAt.tendsto (x := x)
        rw [hx] at h6
        refine (h6.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have h3 := h.lift_exp (z := (y : ℂ)) (by simp) (by rw [cis_eq]; exact hy)
        rw [h3, cis_eq]; rfl
      have h3 : Tendsto (fun y : ℝ => ‖Complex.exp (lift f s y)‖) (𝓝[{y : ℝ | f (cpt y) ≠ pole}] x) atTop :=
        tendsto_norm_cocompact_atTop.comp (by
          rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]; exact tendsto_comap_iff.2 h2)
      refine (Real.tendsto_log_atTop.comp h3).congr fun y => ?_
      show Real.log ‖Complex.exp (lift f s y)‖ = _
      rw [Complex.norm_exp, Real.log_exp]
    have h4 : Tendsto (imp f s) (𝓝[{y : ℝ | f (cpt y) ≠ pole}] x) (𝓝 (pt 1)) :=
      h1.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using (ite_eq_right hy).symm)
    have h5 : Tendsto (imp f s) (𝓝[{y : ℝ | f (cpt y) ≠ pole}ᶜ] x) (𝓝 (pt 1)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have : f (cpt y) = pole := not_not.1 hy
        exact (ite_eq_left this).symm)
    rw [← nhdsWithin_univ, ← union_compl_self {y : ℝ | f (cpt y) ≠ pole}, nhdsWithin_union]
    exact h4.sup h5
  · refine (hL.continuousAt (hO.mem_nhds hx)).congr ?_
    filter_upwards [hO.mem_nhds hx] with y hy using (ite_eq_right hy).symm

/-- **A turn of the circle.** -/
theorem imp_deck (x : ℝ) (j : ℤ) : imp f s (x + j * fullTurn) = dk j (imp f s x) := by
  have h1 : cpt (x + j * fullTurn) = cpt x := by
    show pt (cis _) = pt (cis _)
    rw [← cis_eq, ← cis_eq]
    congr 1
    rw [show Complex.I * ((x + j * fullTurn : ℝ) : ℂ) = Complex.I * x + (j : ℂ) * (2 * π * Complex.I) by push_cast [fullTurn]; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold imp
  rw [h1]
  split_ifs with h
  · exact (dk_vertex j).2.symm
  · rw [dk_pk, show ((x + j * fullTurn : ℝ) : ℂ) = (x : ℂ) + 2 * π * j by push_cast [fullTurn]; ring, lift_deck]
    congr 2
    show _ = _ + fullTurn * (j : ℂ) * Complex.I
    push_cast [fullTurn]; ring

/-- **The function `Φ` of the view.** -/
theorem Phi_eq (h : Chart U s f) {Z : ℂ} (hZ : Z ∈ Om U) : (⟨s, f, w, v⟩ : OuterView).Φ Z = psi f s Z * Complex.I := by
  have hz := psi_mem h hZ
  have h1 : localCoord (InverseOn f disc) (Complex.exp Z) = Complex.exp (Complex.I * psi f s Z) := by
    have h2 : InverseOn f disc (pt (Complex.exp Z)) = pt (Complex.exp (Complex.I * psi f s Z)) := by
      have h3 : ∃ x, x ∈ disc ∧ f x = pt (Complex.exp Z) := ⟨_, ⟨_, exp_D hz, rfl⟩, exp_psi h hZ⟩
      have h4 := Classical.epsilon_spec h3
      exact h.norm.1.2.2.1.injOn h4.1 ⟨_, exp_D hz, rfl⟩ (h4.2.trans (exp_psi h hZ).symm)
    show value (InverseOn f disc (pt (Complex.exp Z))) = _
    rw [h2]; rfl
  show Z - logRatio D (localCoord f) (-s) (localCoord (InverseOn f disc) (Complex.exp Z)) = _
  rw [h1]
  have h5 := lift_eq h hz
  rw [lift_psi h hZ] at h5
  have h6 : lg f s (Complex.exp (Complex.I * psi f s Z)) = logRatio D (localCoord f) (-s) (Complex.exp (Complex.I * psi f s Z)) := by
    rfl
  rw [← h6]
  linear_combination h5

end IGBlueprint.Lib.N53_2Fin
