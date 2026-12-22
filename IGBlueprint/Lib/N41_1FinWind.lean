import IGBlueprint.Lib.WindSwap

/-!
# Node 41.1: the boundary walk of a disk map winds once

`exists_log`: a continuous function without zeros on the closed unit disk has a continuous logarithm there.
`winds_circle`: if `f : closure 𝔻 → ℂ` is continuous, vanishes exactly at zero and has a nonzero derivative there, then the walk
`u ↦ f (cis (v + 2πu))` winds once about zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N41_1Fin
open IGBlueprint IGBlueprint.Lib

/-- The radial retraction to the closed unit disk. -/
def ret (z : ℂ) : ℂ := (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z

theorem continuous_ret : Continuous ret := by
  have h : ∀ z : ℂ, max 1 ‖z‖ ≠ 0 := fun z => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  exact (Complex.continuous_ofReal.comp ((continuous_const.max continuous_norm).inv₀ h)).mul continuous_id

theorem ret_mem (z : ℂ) : ret z ∈ closedBall (0 : ℂ) 1 := by
  have h : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, ret, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h.le),
    inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

theorem ret_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ret z = z := by
  rw [ret, max_eq_left (mem_closedBall_zero_iff.1 hz)]
  simp

theorem exists_log {ψ : ℂ → ℂ} (hc : ContinuousOn ψ (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, ψ z ≠ 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (L z) = ψ z := by
  have hU : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  obtain ⟨L, hL, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set ℂ)) (g := ψ ∘ ret)
    (show SimplyConnectedSpace (univ : Set ℂ) from inferInstance) isOpen_univ
    (hc.comp continuous_ret.continuousOn fun z _ => ret_mem z) (by
      rintro ⟨z, -, h⟩; exact h0 _ (ret_mem z) h)
  refine ⟨L, continuousOn_univ.1 hL, fun z hz => ?_⟩
  have := he (mem_univ z)
  simp only [Function.comp_apply, ret_eq hz] at this
  exact this

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem cis_mem (x : ℝ) : cis x ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (norm_cis x).le

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem argOf_exp (L : ℂ) : ArgOf L.im (Complex.exp L) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, Complex.ofReal_exp, cis, ← Complex.exp_add, Complex.re_add_im]

theorem cis_turn (v : ℝ) : cis (v + fullTurn) = cis v := by
  unfold cis fullTurn
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- **The boundary walk winds once.** -/
theorem winds_circle {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1)) (h0 : g 0 = 0) (hd : DifferentiableAt ℂ g 0)
    (hd0 : deriv g 0 ≠ 0) (hne : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → g z ≠ 0) (v : ℝ) :
    (Curve.ofFun fun u => pt (g (cis (v + u * fullTurn)))).winds 0 1 := by
  have hψc : ContinuousOn (dslope g 0) (closedBall 0 1) :=
    (continuousOn_dslope (closedBall_mem_nhds _ one_pos)).2 ⟨hc, hd⟩
  have hmul : ∀ z, z ≠ 0 → g z = z * dslope g 0 z := fun z hz => by
    rw [dslope_of_ne g hz, slope_def_field, h0, sub_zero, sub_zero, mul_div_cancel₀ _ hz]
  obtain ⟨L, hL, he⟩ := exists_log hψc fun z hz => by
    by_cases h : z = 0
    · rw [h, dslope_same]; exact hd0
    · exact fun h1 => hne z hz h (by rw [hmul z h, h1, mul_zero])
  have hw : Continuous fun u : ℝ => cis (v + u * fullTurn) := continuous_cis.comp (by fun_prop)
  have hF : Continuous fun u : ℝ => pt (g (cis (v + u * fullTurn))) :=
    OnePoint.continuous_coe.comp (hc.comp_continuous hw fun u => cis_mem _)
  let F : RawCurve := ⟨fun u => pt (g (cis (v + u * fullTurn))), hF.comp continuous_subtype_val⟩
  have hofF : (Curve.ofFun fun u => pt (g (cis (v + u * fullTurn)))) = Curve.ofRaw F := by
    unfold Curve.ofFun
    congr 1
    exact ContinuousMap.ext fun u => N1_2.ofFun_spec (f := fun u => pt (g (cis (v + u * fullTurn)))) hF.continuousOn u
  have hend : cis (v + 1 * fullTurn) = cis (v + 0 * fullTurn) := by rw [one_mul, zero_mul, add_zero, cis_turn]
  have hRW : WindSwap.RW F 0 1 := by
    refine ⟨?_, fun u => OnePoint.coe_ne_infty _, fun u => v + u * fullTurn + (L (cis (v + u * fullTurn))).im, ?_,
      fun u => ?_, ?_⟩
    · change pt (g (cis (v + ((0 : unitInterval) : ℝ) * fullTurn))) = pt (g (cis (v + ((1 : unitInterval) : ℝ) * fullTurn)))
      rw [Set.Icc.coe_zero, Set.Icc.coe_one, hend]
    · have h1 : Continuous fun u : ℝ => v + u * fullTurn + (L (cis (v + u * fullTurn))).im :=
        (by fun_prop : Continuous fun u : ℝ => v + u * fullTurn).add (Complex.continuous_im.comp (hL.comp hw))
      exact h1.comp continuous_subtype_val
    · have h1 := argOf_exp ((v + u * fullTurn : ℝ) * Complex.I + L (cis (v + u * fullTurn)))
      have h2 : Complex.exp ((v + u * fullTurn : ℝ) * Complex.I + L (cis (v + u * fullTurn))) =
          g (cis (v + u * fullTurn)) := by
        rw [Complex.exp_add, he _ (cis_mem _), hmul (cis (v + u * fullTurn)) (Complex.exp_ne_zero _)]
        rfl
      rw [h2] at h1
      have h3 : ((v + u * fullTurn : ℝ) * Complex.I + L (cis (v + u * fullTurn))).im =
          v + u * fullTurn + (L (cis (v + u * fullTurn))).im := by
        rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
      rw [h3] at h1
      change ArgOf _ (g (cis (v + u * fullTurn)) - 0)
      rwa [sub_zero]
    · simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
      rw [hend]
      push_cast
      ring
  rw [hofF, WindSwap.winds_iff]
  refine WindSwap.rw_of_matchCost ?_ hRW
  rw [matchCost_comm]
  exact N17_2Rev.matchCost_rep_ofRaw F

end IGBlueprint.Lib.N41_1Fin
