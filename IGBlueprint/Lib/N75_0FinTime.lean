import IGBlueprint.Lib.N75_0FinAccess
import IGBlueprint.Lib.N74_1Kernel
import IGBlueprint.Lib.KoebeAreaBound

/-! # Node 75.0, `TimeStep` and `LiftStep`

First visits: the radius bound `‖η t‖ ≤ 4 exp t` gives the lower bound of the time, and Schwarz's lemma (`radius_le`) the upper bound. The lift constant:
`θ - U^r + correction = θ + Im tipLog` is continuous with values in `2πℤ`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N75_0Fin

open IGBlueprint IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.N29_1

theorem norm_tip_le {e : PlaneRay} (hg : e.generated) (t : ℝ) : ‖e.η t‖ ≤ 4 * Real.exp t :=
  (KoebeAreaBound.generated_exterior_estimates hg t).1 _ fun h =>
    connectedComponentIn_subset _ _ h ⟨e.η t, mem_insert_of_mem _ ⟨t, le_refl t, rfl⟩, rfl⟩

theorem timeStep : TimeStep := by
  intro e hg hinf R hR
  have hη := (N24_5.continuous_η_of_generated hg).norm
  have h0 : Tendsto (fun t => ‖e.η t‖) atBot (𝓝 0) := by simpa using (hg 0).1.norm
  have h1 : Tendsto (fun t => ‖e.η t‖) atTop atTop := tendsto_norm_cobounded_atTop.comp hinf
  set S := {t : ℝ | ‖e.η t‖ = R}
  -- a time before `t` with a small norm gives a visit
  have hvis : ∀ t, R ≤ ‖e.η t‖ → ∃ u ≤ t, u ∈ S := fun t ht => by
    obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually (gt_mem_nhds hR))
    obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc (min_le_right a t) hη.continuousOn ⟨(ha _ (min_le_left a t)).le, ht⟩
    exact ⟨u, hu.2, hu1⟩
  have hbd : ∀ t ∈ S, Real.log (R / 4) ≤ t := fun t ht => by
    have h2 := norm_tip_le hg t
    rw [show ‖e.η t‖ = R from ht] at h2
    rw [Real.log_le_iff_le_exp (by positivity)]
    linarith
  have hbb : BddBelow S := ⟨_, hbd⟩
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := (h1.eventually (eventually_ge_atTop R)).exists
    obtain ⟨u, -, hu⟩ := hvis t ht
    exact ⟨u, hu⟩
  have hmem : sInf S ∈ S := (isClosed_eq hη continuous_const).csInf_mem hne hbb
  have hlt : ∀ t < sInf S, ‖e.η t‖ < R := fun t ht => by
    by_contra h
    obtain ⟨u, hu, huS⟩ := hvis t (not_lt.1 h)
    linarith [csInf_le hbb huS]
  show Real.log (R / 4) ≤ sInf S ∧ sInf S ≤ Real.log R ∧ ‖e.η (sInf S)‖ = R ∧ ∀ t < sInf S, ‖e.η t‖ < R
  refine ⟨hbd _ hmem, ?_, hmem, hlt⟩
  have h2 := N74_1Kernel.radius_le (atTip_of_generated hg (sInf S)).1 (zero_mem_trace e _) (inv_pos.2 hR)
    (ball_sub hg _ hR fun t ht => ht.eq_or_lt.elim (fun h => by rw [h]; exact hmem.le) fun h => (hlt t h).le)
  rw [Real.exp_neg, inv_le_inv₀ hR (Real.exp_pos _)] at h2
  exact (Real.le_log_iff_exp_le hR).2 h2

theorem reciprocalCorrection_eq (e : PlaneRay) (t : ℝ) : e.reciprocalCorrection t = (drvLog e t).im := by
  have h : (fun z : ℂ => if z = 0 then (1 : ℂ) else z * localCoord (e.inv t) z / Real.exp t) = diskB t (e.inv t) := by
    funext z
    unfold diskB
    split_ifs
    · rfl
    · rw [Real.exp_neg, Complex.ofReal_inv, div_eq_inv_mul, mul_assoc]
  show (limUnder (𝓝[D] (cis (-(e.U t)))) (logAt D (fun z : ℂ => if z = 0 then (1 : ℂ) else z * localCoord (e.inv t) z / Real.exp t) 0 0)).im = _
  rw [h]; rfl

theorem liftStep : LiftStep := by
  intro e hg θ hθ
  have hne : ∀ t, e.η t ≠ 0 := fun t => (hθ.2 t).1
  have hθc : Continuous θ := by simpa using hθ.1.neg
  have hF : ∀ t, θ t - e.reciprocalU t + e.reciprocalCorrection t = θ t + (e.tipLog t).im := fun t => by
    rw [reciprocalCorrection_eq, tipLog_eq_drvLog]
    simp only [PlaneRay.reciprocalU, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
    ring
  have hc : Continuous fun t : ℝ => θ t + (e.tipLog t).im := hθc.add (Complex.continuous_im.comp (continuous_tipLog hg hne))
  have he : ∀ t, cis (θ t + (e.tipLog t).im) = 1 := fun t => by
    have h1 := exp_tipLog (atTip_of_generated hg t) (hne t)
    have h2 := (hθ.2 t).2
    have h3 : (‖e.η t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hne t)
    have h4 : cis (e.tipLog t).im = e.η t / (‖e.η t‖ : ℂ) := by
      rw [eq_div_iff h3, ← h1, Complex.norm_exp, Complex.ofReal_exp, cis, ← Complex.exp_add]
      congr 1
      rw [add_comm]; exact Complex.re_add_im _
    have h5 : cis (-θ t) = cis (e.tipLog t).im := h2.trans h4.symm
    rw [← cis_mul_cis, ← h5, cis_mul_cis, add_neg_cancel]
    simp [cis]
  have key := eqOn_of_exp_const (S := univ) isPreconnected_univ (h := fun z : ℂ => ((θ z.re + (e.tipLog z.re).im : ℝ) : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp (hc.comp Complex.continuous_re)).mul continuous_const).continuousOn (a := 1) (fun z _ => he z.re) (mem_univ 0)
  refine ⟨θ 0 + (e.tipLog 0).im, fun t => ?_⟩
  rw [hF]
  have h1 := mul_right_cancel₀ Complex.I_ne_zero (key (t : ℂ) (mem_univ _))
  simpa using Complex.ofReal_injective h1

end IGBlueprint.Lib.N75_0Fin
