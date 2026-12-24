import IGBlueprint.Lib.N76_8FinRdo
import IGBlueprint.Lib.N75_1FinFst
import IGBlueprint.Lib.N74_3FinChd
import IGBlueprint.Lib.N38_6FinAsm

/-!
# Node 76.8: angles and visits along one ray

`ag`: the continuous argument of a ray from time zero, a measurable function of the ray. `lst`: the last visit to a circle, measurable.
`path_readout`: the winding readout of the path of a ray is the change of the argument between a first and a last visit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N73_1Fin (liftM liftM_eq measurable_liftM)
open IGBlueprint.Lib.N75_1Fin (aem_of_Iic aem_at aemeasurable_first)
open IGBlueprint.Lib.N20_0 (measurable_planeη)

variable {e : PlaneRay} {R : ℝ}

/-- The rays in use. -/
structure RG (e : PlaneRay) : Prop where
  gen : e.generated
  trans : Tendsto e.η atTop (Bornology.cobounded ℂ)
  ne : ∀ t, e.η t ≠ 0
  gap : Continuous e.X

theorem rg_ae {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∀ᵐ e ∂wpLaw q ρ μ, RG e := by
  filter_upwards [N38_6Fin.wp_reg μ hq hρ,(N73_1Fin.wp_law μ hq hρ).2.1] with e h1 h2
  exact ⟨h1.1,h1.2.1,h1.2.2,h2.2.1⟩

theorem RG.cont (h : RG e) : Continuous e.η := N24_5.continuous_η_of_generated h.gen

theorem RG.exists_arg (h : RG e) : ∃ θ, e.physicalArg θ := N76_9Fin.exists_physicalArg h.cont h.ne

/-- The argument from time zero. -/
def ag (e : PlaneRay) (t : ℝ) : ℝ := liftM (fun r => e.η r/(‖e.η r‖ : ℂ)) t

theorem ag_meas (t : ℝ) : Measurable fun e => ag e t := by
  refine (measurable_liftM t).comp (Measurable.of_eval fun r => ?_)
  have h : Measurable fun e : PlaneRay => e.η r := (measurable_pi_apply r).comp measurable_planeη
  exact h.div (Complex.measurable_ofReal.comp h.norm)

theorem ag_eq {θ : ℝ → ℝ} (h : e.physicalArg θ) (t : ℝ) : ag e t = θ t-θ 0 := by
  have h2 : (fun r => e.η r/(‖e.η r‖ : ℂ)) = fun r => cis (θ r) := funext fun r => (h.2 r).2.symm
  unfold ag
  rw [h2,liftM_eq h.1]

theorem ag_cont (h : RG e) : Continuous (ag e) := by
  obtain ⟨θ,hθ⟩ := h.exists_arg
  rw [show ag e = fun t => θ t-θ 0 from funext (ag_eq hθ)]
  exact hθ.1.sub continuous_const

/-- **Evaluation at a measurable time**, for processes which are continuous on the rays in use. -/
theorem aem_good {P : Measure PlaneRay} (hP : ∀ᵐ e ∂P, RG e) {u : ℝ → PlaneRay → ℝ} (hc : ∀ e, RG e → Continuous (u · e))
    (hm : ∀ t, Measurable (u t)) {T : PlaneRay → ℝ} (hT : AEMeasurable T P) : AEMeasurable (fun e => u (T e) e) P := by
  classical
  set N := toMeasurable P {e | ¬RG e}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : P N = 0 := by rw [measure_toMeasurable]; exact hP
  let v : ℝ → PlaneRay → ℝ := fun t e => if e ∈ N then 0 else u t e
  have hv : ∀ e, Continuous (v · e) := fun e => by
    by_cases he : e ∈ N
    · simp only [v,ite_eq_left he]; exact continuous_const
    · simp only [v,ite_eq_right he]; exact hc e (by_contra fun h => he (subset_toMeasurable _ _ h))
  refine (aem_at hv (fun t => measurable_const.ite hN (hm t)) hT).congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with e he
  exact ite_eq_right he

/-! ### The last visit -/

/-- The last visit. -/
def lst (e : PlaneRay) (R : ℝ) : ℝ := sSup {t : ℝ | ‖e.η t‖ = R}

theorem norm_top (h : RG e) : Tendsto (fun t => ‖e.η t‖) atTop atTop := tendsto_norm_cobounded_atTop.comp h.trans

theorem first_least (h : RG e) (hR : 0 < R) : IsLeast {t : ℝ | ‖e.η t‖ = R} (e.firstRadius R) := by
  obtain ⟨-,-,h3,h4⟩ := N75_0Fin.timeStep e h.gen h.trans R hR
  exact ⟨h3,fun t ht => not_lt.1 fun hl => (h4 t hl).ne ht⟩

theorem lst_great (h : RG e) (hR : 0 < R) : IsGreatest {t : ℝ | ‖e.η t‖ = R} (lst e R) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((norm_top h).eventually_gt_atTop R)
  have hb : BddAbove {t : ℝ | ‖e.η t‖ = R} := ⟨M,fun t ht => not_lt.1 fun hl => (hM t hl.le).ne' ht⟩
  have hc : IsClosed {t : ℝ | ‖e.η t‖ = R} := isClosed_eq h.cont.norm continuous_const
  exact ⟨hc.csSup_mem ⟨_,(first_least h hR).1⟩ hb,fun t ht => le_csSup hb ht⟩

theorem lst_lt (h : RG e) (hR : 0 < R) {t : ℝ} (ht : lst e R < t) : R < ‖e.η t‖ := by
  by_contra! hn
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((norm_top h).eventually_gt_atTop R)
  obtain ⟨s,hs,h1⟩ := intermediate_value_Icc (le_max_left t M) h.cont.norm.continuousOn ⟨hn,(hM _ (le_max_right t M)).le⟩
  exact absurd ((lst_great h hR).2 h1) (not_le.2 (ht.trans_le hs.1))

/-- The least modulus from time `t` on. -/
def bot (t : ℝ) (e : PlaneRay) : ℝ≥0∞ := ⨅ u : {u : ℚ // 0 ≤ u}, ENNReal.ofReal ‖e.η (t+(u : ℚ))‖

theorem bot_meas (t : ℝ) : Measurable (bot t) := by
  refine Measurable.iInf fun u => ENNReal.measurable_ofReal.comp ?_
  exact ((measurable_pi_apply _).comp measurable_planeη).norm

theorem le_lst (h : RG e) (hR : 0 < R) (t : ℝ) : t ≤ lst e R ↔ bot t e ≤ ENNReal.ofReal R := by
  constructor
  · intro ht
    refine le_of_forall_gt fun c hc => ?_
    have hf : Continuous fun x : ℝ => ENNReal.ofReal ‖e.η (t+x)‖ := ENNReal.continuous_ofReal.comp (h.cont.comp (continuous_const.add continuous_id)).norm
    have h1 : ENNReal.ofReal ‖e.η (t+(lst e R-t))‖ < c := by
      rw [add_sub_cancel,show ‖e.η (lst e R)‖ = R from (lst_great h hR).1]; exact hc
    obtain ⟨a,b,hab,h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hf.continuousAt.eventually (gt_mem_nhds h1))
    obtain ⟨u,hu1,hu2⟩ := exists_rat_btwn hab.2
    have hu0 : 0 ≤ u := by
      have : (0:ℝ) < u := lt_of_le_of_lt (sub_nonneg.2 ht) hu1
      exact_mod_cast this.le
    exact (iInf_le _ (⟨u,hu0⟩ : {u : ℚ // 0 ≤ u})).trans_lt (h2 ⟨hab.1.trans hu1,hu2⟩)
  · intro hb
    by_contra! hlt
    obtain ⟨M,hM⟩ := eventually_atTop.1 ((norm_top h).eventually_ge_atTop (R+1))
    obtain ⟨s,hs,hm⟩ := (isCompact_Icc (a := t) (b := max t M)).exists_isMinOn ⟨t,le_rfl,le_max_left _ _⟩ h.cont.norm.continuousOn
    have h1 : R < ‖e.η s‖ := lst_lt h hR (hlt.trans_le hs.1)
    have h2 : R < min ‖e.η s‖ (R+1) := lt_min h1 (by linarith)
    have h3 : ENNReal.ofReal (min ‖e.η s‖ (R+1)) ≤ bot t e := le_iInf fun u => ENNReal.ofReal_le_ofReal (by
      have hu : (0:ℝ) ≤ (u : ℚ) := by exact_mod_cast u.2
      rcases le_total (t+(u:ℚ)) (max t M) with h4 | h4
      · exact (min_le_left _ _).trans (hm ⟨by linarith,h4⟩)
      · exact (min_le_right _ _).trans (hM _ ((le_max_right t M).trans h4)))
    exact absurd (h3.trans hb) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (hR.trans h2)).2 h2))

theorem lst_aem {P : Measure PlaneRay} (hP : ∀ᵐ e ∂P, RG e) (hR : 0 < R) : AEMeasurable (fun e => lst e R) P := by
  have h1 : AEMeasurable (fun e => -lst e R) P := by
    refine aem_of_Iic (g := fun t e => (bot (-t) e)⁻¹) (fun t => (bot_meas _).inv) (ENNReal.ofReal R)⁻¹ (hP.mono fun e he t => ?_)
    rw [ENNReal.inv_le_inv,←le_lst he hR]
    exact neg_le
  exact h1.neg.congr (ae_of_all _ fun e => neg_neg (lst e R))

theorem first_aem {P : Measure PlaneRay} (hP : ∀ᵐ e ∂P, RG e) (hR : 0 < R) : AEMeasurable (fun e : PlaneRay => e.firstRadius R) P :=
  aemeasurable_first (b := False) (hP.mono fun _ h => ⟨h.gen,h.trans,h.ne,fun h => h.elim⟩) hR

/-! ### The path -/

theorem lastRadius_path (h : RG e) {κ : ℝ → ℝ} (k : N77_2Fin.Kap e κ) (hR : 0 < R) : e.path.lastRadius R = κ (lst e R) := by
  have g := lst_great h hR
  have hm := k.mem (lst e R)
  refine IsGreatest.csSup_eq ⟨⟨⟨hm.1.le,hm.2.le⟩,?_⟩,?_⟩
  · rw [k.run]; exact N76_7Fin.mem_radius.2 g.1
  · rintro x ⟨hx,hxR⟩
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [k.run0,N76_7Fin.mem_radius,norm_zero] at hxR
      exact hR.ne hxR
    have h1 : x ≠ 1 := by
      rintro rfl
      rw [k.run1] at hxR
      obtain ⟨z,-,hz⟩ := hxR
      exact OnePoint.coe_ne_infty z hz
    obtain ⟨t,rfl⟩ := k.onto x ⟨lt_of_le_of_ne hx.1 h0.symm,lt_of_le_of_ne hx.2 h1⟩
    rw [k.run,N76_7Fin.mem_radius] at hxR
    exact k.mono.monotone (g.2 hxR)

theorem path_proper (h : RG e) : e.path ∈ properCurves := by
  obtain ⟨κ,k⟩ := N77_2Fin.exists_kap h.gen h.trans
  exact N76_7Fin.proper_path k h.ne

/-- **The readout of the path of a ray.** -/
theorem path_readout (h : RG e) (n : ℕ) :
    windingReadout e.path n = ag e (lst e (Real.exp n))-ag e (e.firstRadius (Real.exp (-(n : ℝ)))) := by
  obtain ⟨κ,k⟩ := N77_2Fin.exists_kap h.gen h.trans
  obtain ⟨Θ,hΘ⟩ := exists_argLift (path_proper h)
  have hθ := N76_7Fin.lift_path k hΘ h.ne
  rw [readout_eq (path_proper h) hΘ,ag_eq hθ,ag_eq hθ]
  unfold windingIncrement
  rw [lastRadius_path h k (Real.exp_pos _),N76_7Fin.firstRadius_path h.gen h.trans k (Real.exp_pos _)]
  simp only [Function.comp_apply]
  ring

end IGBlueprint.Lib.N76_8Fin
