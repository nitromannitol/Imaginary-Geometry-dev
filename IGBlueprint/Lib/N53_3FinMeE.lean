import IGBlueprint.Lib.N53_3FinMeD

/-!
# Node 53.3, `MeasStep`: the chart on the closed disk and the impressions are read

`imp_lim`: an impression is a limit of points of the packed plane which are read from inside. `read_map`, `read_bdry`, `read_imp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N29_5Fin (pk tendsto_pk_right continuous_pk)
open IGBlueprint.Lib.N45_1Fin (Chart lift lg cis_eq)
open IGBlueprint.Lib.N53_2Fin (imp exp_D cis_cl)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i : ℕ} {o : WPField p.r → OuterView} {U : Window} {f : SphereMap} {s : ℝ}

/-- Points above the real point `x`. -/
def up1 (x : ℝ) (n : ℕ) : ℂ := x + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I

theorem up1_H (x : ℝ) (n : ℕ) : up1 x n ∈ H := by
  show 0 < (up1 x n).im
  have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h2 : (up1 x n).im = 1 / ((n : ℝ) + 1) := by
    unfold up1
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  rw [h2]; exact h1

theorem up1_lim (x : ℝ) : Tendsto (up1 x) atTop (𝓝 (x : ℂ)) := by
  have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
  have h2 := h1.const_add (x : ℂ)
  rwa [Complex.ofReal_zero, zero_mul, add_zero] at h2

theorem ins_ne (h : Chart U s f) {ζ : ℂ} (hζ : ζ ∈ H) : f (pt (Complex.exp (Complex.I * ζ))) ≠ pole := by
  rw [(N34_5Fin.chart_val h.norm (exp_D hζ)).2]; exact OnePoint.coe_ne_infty _

/-- **The impression as a limit from inside.** -/
theorem imp_lim (h : Chart U s f) (x : ℝ) : Tendsto (fun n => pt (pk (lift f s (up1 x n)))) atTop (𝓝 (imp f s x)) := by
  have hu := up1_lim x
  have hup : ∀ n, 0 ≤ (up1 x n).im := fun n => le_of_lt (up1_H x n)
  have hc : Tendsto (fun n => f (pt (Complex.exp (Complex.I * up1 x n)))) atTop (𝓝 (f (cpt x))) := by
    have h1 : ContinuousOn (fun ζ : ℂ => f (pt (Complex.exp (Complex.I * ζ)))) {ζ | 0 ≤ ζ.im} :=
      h.cont.comp (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn fun ζ hζ => N45_1Fin.pt_mem_cl (N45_1Fin.exp_cl hζ)
    have h2 := (h1 x (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall hup⟩)
    simp only [cis_eq] at h2
    exact h2
  by_cases hx : f (cpt x) = pole
  · have h0 : imp f s x = pt 1 := ite_eq_left hx
    rw [h0]
    refine (OnePoint.continuous_coe.tendsto _).comp (tendsto_pk_right ?_)
    rw [hx] at hc
    have h2 : Tendsto (fun n => pt (Complex.exp (lift f s (up1 x n)))) atTop (𝓝 pole) :=
      hc.congr fun n => (h.lift_exp (hup n) (ins_ne h (up1_H x n))).symm
    have h3 : Tendsto (fun n => ‖Complex.exp (lift f s (up1 x n))‖) atTop atTop :=
      tendsto_norm_cocompact_atTop.comp (by
        rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]; exact tendsto_comap_iff.2 h2)
    refine (Real.tendsto_log_atTop.comp h3).congr fun n => ?_
    show Real.log ‖Complex.exp _‖ = _
    rw [Complex.norm_exp, Real.log_exp]
  · have h0 : imp f s x = pt (pk (lift f s x)) := ite_eq_right hx
    rw [h0]
    refine ((OnePoint.continuous_coe.comp continuous_pk).tendsto _).comp ?_
    exact (h.lift_cont x ⟨by simp, by rw [cis_eq]; exact hx⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun n => ⟨hup n, ins_ne h (up1_H x n)⟩⟩)

/-- A valid view is a chart of the target. -/
theorem view_chart (E : Env K G p z) (ho : IsView K G p z i o) : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i,
    Chart ((lowVisits K G p z).target h i) (o h).time (o h).f := by
  filter_upwards [cut_ae E i, ho] with h h1 h2
  rw [← h1.2.2]; exact ⟨h2.2.2.1, h2.2.2.2.1⟩

/-- **The impressions are read.** -/
theorem read_imp (E : Env K G p z) (ho : IsView K G p z i o) (x : ℝ) : Recovers ((lowVisits K G p z).event (wpField p.r) i)
    (record' (lowVisits K G p z) i) fun h => imp (o h).f (o h).time x := by
  have : PolishSpace Sph := inferInstance
  refine rec_lim (G := fun n h => pt (pk (lift (o h).f (o h).time (up1 x n)))) (fun n => ?_) ((view_chart E ho).mono fun h hc => imp_lim hc x)
  obtain ⟨H, hH, h1⟩ := N46_3Fin.exists_reads (Complex.exp (Complex.I * up1 x n)) (exp_D (up1_H x n))
  have h2 : Measurable fun U : Window => pt (pk (Complex.I * up1 x n + (H U).2.2.1)) :=
    (OnePoint.continuous_coe.comp continuous_pk).measurable.comp (measurable_const.add (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hH))))
  refine Recovers.cg (Recovers.mp (read_tg E i) h2) ?_
  filter_upwards [view_chart E ho] with h hc
  rw [h1 _ _ _ hc.norm, N53_2Fin.lift_eq hc (up1_H x n)]
  rfl

/-- The time. -/
theorem read_time (E : Env K G p z) (ho : IsView K G p z i o) : Recovers ((lowVisits K G p z).event (wpField p.r) i)
    (record' (lowVisits K G p z) i) fun h => (o h).time := by
  obtain ⟨H, hH, h1⟩ := N46_3Fin.exists_reads 0 (mem_ball_self one_pos)
  refine Recovers.cg (Recovers.mp (read_tg E i) (measurable_fst.comp hH)) ?_
  filter_upwards [view_chart E ho] with h hc
  show (H _).1 = _
  rw [h1 _ _ _ hc.norm]

/-- The factors of the radial limit. -/
def rad (n : ℕ) : ℂ := ((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ)

theorem rad_D {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) : rad n * w ∈ D := by
  have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  show rad n * w ∈ ball 0 1
  rw [mem_ball_zero_iff, norm_mul, rad, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg w]

theorem rad_lim (w : ℂ) : Tendsto (fun n => rad n * w) atTop (𝓝 w) := by
  have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 - 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub 1
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const w
  rwa [sub_zero, Complex.ofReal_one, one_mul] at h2

/-- **The chart on the closed disk is read**, at all points at once. -/
theorem read_map (E : Env K G p z) (ho : IsView K G p z i o) : Recovers ((lowVisits K G p z).event (wpField p.r) i)
    (record' (lowVisits K G p z) i) fun h => fun x : Sph => if x ∈ closure disc then (o h).f x else pole := by
  have : PolishSpace Sph := inferInstance
  obtain ⟨H, hH, h1⟩ := N46_3Fin.exists_chart
  let F : Window → Sph → Sph := fun U x => if x ∈ closure disc then limUnder atTop fun n => pt (H U (rad n * value x)) else pole
  have hF : Measurable F := measurable_pi_iff.2 fun x => by
    by_cases hx : x ∈ closure disc
    · simp only [F, hx, ite_eq_left]
      exact (StronglyMeasurable.limUnder (l := atTop) fun n =>
        (OnePoint.continuous_coe.measurable.comp ((measurable_pi_apply (rad n * value x)).comp hH)).stronglyMeasurable).measurable
    · simp only [F, hx, ite_eq_right, not_false_eq_true]; exact measurable_const
  refine Recovers.cg (Recovers.mp (read_tg E i) hF) ?_
  filter_upwards [view_chart E ho] with h hc
  funext x
  by_cases hx : x ∈ closure disc
  · simp only [F, hx, ite_eq_left]
    obtain ⟨w, hw, rfl⟩ : ∃ w : ℂ, ‖w‖ ≤ 1 ∧ x = pt w := by
      have h3 : closure disc ⊆ pt '' closedBall 0 1 :=
        closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall 0 1).image OnePoint.continuous_coe).isClosed
      obtain ⟨w, hw, rfl⟩ := h3 hx
      exact ⟨w, mem_closedBall_zero_iff.1 hw, rfl⟩
    refine Tendsto.limUnder_eq ?_
    have h2 : Tendsto (fun n => (o h).f (pt (rad n * w))) atTop (𝓝 ((o h).f (pt w))) :=
      (hc.cont _ hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp (rad_lim w),
        Eventually.of_forall fun n => subset_closure ⟨_, rad_D hw n, rfl⟩⟩)
    refine h2.congr fun n => ?_
    rw [(N34_5Fin.chart_val hc.norm (rad_D hw n)).2]
    exact congrArg pt (h1 _ _ _ hc.norm _ (rad_D hw n)).symm
  · simp only [F, hx, ite_eq_right, not_false_eq_true]

theorem cpt_cl (x : ℝ) : cpt x ∈ closure disc := N45_1Fin.pt_mem_cl (cis_cl x)

/-- The values on the circle. -/
theorem read_bdry (E : Env K G p z) (ho : IsView K G p z i o) (x : ℝ) : Recovers ((lowVisits K G p z).event (wpField p.r) i)
    (record' (lowVisits K G p z) i) fun h => (o h).f (cpt x) :=
  Recovers.cg (Recovers.mp (read_map E ho) (measurable_pi_apply (cpt x))) (ae_of_all _ fun _ => ite_eq_left (cpt_cl x))

end IGBlueprint.Lib.N53_3Fin.Me
