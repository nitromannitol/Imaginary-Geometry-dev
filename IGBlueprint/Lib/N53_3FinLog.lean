import IGBlueprint.Lib.N46_2FinGroB
import IGBlueprint.Lib.N53_3FinVan

/-!
# Node 53.3: the growth of the coordinate terms

`ratio_grow`, `deriv_grow`: the logarithms of `F z / z` and of `F'` of a chart of the disk grow at most logarithmically at the circle.
`tw_grow`: so does the coordinate term of `OuterView.read`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Koebe

/-- **A bound of the derivative gives logarithmic growth.** -/
theorem log_grow {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) {A : ℝ} (hA : 0 ≤ A) (h : ∀ z ∈ D, 1 / 2 ≤ ‖z‖ → ‖deriv g z‖ ≤ A / (1 - ‖z‖)) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ D, ‖g z‖ ≤ C * (1 - Real.log (1 - ‖z‖)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn (hg.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by norm_num)))
  refine ⟨M + A, by positivity, fun z hz => ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hl : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [norm_nonneg z])
  rcases le_or_gt ‖z‖ (1 / 2) with h1 | h1
  · have := hM z (mem_closedBall_zero_iff.2 h1)
    nlinarith
  have hz0 : 0 < ‖z‖ := by linarith
  set e : ℂ := z / ‖z‖ with he
  have hen : ‖e‖ = 1 := by rw [he, norm_div, Complex.norm_real, norm_norm, div_self hz0.ne']
  have hte : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * e‖ = t := fun t ht => by rw [norm_mul, hen, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
  have hd : ∀ t ∈ Icc (1 / 2 : ℝ) ‖z‖, HasDerivAt (fun t : ℝ => g (t * e)) (deriv g (t * e) * e) t := fun t ht => by
    have hm : (t : ℂ) * e ∈ D := mem_ball_zero_iff.2 (by rw [hte t (by linarith [ht.1])]; linarith [ht.2])
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * e) e t := by simpa using (hasDerivAt_id t).ofReal_comp.mul_const e
    exact ((hg.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt).comp t h2
  have hB : ∀ t : ℝ, t < 1 → HasDerivAt (fun t => M - A * (Real.log (1 - t) - Real.log (1 / 2))) (A / (1 - t)) t := fun t ht => by
    have h4 : 1 - t ≠ 0 := by linarith
    have h5 := (((((hasDerivAt_id t).const_sub 1).log h4).sub_const (Real.log (1 / 2))).const_mul A).const_sub M
    exact h5.congr_deriv (show -(A * (-1 / (1 - t))) = _ by ring)
  have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 1 / 2) (b := ‖z‖) (f := fun t : ℝ => g (t * e)) (f' := fun t : ℝ => deriv g (t * e) * e)
    (B := fun t => M - A * (Real.log (1 - t) - Real.log (1 / 2))) (B' := fun t => A / (1 - t))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by
      have := hM (((1 / 2 : ℝ) : ℂ) * e) (mem_closedBall_zero_iff.2 (hte _ (by norm_num)).le)
      norm_num at this ⊢
      exact this)
    (fun t ht => (hB t (by linarith [ht.2])).continuousAt.continuousWithinAt) (fun t ht => (hB t (by linarith [ht.2])).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul, hen, mul_one]
      have h5 := hte t (by linarith [ht.1])
      have := h (t * e) (mem_ball_zero_iff.2 (by rw [h5]; linarith [ht.2])) (by rw [h5]; exact ht.1)
      rwa [h5] at this)
    (right_mem_Icc.2 h1.le)
  have h6 : ((‖z‖ : ℝ) : ℂ) * e = z := by
    have h9 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz0.ne'
    rw [he, mul_div_cancel₀ _ h9]
  simp only [h6] at h3
  have h7 : Real.log (1 / 2) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  nlinarith

section Chart
variable {U : Window} {s : ℝ} {F : SphereMap}

/-- The two logarithms are holomorphic. -/
theorem logs_diff (h : normalizedDisk U s F) :
    DifferentiableOn ℂ (logRatio D (localCoord F) (-s)) D ∧ DifferentiableOn ℂ (logDeriv D (localCoord F) (-s)) D := by
  obtain ⟨hd, hb⟩ := N46_3Fin.chart_conf h
  have h00 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hF0 : localCoord F 0 = 0 := congrArg value h.2.1
  have hne : ∀ w ∈ D, deriv (localCoord F) w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hb.injOn hw
  have h0 : deriv (localCoord F) 0 = Complex.exp ((-s : ℝ) : ℂ) := h.2.2.trans (Complex.ofReal_exp _)
  have hq : DifferentiableOn ℂ (fun z => if z = 0 then deriv (localCoord F) 0 else localCoord F z / z) D := by
    have h1 : DifferentiableOn ℂ (dslope (localCoord F) 0) D := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hd
    refine h1.congr fun z _ => ?_
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz, dslope_same]
    · rw [ite_eq_right hz, dslope_of_ne _ hz, slope_def_field, hF0, sub_zero, sub_zero]
  exact ⟨(N21_1Pair.logAt_disk_spec (v := ((-s : ℝ) : ℂ)) hq (fun w _ => by
    by_cases hz : w = 0
    · simp only [hz, ite_eq_left]; exact hne 0 h00
    · simp only [hz, ite_eq_right, not_false_eq_true]
      exact div_ne_zero (fun e => hz (hb.injOn ‹_› h00 (e.trans hF0.symm))) hz) (by rw [ite_eq_left rfl]; exact h0)).1,
    (N21_1Pair.logAt_disk_spec (hd.deriv isOpen_ball) hne h0).1⟩

theorem deriv_grow (h : normalizedDisk U s F) : ∃ C, 0 ≤ C ∧ ∀ z ∈ D, ‖logDeriv D (localCoord F) (-s) z‖ ≤ C * (1 - Real.log (1 - ‖z‖)) := by
  obtain ⟨hd, hb⟩ := N46_3Fin.chart_conf h
  have hne : ∀ w ∈ D, deriv (localCoord F) w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hb.injOn hw
  have h0 : deriv (localCoord F) 0 = Complex.exp ((-s : ℝ) : ℂ) := h.2.2.trans (Complex.ofReal_exp _)
  obtain ⟨h1, -, h2⟩ := N21_1Pair.logAt_disk_spec (hd.deriv isOpen_ball) hne h0
  refine log_grow h1 (A := koebeDistExp) koebeDistExp_pos.le fun z hz _ => ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hsub : ball z (1 - ‖z‖) ⊆ D := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have h3 := mul_norm_deriv2_le (hd.mono hsub) (hb.injOn.mono hsub) (by linarith)
  have h4 : HasDerivAt (deriv (localCoord F)) (Complex.exp (logDeriv D (localCoord F) (-s) z) * deriv (logDeriv D (localCoord F) (-s)) z) z := by
    refine (((h1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).cexp).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (h2 w hw).symm
  rw [h4.deriv, norm_mul, show Complex.exp (logDeriv D (localCoord F) (-s) z) = deriv (localCoord F) z from h2 z hz] at h3
  rw [le_div_iff₀ (by linarith)]
  have h5 := norm_pos_iff.2 (hne z hz)
  nlinarith

theorem ratio_grow (h : normalizedDisk U s F) : ∃ C, 0 ≤ C ∧ ∀ z ∈ D, ‖logRatio D (localCoord F) (-s) z‖ ≤ C * (1 - Real.log (1 - ‖z‖)) := by
  obtain ⟨hd, hb⟩ := N46_3Fin.chart_conf h
  have h00 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hF0 : localCoord F 0 = 0 := congrArg value h.2.1
  have hne : ∀ w ∈ D, deriv (localCoord F) w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hb.injOn hw
  have h0 : deriv (localCoord F) 0 = Complex.exp ((-s : ℝ) : ℂ) := h.2.2.trans (Complex.ofReal_exp _)
  have hq : DifferentiableOn ℂ (fun z => if z = 0 then deriv (localCoord F) 0 else localCoord F z / z) D := by
    have h1 : DifferentiableOn ℂ (dslope (localCoord F) 0) D := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hd
    refine h1.congr fun z _ => ?_
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz, dslope_same]
    · rw [ite_eq_right hz, dslope_of_ne _ hz, slope_def_field, hF0, sub_zero, sub_zero]
  obtain ⟨h1, -, h2⟩ := N21_1Pair.logAt_disk_spec (v := ((-s : ℝ) : ℂ)) hq (fun w _ => by
    by_cases hz : w = 0
    · simp only [hz, ite_eq_left]; exact hne 0 h00
    · simp only [hz, ite_eq_right, not_false_eq_true]
      exact div_ne_zero (fun e => hz (hb.injOn ‹_› h00 (e.trans hF0.symm))) hz) (by rw [ite_eq_left rfl]; exact h0)
  have hc := koebeCovConst_pos
  refine log_grow h1 (A := koebeCovConst⁻¹ + 2) (by positivity) fun z hz hzh => ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hzh
  have hsub : ball z (1 - ‖z‖) ⊆ D := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hFz : localCoord F z ≠ 0 := fun e => hz0 (hb.injOn hz h00 (e.trans hF0.symm))
  have h3 := koebeCovConst_mul_le_infDist (by linarith) (hd.mono hsub) (hb.injOn.mono hsub)
  have h4 : infDist (localCoord F z) (localCoord F '' ball z (1 - ‖z‖))ᶜ ≤ ‖localCoord F z‖ := by
    have h5 : (0 : ℂ) ∈ (localCoord F '' ball z (1 - ‖z‖))ᶜ := by
      rintro ⟨w, hw, e⟩
      obtain rfl : w = 0 := hb.injOn (hsub hw) h00 (e.trans hF0.symm)
      rw [mem_ball, dist_zero_left] at hw
      linarith
    exact (infDist_le_dist_of_mem h5).trans_eq (dist_zero_right _)
  have h5 : deriv (logRatio D (localCoord F) (-s)) z = deriv (localCoord F) z / localCoord F z - 1 / z := by
    have h6 : HasDerivAt (fun w => localCoord F w / w) (Complex.exp (logRatio D (localCoord F) (-s) z) * deriv (logRatio D (localCoord F) (-s)) z) z := by
      refine (((h1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).cexp).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds hz0] with w hw hw0
      exact ((h2 w hw).trans (ite_eq_right hw0)).symm
    have h7 := ((hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).div (hasDerivAt_id z) hz0
    have h8 := h6.unique h7
    rw [show Complex.exp (logRatio D (localCoord F) (-s) z) = localCoord F z / z from (h2 z hz).trans (ite_eq_right hz0)] at h8
    simp only [id_eq] at h8
    field_simp at h8 ⊢
    linear_combination h8
  have h9 : 0 < ‖localCoord F z‖ := norm_pos_iff.2 hFz
  have h10 : 0 < 1 - ‖z‖ := by linarith
  have h11 : ‖deriv (localCoord F) z‖ / ‖localCoord F z‖ ≤ koebeCovConst⁻¹ / (1 - ‖z‖) := by
    rw [div_le_div_iff₀ h9 h10, inv_mul_eq_div, le_div_iff₀ hc]
    linarith [h3.trans h4]
  have h12 : 1 / ‖z‖ ≤ 2 / (1 - ‖z‖) := by
    rw [div_le_div_iff₀ (by linarith) h10]; linarith
  rw [h5]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_one, add_div]
  exact add_le_add h11 h12

end Chart

variable {U : Window} {o : OuterView} {p : Seed}

/-- **The growth of the coordinate term.** -/
theorem tw_grow (h : normalizedDisk U o.time o.f) : ∃ C, 0 ≤ C ∧ ∀ z ∈ D, |tw o p z| ≤ C * (1 - Real.log (1 - ‖z‖)) := by
  obtain ⟨C, hC, h1⟩ := ratio_grow h
  obtain ⟨C', hC', h2⟩ := deriv_grow h
  refine ⟨|p.A| * C + |p.b| * C + |p.σ| * C', by positivity, fun z hz => ?_⟩
  have a1 := h1 z hz
  have a2 := h2 z hz
  unfold tw
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc]
  gcongr
  · exact (Complex.abs_im_le_norm _).trans a1
  · exact (Complex.abs_re_le_norm _).trans a1
  · exact (Complex.abs_im_le_norm _).trans a2

/-- **The growth of the harmonic function of the marks.** It is bounded. -/
theorem mean_bdd (q : Seed) : ∃ C, 0 ≤ C ∧ ∀ z ∈ D, |o.mean q z| ≤ C := by
  let a := CircleWord.reciprocal o.w o.v q.ρ
  refine ⟨|q.C + q.P| + |(a.w + (∑ i, a.ρ i * a.v i) / 2) / √q.q| + |2 / √q.q| * π + ∑ i, |a.ρ i / √q.q| * π, by positivity, fun z _ => ?_⟩
  show |a.harmonic q.q (q.C + q.P) z| ≤ _
  unfold CircleWord.harmonic
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) ?_)) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  · rw [abs_mul]; gcongr; exact Complex.abs_arg_le_pi _
  · rw [abs_mul]; gcongr; exact Complex.abs_arg_le_pi _

end IGBlueprint.Lib.N53_3Fin
