import IGBlueprint.Lib.PrintedIV1_10Ac
import IGBlueprint.Lib.N26_3_RingCapacity
import IGBlueprint.Lib.N26_3_SphereCross

/-!
# Passing to a bounded domain: the two deterministic facts

`barrier_infty`: if the complement component of infinity is not a single point, then a compact
connected set through `x` of bounded capacity stays in a bounded disk.

`capacity_cut`: for `V` a union of components of a part of `U` which contains the support of a
cutoff `χ`, the capacity in `V` of a set on whose neighbourhood `χ = 1` is bounded in terms of its
capacity in `U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.PrintedIV1_10
open IGBlueprint IGBlueprint.Lib

/-- Near infinity, sets joined to a fixed point have large capacity. -/
theorem barrier_infty {U : Window}
    (hb : ∀ A, IsComp (onSphere U)ᶜ A → pole ∈ A → A.Nontrivial) {x : ℂ} (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ points U → IsPreconnected K → x ∈ K →
      capacity U K < M → K ⊆ ball 0 R := by
  have hcont : Continuous pt := OnePoint.continuous_coe
  have hinj : Function.Injective pt := OnePoint.coe_injective
  set A := connectedComponentIn (onSphere U)ᶜ pole with hA
  have hpC : pole ∈ (onSphere U)ᶜ := fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
  have hpA : pole ∈ A := mem_connectedComponentIn hpC
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  have hAsub : A ⊆ (onSphere U)ᶜ := connectedComponentIn_subset _ _
  obtain ⟨q, hqA, hqp⟩ := (hb A ⟨pole, hpC, rfl⟩ hpA).exists_ne pole
  obtain ⟨y, hy⟩ : ∃ y, pt y = q := OnePoint.ne_infty_iff_exists.1
    (show q ≠ (OnePoint.infty : Sph) from hqp)
  set E := Real.exp (max M 0 * (2 * Real.pi)^2 + 1) with hE
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 (by positivity)
  have hE0 : 0 < E := zero_lt_one.trans hE1
  have hlog : M ≤ Real.log E / (2 * Real.pi)^2 := by
    rw [hE, Real.log_exp, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg (2 * Real.pi))
    linarith
  have hbdry : ∀ w : ℂ, pt w ∈ A → w ∉ points U := fun w hw h => hAsub hw ⟨w, h, rfl⟩
  set a := max ‖x‖ ‖y‖ + 1 with ha
  have ha0 : 0 < a := by
    have := (norm_nonneg x).trans (le_max_left ‖x‖ ‖y‖)
    linarith
  have hab : a < a * E := lt_mul_of_one_lt_right ha0 hE1
  have hxa : ‖x‖ < a := by linarith [le_max_left ‖x‖ ‖y‖]
  have hya : ‖y‖ < a := by linarith [le_max_right ‖x‖ ‖y‖]
  have hpole : ∀ r : ℝ, pole ∉ pt '' Metric.closedBall (0 : ℂ) r := fun r ⟨w, _, hw⟩ =>
    OnePoint.coe_ne_infty w hw
  refine ⟨a * E + 1, by positivity, fun K hKc hKU hKp hxK hcap s hsK => ?_⟩
  by_contra hs
  have hsV : pt s ∉ pt '' Metric.closedBall (0 : ℂ) (a * E) := by
    rintro ⟨v, hv, hvs⟩
    rw [hinj hvs, mem_closedBall_zero_iff] at hv
    exact hs (mem_ball_zero_iff.2 (by linarith))
  have h0 : ∀ r ∈ Ioo a (a * E), ∃ w ∈ Metric.sphere (0 : ℂ) r, w ∉ points U := by
    intro r hr
    obtain ⟨w, hw, hwA⟩ := N26_3.sphere_cross hAc (z := 0) (r := r)
      ⟨q, hqA, y, mem_ball_zero_iff.2 (hya.trans hr.1), hy⟩ ⟨pole, hpA, hpole r⟩
    exact ⟨w, hw, hbdry w hwA⟩
  have h1 : ∀ r ∈ Ioo a (a * E), ∃ w ∈ Metric.sphere (0 : ℂ) r, w ∈ K := by
    intro r hr
    obtain ⟨w, hw, v, hv, hvw⟩ := N26_3.sphere_cross (hKp.image pt hcont.continuousOn) (z := 0) (r := r)
      ⟨pt x, ⟨x, hxK, rfl⟩, x, mem_ball_zero_iff.2 (hxa.trans hr.1), rfl⟩
      ⟨pt s, ⟨s, hsK, rfl⟩, fun h => hsV (image_mono (Metric.closedBall_subset_closedBall hr.2.le) h)⟩
    exact ⟨w, hw, hinj hvw ▸ hv⟩
  have h := N26_3.ring_capacity hKc hKU ha0 hab h0 h1
  rw [mul_div_cancel_left₀ E ha0.ne'] at h
  exact absurd (hlog.trans h) (not_le.2 hcap)

/-- The capacity in the smaller domain is bounded in terms of the capacity in the larger one. -/
theorem capacity_cut {U V : Window} {Y : Set ℂ} (hVY : points V ⊆ points U ∩ Y)
    (hclo : IsOpen ((points U ∩ Y) \ points V)) {χ : ℂ → ℝ} (hχ : smooth χ)
    (hχc : HasCompactSupport χ) (hχ1 : ∀ z, |χ z| ≤ 1) (hχY : tsupport χ ⊆ Y) :
    ∃ C : ℝ, ∀ K N : Set ℂ, IsCompact K → K ⊆ points V → IsOpen N → K ⊆ N → EqOn χ 1 N →
      capacity V K ≤ π ^ 2 / 2 * capacity U K + C := by
  have hVU : points V ⊆ points U := hVY.trans inter_subset_left
  have hdχ : Continuous fun z => ‖fderiv ℝ χ z‖ ^ 2 :=
    (hχ.continuous_fderiv (by simp)).norm.pow 2
  have hiχ : Integrable fun z => ‖fderiv ℝ χ z‖ ^ 2 := by
    refine hdχ.integrable_of_hasCompactSupport ?_
    exact (hχc.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  set I := ∫ z, ‖fderiv ℝ χ z‖ ^ 2 with hI
  refine ⟨(2 * π)⁻¹ * (2 * I), fun K N hKc hKV hN hKN hN1 => ?_⟩
  obtain ⟨g₀, hg₀⟩ := N26_1Fin.exists_plateau hKc (hKV.trans hVU)
  have key : ∀ g, plateau K U g 1 →
      capacity V K ≤ π ^ 2 / 2 * energy (points U) g + (2 * π)⁻¹ * (2 * I) := by
    intro g hg
    obtain ⟨g1, g2, g3, W, g4, g5, g6⟩ := hg
    set s : ℂ → ℝ := fun z => Real.sin (π / 2 * g z) with hs
    have hss : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s :=
      Real.contDiff_sin.comp (contDiff_const.mul g1)
    set F : ℂ → ℝ := fun z => χ z * s z with hF
    have hFs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := hχ.mul hss
    have hsg : tsupport s ⊆ tsupport g := closure_mono fun z hz h0 => hz (by
      show Real.sin (π / 2 * g z) = 0
      rw [h0, mul_zero, Real.sin_zero])
    have hFg : tsupport F ⊆ tsupport g := (tsupport_mul_subset_right (f := χ) (g := s)).trans hsg
    have hFχ : tsupport F ⊆ tsupport χ := tsupport_mul_subset_left
    have hF0 : F ∈ QuantumZipper.zeroSpace (points U ∩ Y) :=
      ⟨hFs, g2.of_isClosed_subset (isClosed_tsupport _) hFg,
        fun z hz => ⟨g3 (hFg hz), hχY (hFχ hz)⟩⟩
    have hGV := (indicator_mem_zeroSpace V.isOpen hclo hF0).1
    set G := (points V).indicator F with hG
    have hGp : plateau K V G 1 := by
      refine ⟨hGV.1, hGV.2.1, hGV.2.2.trans inter_subset_right, W ∩ N ∩ points V,
        (g4.inter hN).inter V.isOpen, fun z hz => ⟨⟨g5 hz, hKN hz⟩, hKV hz⟩, fun z hz => ?_⟩
      rw [hG, indicator_of_mem hz.2]
      show χ z * Real.sin (π / 2 * g z) = 1
      rw [hN1 hz.1.2, g6 hz.1.1]
      simp
    refine (csInf_le (s := {c | ∃ g, plateau K V g 1 ∧ c = energy (points V) g}) ⟨0, ?_⟩
      ⟨G, hGp, rfl⟩).trans ?_
    · rintro c ⟨f, -, rfl⟩
      exact N39_1.energy_nonneg _ _
    have hdg : Continuous fun z => ‖fderiv ℝ g z‖ ^ 2 :=
      (g1.continuous_fderiv (by simp)).norm.pow 2
    have hig : Integrable fun z => ‖fderiv ℝ g z‖ ^ 2 := by
      refine hdg.integrable_of_hasCompactSupport ?_
      exact (g2.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    have hdF : Continuous fun z => ‖fderiv ℝ F z‖ ^ 2 :=
      (hFs.continuous_fderiv (by simp)).norm.pow 2
    have hbd : ∀ z, ‖fderiv ℝ F z‖ ^ 2 ≤
        π ^ 2 / 2 * ‖fderiv ℝ g z‖ ^ 2 + 2 * ‖fderiv ℝ χ z‖ ^ 2 := by
      intro z
      have hdg1 : DifferentiableAt ℝ g z := (g1.differentiable (by simp)) z
      have hdχ1 : DifferentiableAt ℝ χ z := (hχ.differentiable (by simp)) z
      have hsd : HasFDerivAt s ((Real.cos (π / 2 * g z)) • ((π / 2) • fderiv ℝ g z)) z :=
        (hdg1.hasFDerivAt.const_mul (π / 2)).sin
      have hFd : fderiv ℝ F z = χ z • ((Real.cos (π / 2 * g z)) • ((π / 2) • fderiv ℝ g z))
          + s z • fderiv ℝ χ z := (hdχ1.hasFDerivAt.mul hsd).fderiv
      have hn : ‖fderiv ℝ F z‖ ≤ π / 2 * ‖fderiv ℝ g z‖ + ‖fderiv ℝ χ z‖ := by
        rw [hFd]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ π / 2)]
          have h1 := mul_le_mul (hχ1 z) (Real.abs_cos_le_one (π / 2 * g z)) (abs_nonneg _)
            zero_le_one
          rw [mul_one] at h1
          rw [← mul_assoc]
          exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (one_mul _).le
        · rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)).trans
            (one_mul _).le
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (π / 2 * ‖fderiv ℝ g z‖ - ‖fderiv ℝ χ z‖)]
    have hiF : Integrable fun z => ‖fderiv ℝ F z‖ ^ 2 := by
      refine ((hig.const_mul (π ^ 2 / 2)).add (hiχ.const_mul 2)).mono' hdF.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbd z
    have eG : ∫ z in points V, ‖fderiv ℝ G z‖ ^ 2 = ∫ z in points V, ‖fderiv ℝ F z‖ ^ 2 := by
      refine setIntegral_congr_fun V.isOpen.measurableSet fun z hz => ?_
      have e : G =ᶠ[𝓝 z] F := by
        filter_upwards [V.isOpen.mem_nhds hz] with w hw using indicator_of_mem hw F
      show ‖fderiv ℝ G z‖ ^ 2 = ‖fderiv ℝ F z‖ ^ 2
      rw [e.fderiv_eq]
    have eg : ∫ z in points U, ‖fderiv ℝ g z‖ ^ 2 = ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have h1 : fderiv ℝ g z = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hz (g3 (tsupport_fderiv_subset ℝ h))
      rw [h1, norm_zero]; ring
    have h3 : ∫ z in points V, ‖fderiv ℝ F z‖ ^ 2 ≤
        π ^ 2 / 2 * (∫ z, ‖fderiv ℝ g z‖ ^ 2) + 2 * I := by
      refine (setIntegral_le_integral hiF (Eventually.of_forall fun z => sq_nonneg _)).trans ?_
      refine (integral_mono hiF ((hig.const_mul (π ^ 2 / 2)).add (hiχ.const_mul 2)) hbd).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_add (hig.const_mul _) (hiχ.const_mul _), integral_const_mul, integral_const_mul]
    rw [N39_1.energy_eq, N39_1.energy_eq, eG, eg]
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ (2 * π)⁻¹ by positivity)
    refine h4.trans_eq ?_
    ring
  have hne : {c | ∃ g, plateau K U g 1 ∧ c = energy (points U) g}.Nonempty := ⟨_, g₀, hg₀, rfl⟩
  have hπ : (0:ℝ) < π ^ 2 / 2 := by positivity
  have h5 : (capacity V K - (2 * π)⁻¹ * (2 * I)) / (π ^ 2 / 2) ≤ capacity U K := by
    refine le_csInf hne ?_
    rintro c ⟨g, hg, rfl⟩
    rw [div_le_iff₀ hπ]
    have := key g hg
    nlinarith
  rw [div_le_iff₀ hπ] at h5
  nlinarith

end IGBlueprint.Lib.PrintedIV1_10
