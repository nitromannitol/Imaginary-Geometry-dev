import Mathlib
import IGBlueprint.Lib.N79_1RingUnique

/-! # Sewing a sphere: the kernel and the compactness of its operator

The boundary values `f` of the outer chart on the unit circle solve `f - K f = id`, where `K` has
the kernel `(phi'(w)/(phi w - phi z) - 1/(w - z)) dw / (2 pi i)`. The kernel continues
continuously to the diagonal, so `K` is compact on the continuous functions on the circle. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace IGBlueprint.PrintedIV.Sew

/-- `phi'(w)/(phi w - phi z) - 1/(w - z)`, continued to the diagonal. -/
def kernel (phi : ℂ → ℂ) (z w : ℂ) : ℂ :=
  if w = z then deriv (deriv phi) z / (2 * deriv phi z)
  else deriv phi w / (phi w - phi z) - 1 / (w - z)

theorem continuousOn_kernel {phi : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hd : DifferentiableOn ℂ phi U) (hi : InjOn phi U) :
    ContinuousOn (fun p : ℂ × ℂ => kernel phi p.1 p.2) (U ×ˢ U) := by
  have ha := hd.analyticOnNhd hU
  have hc0 : ContinuousOn phi U := ha.continuousOn
  have hc1 : ContinuousOn (deriv phi) U := ha.deriv.continuousOn
  have hc2 : ContinuousOn (deriv (deriv phi)) U := ha.deriv.deriv.continuousOn
  rintro ⟨z0, w0⟩ ⟨hz0, hw0⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hne : w0 = z0
  swap
  · have hfst : ContinuousAt (fun p : ℂ × ℂ => p.1) (z0, w0) := continuousAt_fst
    have hsnd : ContinuousAt (fun p : ℂ × ℂ => p.2) (z0, w0) := continuousAt_snd
    have h0 : ContinuousAt (fun p : ℂ × ℂ => phi p.2 - phi p.1) (z0, w0) :=
      (ContinuousAt.comp (g := phi) (f := fun p : ℂ × ℂ => p.2) (x := (z0, w0))
        (hc0.continuousAt (hU.mem_nhds hw0)) hsnd).sub
      (ContinuousAt.comp (g := phi) (f := fun p : ℂ × ℂ => p.1) (x := (z0, w0))
        (hc0.continuousAt (hU.mem_nhds hz0)) hfst)
    have h1 : ContinuousAt (fun p : ℂ × ℂ => deriv phi p.2) (z0, w0) :=
      ContinuousAt.comp (g := deriv phi) (f := fun p : ℂ × ℂ => p.2) (x := (z0, w0))
        (hc1.continuousAt (hU.mem_nhds hw0)) hsnd
    have h2 : ContinuousAt (fun p : ℂ × ℂ =>
        deriv phi p.2 / (phi p.2 - phi p.1) - 1 / (p.2 - p.1)) (z0, w0) :=
      (h1.div h0 (sub_ne_zero.2 fun h => hne (hi hw0 hz0 h))).sub
        (continuousAt_const.div (hsnd.sub hfst) (sub_ne_zero.2 hne))
    refine h2.congr ?_
    have ho : IsOpen {p : ℂ × ℂ | p.2 ≠ p.1} := isOpen_ne_fun continuous_snd continuous_fst
    filter_upwards [ho.mem_nhds (show (z0, w0) ∈ {p : ℂ × ℂ | p.2 ≠ p.1} from hne)] with p hp
    exact (if_neg hp).symm
  subst w0
  obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 hU z0 hz0
  set B := ball z0 δ with hBdef
  set S : Set (ℂ × ℂ) := B ×ˢ B with hSdef
  have hSo : S ∈ 𝓝 (z0, z0) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hδ, mem_ball_self hδ⟩
  have hseg : ∀ z ∈ B, ∀ w ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, z + (t : ℂ) * (w - z) ∈ B := by
    intro z hz w hw t ht
    have := (convex_ball z0 δ).add_smul_sub_mem hz hw ht
    rwa [Complex.real_smul] at this
  set q : ℂ × ℂ → ℂ := fun p => ∫ t in (0 : ℝ)..1, deriv phi (p.1 + (t : ℂ) * (p.2 - p.1)) with hq
  set r : ℂ × ℂ → ℂ := fun p =>
    ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv (deriv phi) (p.1 + (t : ℂ) * (p.2 - p.1)) with hr
  -- continuity of the two averages
  set pt : S × ℝ → ℂ := fun x =>
    x.1.1.1 + ((projIcc (0 : ℝ) 1 zero_le_one x.2 : ℝ) : ℂ) * (x.1.1.2 - x.1.1.1) with hpt
  have hptc : Continuous pt := by
    have h1 : Continuous fun x : S × ℝ => (x.1.1 : ℂ × ℂ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun x : S × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one x.2 : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    exact (continuous_fst.comp h1).add (h2.mul ((continuous_snd.comp h1).sub (continuous_fst.comp h1)))
  have hptm : ∀ x, pt x ∈ U := fun x =>
    hB (hseg _ x.1.2.1 _ x.1.2.2 _ (projIcc (0 : ℝ) 1 zero_le_one x.2).2)
  have hproj : ∀ t ∈ uIcc (0 : ℝ) 1, (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [projIcc_of_mem zero_le_one ht]
  have hqc : ContinuousOn q S := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous (Function.uncurry fun (x : S) (t : ℝ) => deriv phi (pt (x, t))) :=
      hc1.comp_continuous hptc hptm
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1).congr
      fun x => intervalIntegral.integral_congr fun t ht => ?_
    simp only [hpt, hproj t ht]
  have hrc : ContinuousOn r S := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous (Function.uncurry fun (x : S) (t : ℝ) =>
        ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ) * deriv (deriv phi) (pt (x, t))) :=
      (continuous_ofReal.comp (continuous_subtype_val.comp
        (continuous_projIcc.comp continuous_snd))).mul (hc2.comp_continuous hptc hptm)
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1).congr
      fun x => intervalIntegral.integral_congr fun t ht => ?_
    simp only [hpt, hproj t ht]
  -- the kernel is the quotient of the two averages
  have key : ∀ p ∈ S, q p ≠ 0 ∧ kernel phi p.1 p.2 = r p / q p := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases h : w = z
    · subst w
      have hq1 : q (z, z) = deriv phi z := by simp [hq]
      have hr1 : r (z, z) = deriv (deriv phi) z / 2 := by
        simp only [hr, sub_self, mul_zero, add_zero]
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, _root_.integral_id]
        push_cast
        ring
      have h0 : deriv phi z ≠ 0 :=
        IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn hU hd hi (hB hz)
      refine ⟨hq1 ▸ h0, ?_⟩
      rw [hq1, hr1, kernel, if_pos rfl, div_div]
    have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + (t : ℂ) * (w - z)) (w - z) t := fun t => by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (w - z)).const_add z
    have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, z + (t : ℂ) * (w - z) ∈ U := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      exact hB (hseg z hz w hw t ht)
    have hcg : Continuous fun t : ℝ => z + (t : ℂ) * (w - z) := by fun_prop
    have i1 : IntervalIntegrable (fun t : ℝ => deriv phi (z + (t : ℂ) * (w - z))) volume 0 1 :=
      (hc1.comp hcg.continuousOn hmem).intervalIntegrable
    have i2 : IntervalIntegrable
        (fun t : ℝ => (t : ℂ) * deriv (deriv phi) (z + (t : ℂ) * (w - z))) volume 0 1 :=
      (continuous_ofReal.continuousOn.mul (hc2.comp hcg.continuousOn hmem)).intervalIntegrable
    have e1 : q (z, w) * (w - z) = phi w - phi z := by
      have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => phi (z + (t : ℂ) * (w - z)))
          (deriv phi (z + (t : ℂ) * (w - z)) * (w - z)) t := fun t ht =>
        HasDerivAt.comp (h₂ := phi) t
          (ha _ (hmem t ht)).differentiableAt.hasDerivAt (hg t)
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (i1.mul_const _)
      rw [intervalIntegral.integral_mul_const] at h2
      simpa [hq] using h2
    have e2 : q (z, w) + r (z, w) * (w - z) = deriv phi w := by
      have h1 : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (t : ℂ) * deriv phi (z + (t : ℂ) * (w - z)))
            (deriv phi (z + (t : ℂ) * (w - z)) +
              (t : ℂ) * deriv (deriv phi) (z + (t : ℂ) * (w - z)) * (w - z)) t := by
        intro t ht
        have h3 : HasDerivAt (fun t : ℝ => deriv phi (z + (t : ℂ) * (w - z)))
            (deriv (deriv phi) (z + (t : ℂ) * (w - z)) * (w - z)) t :=
          HasDerivAt.comp (h₂ := deriv phi) t
            (ha.deriv _ (hmem t ht)).differentiableAt.hasDerivAt (hg t)
        have h4 := (hasDerivAt_id t).ofReal_comp.mul h3
        simp only [id_eq, ofReal_one, one_mul] at h4
        rw [mul_assoc]
        exact h4
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (i1.add (i2.mul_const _))
      rw [intervalIntegral.integral_add i1 (i2.mul_const _),
        intervalIntegral.integral_mul_const] at h2
      simpa [hq, hr] using h2
    have hd0 : w - z ≠ 0 := sub_ne_zero.2 h
    have hΔ : phi w - phi z ≠ 0 := sub_ne_zero.2 fun e => h (hi (hB hw) (hB hz) e)
    have hq0 : q (z, w) ≠ 0 := fun e => hΔ (by rw [← e1, e, zero_mul])
    refine ⟨hq0, ?_⟩
    rw [kernel, if_neg h, ← e1, ← e2]
    field_simp
    ring
  have h1 : ContinuousAt (fun p => r p / q p) (z0, z0) :=
    (hrc.continuousAt hSo).div (hqc.continuousAt hSo) (key _ (mem_of_mem_nhds hSo)).1
  refine h1.congr ?_
  filter_upwards [hSo] with p hp
  exact (key p hp).2.symm

/-- An integral operator with a continuous kernel on a compact space is compact. -/
theorem exists_integralOperator {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (k : C(X × X, ℂ)) :
    ∃ T : C(X, ℂ) →L[ℂ] C(X, ℂ), IsCompactOperator T ∧ ∀ f x, T f x = ∫ y, k (x, y) * f y ∂μ := by
  have hint : ∀ g : X → ℂ, Continuous g → Integrable g μ := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hslice : ∀ (f : C(X, ℂ)) (x : X), Continuous fun y => k (x, y) * f y := fun f x => by
    fun_prop
  have hcont : ∀ f : C(X, ℂ), Continuous fun x => ∫ y, k (x, y) * f y ∂μ := by
    intro f
    have h1 : Continuous (Function.uncurry fun x y => k (x, y) * f y) := by
      change Continuous fun p : X × X => k (p.1, p.2) * f p.2
      fun_prop
    simpa using continuous_parametric_integral_of_continuous (μ := μ) h1 isCompact_univ
  have hbound : ∀ (f : C(X, ℂ)) x, ‖∫ y, k (x, y) * f y ∂μ‖ ≤ ‖k‖ * μ.real univ * ‖f‖ := by
    intro f x
    have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => k (x, y) * f y)
      (C := ‖k‖ * ‖f‖) (Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul (k.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg _))
    exact h1.trans_eq (by ring)
  let L : C(X, ℂ) →ₗ[ℂ] C(X, ℂ) :=
    { toFun := fun f => ⟨fun x => ∫ y, k (x, y) * f y ∂μ, hcont f⟩
      map_add' := fun f g => by
        ext x
        change ∫ y, k (x, y) * (f y + g y) ∂μ =
          (∫ y, k (x, y) * f y ∂μ) + ∫ y, k (x, y) * g y ∂μ
        rw [← integral_add (hint _ (hslice f x)) (hint _ (hslice g x))]
        simp only [mul_add]
      map_smul' := fun c f => by
        ext x
        change ∫ y, k (x, y) * (c * f y) ∂μ = c * ∫ y, k (x, y) * f y ∂μ
        rw [← integral_const_mul]
        simp only [mul_left_comm] }
  have hC : 0 ≤ ‖k‖ * μ.real univ := mul_nonneg (norm_nonneg _) measureReal_nonneg
  let T : C(X, ℂ) →L[ℂ] C(X, ℂ) := L.mkContinuous (‖k‖ * μ.real univ) fun f =>
    (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).2 fun x => hbound f x
  refine ⟨T, ?_, fun f x => rfl⟩
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : C(X, ℂ) →ₗ[ℂ] C(X, ℂ)) zero_lt_one).2 ?_
  change IsCompact (closure (T '' closedBall 0 1))
  set e := ContinuousMap.linearIsometryBoundedOfCompact X ℂ ℂ with he
  have h : IsCompact (closure (e '' (T '' closedBall 0 1))) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) (‖k‖ * μ.real univ))
      (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ x ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hf ⊢
      exact (hbound f x).trans (mul_le_of_le_one_right hC hf)
    · intro x0
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      set m : X → ℝ := fun x => ∫ y, ‖k (x0, y) - k (x, y)‖ ∂μ with hm
      have hmc : Continuous m := by
        have h1 : Continuous (Function.uncurry fun x y => ‖k (x0, y) - k (x, y)‖) := by
          change Continuous fun p : X × X => ‖k (x0, p.2) - k (p.1, p.2)‖
          fun_prop
        simpa using continuous_parametric_integral_of_continuous (μ := μ) h1 isCompact_univ
      have hm0 : m x0 = 0 := by simp [hm]
      filter_upwards [hmc.continuousAt.eventually (gt_mem_nhds (hm0 ▸ hε : m x0 < ε))] with x hx
      rintro ⟨_, _, ⟨f, hf, rfl⟩, rfl⟩
      change dist (∫ y, k (x0, y) * f y ∂μ) (∫ y, k (x, y) * f y ∂μ) < ε
      rw [mem_closedBall_zero_iff] at hf
      rw [dist_eq_norm, ← integral_sub (hint _ (hslice f x0)) (hint _ (hslice f x))]
      have hcn : Continuous fun y => ‖k (x0, y) - k (x, y)‖ := by fun_prop
      refine lt_of_le_of_lt (norm_integral_le_of_norm_le
        (hcn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun y => ?_)) hx
      rw [← sub_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((f.norm_coe_le_norm y).trans hf)
  have h2 := h.image e.symm.continuous
  have h3 := e.symm.toHomeomorph.image_closure (e '' (T '' closedBall 0 1))
  change e.symm '' closure _ = closure (e.symm '' _) at h3
  rw [h3, image_image] at h2
  simpa using h2

/-- Arc length on the unit circle. -/
def circleMeasure : Measure (sphere (0 : ℂ) 1) :=
  (volume.restrict (Ioc 0 (2 * π))).map
    fun θ => ⟨circleMap 0 1 θ, circleMap_mem_sphere 0 zero_le_one θ⟩

instance : IsFiniteMeasure circleMeasure := by
  unfold circleMeasure
  infer_instance

/-- **The operator of the sewing equation is compact.** -/
theorem exists_sewOperator {phi : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hd : DifferentiableOn ℂ phi U) (hi : InjOn phi U) (hS : sphere (0 : ℂ) 1 ⊆ U) :
    ∃ K : C(sphere (0 : ℂ) 1, ℂ) →L[ℂ] C(sphere (0 : ℂ) 1, ℂ), IsCompactOperator K ∧
      ∀ f z, K f z = ∫ w : sphere (0 : ℂ) 1,
        kernel phi z w * w / (2 * π) * f w ∂circleMeasure := by
  have h1 : Continuous fun p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1 =>
      kernel phi (p.1 : ℂ) (p.2 : ℂ) :=
    (continuousOn_kernel hU hd hi).comp_continuous
      (f := fun p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1 => ((p.1 : ℂ), (p.2 : ℂ)))
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨hS p.1.2, hS p.2.2⟩
  have h2 : Continuous fun p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1 =>
      kernel phi p.1 p.2 * (p.2 : ℂ) / (2 * π) :=
    (h1.mul (continuous_subtype_val.comp continuous_snd)).div_const _
  exact exists_integralOperator circleMeasure ⟨_, h2⟩

end IGBlueprint.PrintedIV.Sew
