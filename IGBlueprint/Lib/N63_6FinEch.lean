import IGBlueprint.Lib.N63_6FinCoc
import IGBlueprint.Lib.N63_6FinWin
import IGBlueprint.Lib.N5_2FinA
import IGBlueprint.Lib.N5_3LiftDivide

/-!
# Node 63.6: the chart of a shared end as a symmetric chart

`Win.cht`: the reflected chart of a shared end, scaled from the disk of radius `2` to a disk of radius `R`, is a chart `Cht` whose
logarithm has the given argument. `Win.field`: the field of the shared end, read in the scaled chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4

variable {E : SharedEnd} {G : ℂ → ℂ} {R : ℝ}

/-- The scale from radius `R` to radius `2`. -/
def scl (R : ℝ) (v : ℂ) : ℂ := ((2 / R : ℝ) : ℂ) * v

theorem scl_norm (hR : 0 < R) (v : ℂ) : ‖scl R v‖ = 2 / R * ‖v‖ := by
  unfold scl; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem scl_im (v : ℂ) : (scl R v).im = 2 / R * v.im := by unfold scl; simp

theorem scl_ball (hR : 0 < R) {v : ℂ} : scl R v ∈ ball (0:ℂ) 2 ↔ v ∈ ball (0:ℂ) R := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, scl_norm hR, div_mul_eq_mul_div, div_lt_iff₀ hR]
  constructor <;> intro h <;> linarith

theorem scl_inj (hR : 0 < R) : Function.Injective (scl R) := fun _ _ h =>
  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) h

theorem scl_diff : Differentiable ℂ (scl R) := by unfold scl; fun_prop

/-- **The scaled chart.** -/
theorem Win.cht (w : Win E G) (h : E.valid) (hR : 0 < R) :
    ∃ l, Cht R (fun v => G (scl R v)) l ∧ ∀ v ∈ halfDisk R, (l v).im = E.arg (scl R v) := by
  have h2 : (0:ℂ) ∈ ball (0:ℂ) 2 := mem_ball_self two_pos
  have hd2 : ∀ {z : ℂ}, z ∈ ball (0:ℂ) 1 → 2 * z ∈ ball (0:ℂ) 2 := fun {z} hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, Complex.norm_two]; linarith
  have hdif : DifferentiableOn ℂ (fun z => G (2 * z)) (ball 0 1) :=
    w.hol.comp (differentiableOn_id.const_mul _) fun z hz => hd2 hz
  have hinj : InjOn (fun z => G (2 * z)) (ball 0 1) := fun x hx y hy e =>
    mul_left_cancel₀ two_ne_zero (w.inj (hd2 hx) (hd2 hy) e)
  have S : N5_2Fin.Sym 1 (fun z => G (2 * z) - G 0) := by
    refine ⟨one_pos, hdif.sub_const _, fun x hx y hy e => hinj hx hy (sub_left_injective e), fun x hx => ?_, fun z hz h0 => ?_, by simp⟩
    · have h3 := w.re (2 * (x:ℂ)) (hd2 (by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx)) (by simp)
      simp [h3, w.re 0 h2 (by simp)]
    · have h3 := w.up (2 * z) (hd2 hz) (by simp; exact h0)
      simpa [w.re 0 h2 (by simp)] using h3
  have hpos : 0 < deriv (fun z => G (2 * z)) 0 := by
    have e : deriv (fun z => G (2 * z) - G 0) 0 = deriv (fun z => G (2 * z)) 0 := deriv_sub_const _
    have p1 := S.deriv_re_pos (x := 0) (by simp)
    have p2 := S.deriv_im (x := 0) (by simp)
    rw [Complex.ofReal_zero, e] at p1 p2
    exact Complex.pos_iff.mpr ⟨p1, p2.symm⟩
  obtain ⟨θ, t1, t2, t3, -⟩ := exists_normalized_log hdif hinj hpos fun z hz => by
    show G (2 * conj z) = _
    rw [← w.cj _ (hd2 hz)]; congr 1; rw [map_mul, Complex.conj_ofNat]
  let s : ℂ → ℂ := fun v => v / R
  have hR' : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hs : ∀ {v : ℂ}, v ∈ ball (0:ℂ) R → s v ∈ ball (0:ℂ) 1 := fun {v} hv => by
    rw [mem_ball_zero_iff] at hv ⊢
    show ‖v / R‖ < 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact hv
  have e2 : ∀ v, 2 * s v = scl R v := fun v => by unfold scl; push_cast; show 2 * (v / R) = _; ring
  have hsd : ∀ v, HasDerivAt s ((R:ℂ)⁻¹) v := fun v => by
    have := (hasDerivAt_id v).div_const (R:ℂ)
    rwa [one_div] at this
  let l : ℂ → ℂ := fun v => θ (s v) - (Real.log R : ℝ)
  have hexp : ∀ v ∈ ball (0:ℂ) R, Complex.exp (l v) = deriv (fun v => G (scl R v)) v := fun v hv => by
    have h3 : HasDerivAt (fun z => G (2 * z)) (Complex.exp (θ (s v))) (s v) := by
      rw [t2 _ (hs hv)]; exact (hdif.differentiableAt (isOpen_ball.mem_nhds (hs hv))).hasDerivAt
    have h4 := h3.comp v (hsd v)
    have h5 : (fun z => G (2 * z)) ∘ s = fun v => G (scl R v) := funext fun v => congrArg G (e2 v)
    rw [h5] at h4
    rw [h4.deriv]
    show Complex.exp (θ (s v) - (Real.log R : ℝ)) = _
    rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hR]; rfl
  have hC : Cht R (fun v => G (scl R v)) l := by
    refine ⟨w.hol.comp scl_diff.differentiableOn fun v hv => (scl_ball hR).2 hv,
      fun x hx y hy e => scl_inj hR (w.inj ((scl_ball hR).2 hx) ((scl_ball hR).2 hy) e),
      fun z hz h0 => w.up _ ((scl_ball hR).2 hz) (by rw [scl_im]; positivity), fun z hz => ?_,
      (t1.comp (fun v _ => (hsd v).differentiableAt.differentiableWithinAt) fun v hv => hs hv).sub_const _, hexp, fun z hz => ?_⟩
    · show G (scl R (conj z)) = _
      rw [← w.cj _ ((scl_ball hR).2 hz)]
      congr 1; unfold scl; rw [map_mul, Complex.conj_ofReal]
    · show θ (s (conj z)) - _ = conj (θ (s z) - _)
      rw [map_sub, Complex.conj_ofReal, ← t3 _ (hs hz)]
      congr 2
      show conj z / R = conj (z / R)
      rw [map_div₀, Complex.conj_ofReal]
  refine ⟨l, hC, ?_⟩
  -- the two arguments
  have hf : EqOn (localCoord E.f) G (halfDisk 2) := fun z hz => congrArg value (w.eq z hz.2 (le_of_lt hz.1))
  have hsub : ∀ v ∈ halfDisk R, scl R v ∈ halfDisk 2 := fun v hv =>
    ⟨by show 0 < (scl R v).im; rw [scl_im]; exact mul_pos (by positivity) hv.1, (scl_ball hR).2 hv.2⟩
  have hopen : IsOpen (halfDisk 2) := QuantumZipper.isOpen_H.inter isOpen_ball
  obtain ⟨hL1, hL2⟩ := h.2.2.2.2.2.1
  have hlim := (h.2.2.2.2.2.2.1 0 (by norm_num)).2
  have hcl0 : (0:ℂ) ∈ closure (halfDisk R) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((min ε R / 2 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · show 0 < (((min ε R / 2 : ℝ) : ℂ) * Complex.I).im
      have : 0 < min ε R := lt_min hε hR
      simp; exact ⟨hε, hR⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [min_le_right ε R]
    · rw [dist_comm, dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [min_le_left ε R]
  have hts : Tendsto (scl R) (𝓝[halfDisk R] 0) (𝓝[halfDisk 2] ((0:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hsub⟩
    have h3 : Tendsto (scl R) (𝓝 0) (𝓝 (scl R 0)) := scl_diff.continuous.tendsto 0
    have h4 : scl R 0 = ((0:ℝ):ℂ) := by unfold scl; simp
    rw [h4] at h3; exact h3.mono_left nhdsWithin_le_nhds
  have hb0 : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self hR
  have hl0 : (l 0).im = 0 := by
    have h3 := hC.lcj 0 hb0
    rw [map_zero] at h3
    exact Complex.conj_eq_iff_im.1 h3.symm
  exact IGBlueprint.Lib.N5_3LiftDivide.arg_lifts_eq_of_boundary_limit (D := halfDisk R) (f := deriv (fun v => G (scl R v))) (a := fun v => (l v).im)
    (b := fun v => E.arg (scl R v)) ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    (Complex.continuous_im.comp_continuousOn (hC.lhol.continuousOn.mono inter_subset_right))
    (hL1.comp scl_diff.continuous.continuousOn hsub)
    (fun v hv => N27_1Fin.argOf_im (hexp v hv.2))
    (fun v hv => by
      have h3 := hL2 _ (hsub v hv)
      have h4 : deriv (localCoord E.f) (scl R v) = deriv G (scl R v) :=
        (hf.eventuallyEq_of_mem (hopen.mem_nhds (hsub v hv))).deriv_eq
      have h5 : HasDerivAt (scl R) ((2 / R : ℝ) : ℂ) v := by
        have := (hasDerivAt_id v).const_mul ((2 / R : ℝ) : ℂ)
        rwa [mul_one] at this
      have h6 := ((w.hol.differentiableAt (isOpen_ball.mem_nhds (hsub v hv).2)).hasDerivAt.comp v h5).deriv
      rw [h4] at h3
      have h7 : deriv (fun v => G (scl R v)) v = deriv G (scl R v) * ((2 / R : ℝ) : ℂ) := h6
      rw [h7]
      obtain ⟨a1, a2⟩ := h3
      have hr0 : (0:ℝ) < 2 / R := by positivity
      refine ⟨mul_ne_zero a1 (Complex.ofReal_ne_zero.2 hr0.ne'), ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.ofReal_mul]
      conv_lhs => rw [a2]
      ring)
    hcl0 (A := 0)
    (by
      have h3 : ContinuousAt (fun v => (l v).im) 0 :=
        Complex.continuous_im.continuousAt.comp (hC.lhol.continuousOn.continuousAt (isOpen_ball.mem_nhds hb0))
      have h4 := h3.tendsto
      simp only [hl0] at h4
      exact h4.mono_left nhdsWithin_le_nhds)
    (hlim.comp hts)

/-- **The field of the shared end in the scaled chart.** -/
theorem Win.field (w : Win E G) (h : E.valid) (hR : 0 < R) {l : ℂ → ℂ} (hl : ∀ v ∈ halfDisk R, (l v).im = E.arg (scl R v)) (k : ℝ)
    (A : HField) : coordField (hCap R) (fun v => G (scl R v)) (fun v => (l v).im) (chi k) A =
      coordField (hCap R) (scl R) (fun _ => 0) (chi k) (coordField (hCap 2) (localCoord E.f) E.arg (chi k) A) := by
  have hf : EqOn (localCoord E.f) G (halfDisk 2) := fun z hz => congrArg value (w.eq z hz.2 (le_of_lt hz.1))
  have hsub : ∀ v ∈ points (hCap R), scl R v ∈ points (hCap 2) := fun v hv => by
    rw [cap_points] at hv ⊢
    exact ⟨by show 0 < (scl R v).im; rw [scl_im]; exact mul_pos (by positivity) hv.1, (scl_ball hR).2 hv.2⟩
  have hc : ContinuousOn E.arg (points (hCap 2)) := by rw [cap_points]; exact h.2.2.2.2.2.1.1
  unfold coordField
  have h4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hCap 2) (W := hCap R) (f := localCoord E.f) (g := scl R)
    (a := fun v => -chi k * E.arg v) (b := fun v => -chi k * 0) (by rw [cap_points]; exact h.2.2.1)
    (by rw [cap_points]; intro x hx y hy e; rw [hf hx, hf hy] at e; exact w.inj hx.2 hy.2 e)
    (fun v hv => by rw [cap_points] at hv; show 0 < (localCoord E.f v).im; rw [hf hv]; exact w.up v hv.2 hv.1)
    (continuousOn_const.mul hc) scl_diff.differentiableOn (scl_inj hR).injOn hsub continuousOn_const A
  refine Eq.trans (N14_1.pullAdd_congrOn (fun v hv => ?_) (fun v hv => ?_) A) h4.symm
  · have := hsub v hv; rw [cap_points] at this; exact (hf this).symm
  · rw [cap_points] at hv; show -chi k * (l v).im = _; rw [hl v hv]; ring

end IGBlueprint.Lib.N63_6Fin
