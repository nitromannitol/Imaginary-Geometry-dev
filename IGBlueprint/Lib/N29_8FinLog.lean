import IGBlueprint.Lib.N29_8FinTip
import QuantumZipper.Proofs.Complex.KoebeDistortion

/-!
# Node 29.8: the derivative argument of the hydrodynamic chart

`al X s y` is the derivative argument of the mapping-out function at the point of the chart `y`. It vanishes
at the free part of the line and at infinity (`al_free`, `al_infty`), grows at most logarithmically
(`al_log`), and is minus the diagonal of the normalized secant argument (`al_sec`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE IGBlueprint.Lib.N29_7Fin
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos mul_norm_deriv2_le)

variable {X : HalfPath} {s : ℝ≥0}

/-- The derivative logarithm of the mapping-out function in the chart. -/
def alc (X : HalfPath) (s : ℝ≥0) (y : ℂ) : ℂ := Lf X s (Fi X s y)

def al (X : HalfPath) (s : ℝ≥0) (y : ℂ) : ℝ := (alc X s y).im

section
variable (ha : X.valid)
include ha

theorem alc_diff (s : ℝ≥0) : DifferentiableOn ℂ (alc X s) H :=
  (canon ha s).1.1.comp (Fi_conf ha s).1 (Fi_conf ha s).2.mapsTo

theorem exp_alc {y : ℂ} (hy : y ∈ H) : cexp (-alc X s y) = deriv (Fi X s) y := by
  have hF := (Fi_conf ha s)
  have hFy := hF.2.mapsTo hy
  have ho := (hull ha s).isOpen
  have h1 : HasDerivAt (Gf X s) (deriv (Gf X s) (Fi X s y)) (Fi X s y) :=
    ((mapOut ha s).1.1.differentiableAt (ho.mem_nhds hFy)).hasDerivAt
  have h2 : HasDerivAt (Fi X s) (deriv (Fi X s) y) y := (hF.1.differentiableAt (H_open.mem_nhds hy)).hasDerivAt
  have h3 := h1.comp y h2
  have h4 : HasDerivAt (Gf X s ∘ Fi X s) 1 y := by
    refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [H_open.mem_nhds hy] with v hv using Gf_Fi ha hv
  have h5 := h3.unique h4
  rw [← (canon ha s).1.2 _ hFy] at h5
  rw [Complex.exp_neg]
  exact inv_eq_of_mul_eq_one_right h5

/-- The derivative of the logarithm. -/
theorem alc_deriv {y : ℂ} (hy : y ∈ H) : ‖deriv (alc X s) y‖ ≤ koebeDistExp / y.im := by
  have hF := (Fi_conf ha s)
  have him : 0 < y.im := hy
  have hsub : ball y y.im ⊆ H := fun v hv => by
    have h1 := (Complex.abs_im_le_norm (v - y)).trans_lt (by rw [← dist_eq_norm]; exact mem_ball.1 hv)
    rw [Complex.sub_im, abs_lt] at h1
    show 0 < v.im
    linarith [h1.1]
  have h1 := mul_norm_deriv2_le (hF.1.mono hsub) (hF.2.injOn.mono hsub) him
  have h2 : deriv (deriv (Fi X s)) y = -deriv (alc X s) y * deriv (Fi X s) y := by
    have h3 : deriv (Fi X s) =ᶠ[𝓝 y] fun v => cexp (-alc X s v) := by
      filter_upwards [H_open.mem_nhds hy] with v hv using (exp_alc ha hv).symm
    rw [h3.deriv_eq]
    have h4 : HasDerivAt (alc X s) (deriv (alc X s) y) y :=
      ((alc_diff ha s).differentiableAt (H_open.mem_nhds hy)).hasDerivAt
    have h5 : HasDerivAt (fun v => cexp (-alc X s v)) (cexp (-alc X s y) * -deriv (alc X s) y) y := h4.neg.cexp
    rw [h5.deriv, ← exp_alc ha hy]; ring
  have h5 : deriv (Fi X s) y ≠ 0 := by rw [← exp_alc ha hy]; exact Complex.exp_ne_zero _
  rw [h2, norm_mul, norm_neg] at h1
  rw [le_div_iff₀ him]
  have h6 := norm_pos_iff.2 h5
  have : y.im * ‖deriv (alc X s) y‖ * ‖deriv (Fi X s) y‖ ≤ koebeDistExp * ‖deriv (Fi X s) y‖ := by linarith
  linarith [le_of_mul_le_mul_right this h6]

/-- The bound along a vertical. -/
theorem alc_up {y : ℂ} (hy : y ∈ H) {T : ℝ} (hT : 0 ≤ T) :
    ‖alc X s (y + T * I) - alc X s y‖ ≤ koebeDistExp * (Real.log (y.im + T) - Real.log y.im) := by
  have him : 0 < y.im := hy
  have hin : ∀ t : ℝ, 0 ≤ t → (y + t * I) ∈ H := fun t ht => by
    show 0 < (y + t * I).im
    simp; linarith
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t : ℝ => alc X s (y + t * I) - alc X s y)
      (deriv (alc X s) (y + t * I) * I) t := fun t ht => by
    have h1 : HasDerivAt (alc X s) (deriv (alc X s) (y + t * I)) (y + t * I) :=
      ((alc_diff ha s).differentiableAt (H_open.mem_nhds (hin t ht.1))).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => y + t * I) I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add y
    exact (h1.comp t h2).sub_const _
  have hB : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => koebeDistExp * (Real.log (y.im + t) - Real.log y.im))
      (koebeDistExp / (y.im + t)) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => Real.log (y.im + t)) (1 / (y.im + t)) t :=
      ((hasDerivAt_id t).const_add y.im).log (by simp only [id]; linarith)
    have h2 := (h1.sub_const (Real.log y.im)).const_mul koebeDistExp
    rwa [mul_one_div] at h2
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := T)
    (f' := fun t => deriv (alc X s) (y + t * I) * I) (B' := fun t => koebeDistExp / (y.im + t))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
    (fun t ht => (hB t ht.1).continuousAt.continuousWithinAt) (fun t ht => (hB t ht.1).hasDerivWithinAt)
    (fun t ht => ?_) ⟨hT, le_rfl⟩
  rw [norm_mul, Complex.norm_I, mul_one]
  have := alc_deriv ha (s := s) (hin t ht.1)
  simpa using this

/-- **Logarithmic growth** on bounded sets. -/
theorem al_log (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ y ∈ H, ‖y‖ ≤ R → |al X s y| ≤ C * (1 + max 0 (-Real.log y.im)) := by
  have hK : IsCompact (closedBall (0 : ℂ) (R + 1) ∩ {y | 1 ≤ y.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := alc X s) ((alc_diff ha s).continuousOn.mono
    fun y hy => lt_of_lt_of_le one_pos (show 1 ≤ y.im from hy.2))
  have hC := koebeDistExp_pos
  refine ⟨max B 0 + koebeDistExp * (Real.log 2 + 1), by positivity, fun y hy hyR => ?_⟩
  have him : 0 < y.im := hy
  have h1 := alc_up ha (s := s) hy zero_le_one
  have h2 := hB (y + (1 : ℝ) * I) ⟨by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    simp; linarith, by show 1 ≤ (y + (1 : ℝ) * I).im; simp; exact him.le⟩
  set m := max 0 (-Real.log y.im) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have h3 : Real.log (y.im + 1) - Real.log y.im ≤ Real.log 2 + m := by
    rcases le_total 1 y.im with h | h
    · have : Real.log (y.im + 1) ≤ Real.log 2 + Real.log y.im := by
        rw [← Real.log_mul two_ne_zero him.ne']
        exact Real.log_le_log (by linarith) (by linarith)
      linarith
    · have : Real.log (y.im + 1) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right 0 (-Real.log y.im)]
  have h4 : |al X s y| ≤ ‖alc X s y‖ := Complex.abs_im_le_norm _
  have h5 : ‖alc X s y‖ ≤ B + koebeDistExp * (Real.log 2 + m) := by
    calc ‖alc X s y‖ = ‖alc X s (y + (1 : ℝ) * I) - (alc X s (y + (1 : ℝ) * I) - alc X s y)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h2 (h1.trans (mul_le_mul_of_nonneg_left h3 hC.le)))
  have h6 : B ≤ max B 0 := le_max_left _ _
  have h7 : 0 ≤ max B 0 := le_max_right _ _
  have h8 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith [mul_nonneg h7 hm0, mul_nonneg hC.le hm0, mul_nonneg (mul_nonneg hC.le h8) hm0]

/-- **The free part of the line.** -/
theorem al_free {d : Side} {y : ℝ} (hy : d.sign * X.edge d s < d.sign * y) :
    Tendsto (al X s) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  obtain ⟨x, hx, hxe, -⟩ := Fi_out ha hy
  obtain ⟨ρ, hρ, hd⟩ := N29_4Fin.free ha hx
  have h1 := (canon ha s).tendsto_im_nhdsWithin_zero (hull ha s) (mapOut ha s) hρ hd
  refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · rw [← hxe]; exact Fi_lim ha s y
  · filter_upwards [self_mem_nhdsWithin] with v hv using ((Fi_conf ha s).2.mapsTo hv).1

/-- The chart goes to infinity at infinity. -/
theorem Fi_infty : Tendsto (Fi X s) (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ ⊓ 𝓟 (H \ Kf X s)) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (by
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with v hv using (Fi_conf ha s).2.mapsTo hv)⟩
  obtain ⟨C, hC, hn⟩ := Fi_near ha s
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-C)
    (tendsto_norm_cobounded_atTop.mono_left (inf_le_left (b := 𝓟 H))))
  filter_upwards [mem_inf_of_right (mem_principal_self H)] with v hv
  have h1 := norm_sub_norm_le v (Fi X s v)
  rw [norm_sub_rev] at h1
  linarith [hn v hv]

theorem al_infty : Tendsto (al X s) (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) := by
  have h1 := (Complex.continuous_im.tendsto _).comp (canon_tendsto_zero (hull ha s) (mapOut ha s) (canon ha s))
  exact h1.comp (Fi_infty ha)

/-- **The diagonal of the normalized secant argument.** -/
theorem al_sec {Λ : ℂ × ℂ → ℝ} (hΛ : SecArg (Fi X s) Λ) {y : ℂ} (hy : y ∈ H) : Λ (y, y) = -al X s y := by
  have hc : ContinuousOn (fun y => -al X s y) H :=
    (Complex.continuous_im.comp_continuousOn (alc_diff ha s).continuousOn).neg
  obtain ⟨j, hj⟩ := arg_const (S := H) N29_7Fin.convex_H.isPreconnected (x := fun y => Λ (y, y)) (y := fun y => -al X s y)
    (hΛ.cont.comp (by fun_prop) fun y hy => Or.inl ⟨hy, hy⟩) hc (z := fun y => deriv (Fi X s) y)
    (fun y hy => by have := hΛ.arg (y, y) (Or.inl ⟨hy, hy⟩); simp only [dslope_same] at this; exact this)
    (fun y hy => by
      rw [← exp_alc ha hy]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [Complex.norm_exp]
      conv_lhs => rw [← Complex.re_add_im (-alc X s y), Complex.exp_add]
      rw [Complex.ofReal_exp]; rfl)
  obtain ⟨R, hR, hh⟩ := hΛ.high
  have h1 := (al_infty ha (s := s)).eventually (ball_mem_nhds 0 one_pos)
  have h2 : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (cocompact ℂ ⊓ 𝓟 H) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have : (fun t : ℝ => ‖(t : ℂ) * I‖) = fun t => |t| := by funext t; simp
      rw [this]; exact tendsto_abs_atTop_atTop
    · filter_upwards [eventually_gt_atTop 0] with t ht
      show 0 < ((t : ℂ) * I).im
      simpa using ht
  obtain ⟨t, ht1, ht2, ht3⟩ := ((h2.eventually h1).and ((eventually_ge_atTop R).and (eventually_gt_atTop 0))).exists
  have htH : (t : ℂ) * I ∈ H := by show 0 < ((t : ℂ) * I).im; simpa using ht3
  have h3 := hj _ htH
  have h4 := hh ((t : ℂ) * I) ((t : ℂ) * I) (by simpa using ht2) (by simpa using ht2)
  rw [dist_zero_right, Real.norm_eq_abs] at ht1
  have h5 : Λ ((t : ℂ) * I, (t : ℂ) * I) = -al X s ((t : ℂ) * I) := by
    refine eq_of_near_turn h3 ?_
    have h6 := abs_sub (Λ ((t : ℂ) * I, (t : ℂ) * I)) (-al X s ((t : ℂ) * I))
    rw [abs_neg] at h6
    linarith [Real.pi_gt_three]
  rw [h5] at h3
  have h7 : (j : ℝ) * (2 * π) = 0 := by linarith
  have h8 := hj y hy
  simp only [h7, add_zero] at h8
  exact h8

end

end IGBlueprint.Lib.N29_8Fin
