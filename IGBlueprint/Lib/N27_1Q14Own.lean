import IGBlueprint.Lib.N27_3K1Own
import IGBlueprint.Lib.N29_8FinMean

/-!
# Node 27.1, piece Q14: the mean of a grounded field at all real points of the exterior chart

`chE K`: the exterior chart of a hull in the logarithmic cover of the disc. `own_all`: off the past a grounded
field is a harmonic function, and read in this chart its difference with the exterior mean of the ray tends to
zero at every real point. `chE_psi`: for a past of a generated ray the chart is `exp ∘ Psi`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q14

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N24_3Fin (Hull hull_trace mapOf_trace)

/-- The exterior chart in the logarithmic cover. -/
def chE (K : Set ℂ) (y : ℂ) : ℂ := N24_3Fin.F K (Complex.exp (Complex.I * y))

section Chart

variable {K : Set ℂ}

theorem exp_punc {y : ℂ} (hy : y ∈ IGBlueprint.H) : Complex.exp (Complex.I * y) ∈ (N21_3.puncDisc : Set ℂ) :=
  ⟨N29_7Fin.exp_mem_D hy, Complex.exp_ne_zero _⟩

theorem norm_exp_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

theorem chE_ext (h : Hull K) {y : ℂ} (hy : y ∈ IGBlueprint.H) : chE K y ∈ N24_3Fin.ext K := h.F_mem (exp_punc hy)

theorem chE_real (h : Hull K) (t : ℝ) : chE K (t : ℂ) ∈ K := h.F_circle (norm_exp_real t)

theorem chE_diff (h : Hull K) : DifferentiableOn ℂ (chE K) IGBlueprint.H :=
  h.F_diff.comp (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
    fun _ hy => exp_punc hy

theorem chE_tendsto (h : Hull K) (t : ℝ) : Tendsto (chE K) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (chE K (t : ℂ))) := by
  have h1 := h.F_cont (Complex.exp (Complex.I * (t : ℂ)))
    ⟨mem_closedBall_zero_iff.2 (norm_exp_real t).le, Complex.exp_ne_zero _⟩
  have hc : Continuous fun y : ℂ => Complex.exp (Complex.I * y) := by fun_prop
  refine Tendsto.comp h1 (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (N29_7Fin.exp_mem_D hy)).le, Complex.exp_ne_zero _⟩

theorem chE_inj (h : Hull K) (x : ℝ) : InjOn (chE K) (IGBlueprint.H ∩ ball (x : ℂ) 1) := by
  intro a ha b hb hab
  have h1 := h.F_inj (exp_punc ha.1) (exp_punc hb.1) hab
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : a = b + n * (2 * π) := by
    have : Complex.I * (a - (b + n * (2 * π))) = 0 := by linear_combination hn
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left Complex.I_ne_zero)
  have h3 : |(a - b).re| < 2 := by
    refine (Complex.abs_re_le_norm _).trans_lt ?_
    have e : a - b = (a - x) - (b - x) := by ring
    have a1 : ‖a - x‖ < 1 := by rw [← dist_eq_norm]; exact ha.2
    have a2 : ‖b - x‖ < 1 := by rw [← dist_eq_norm]; exact hb.2
    rw [e]; linarith [norm_sub_le (a - x) (b - x)]
  have h4 : (a - b).re = n * (2 * π) := by rw [h2]; simp
  have h5 : n = 0 := by
    have h6 : |(n : ℝ)| < 1 := by
      rw [h4, abs_mul, abs_of_pos Real.two_pi_pos] at h3
      by_contra h7
      nlinarith [not_lt.1 h7, Real.pi_gt_three]
    have h7 : |n| < 1 := by exact_mod_cast h6
    exact Int.abs_lt_one_iff.1 h7
  rw [h2, h5]; simp

end Chart

/-- For a past of a generated ray the chart is the exponential of the cover map. -/
theorem chE_psi {e : PlaneRay} (hg : e.generated) (s : ℝ) {y : ℂ} (hy : 0 < y.im) :
    chE (e.trace s) y = Complex.exp (N29_7Fin.Psi e s y) := by
  unfold chE N24_3Fin.F
  rw [mapOf_trace (hg s) le_rfl]
  unfold N21_3.chart
  rw [N29_7Fin.inv_exp hg (N29_7Fin.vis_of_pos hg s hy)]
  rfl

/-- **The mean of a grounded field at every real point.** -/
theorem own_all {V : Window} (hV : ZBAdmissible V) {m : ℂ → ℝ} (hm : Harmonic (points V) m) {e : PlaneRay}
    {s T : ℝ} (hg : e.geometricTo T) (hs : s ≤ T) (hKV : e.trace s ⊆ points V) {p : Seed} {N : Fld V}
    (hN : e.grounded p m s N) :
    ∃ g : ℂ → ℝ, Harmonic (points V \ e.trace s) g ∧
      (∀ φ : Test V, tsupport φ ⊆ points V \ e.trace s → N φ = ∫ w, g w * φ w) ∧
      ∀ t : ℝ, Tendsto (fun u => g (chE (e.trace s) u) - e.extMean p s (chE (e.trace s) u))
        (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) := by
  have hH := hull_trace hg hs
  have hKc : IsClosed (e.trace s) := hH.comp.isClosed
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau hH.comp hKV
  obtain ⟨g, S, h1, h2, h3⟩ := N27_1Fin.exists_mean hKc hm hV hψ hN
  refine ⟨g, h1, h2, fun t => ?_⟩
  obtain ⟨V₁, hV₁, hKV₁, hψ₁⟩ := hψ.2.2.2
  let A : Window := ⟨points V \ e.trace s, V.isOpen.sdiff hKc⟩
  set W : Set ℂ := (V₁ ∩ points V) \ e.trace s
  have hWA : W ⊆ points A := fun w hw => ⟨hw.1.2, hw.2⟩
  have hd : Harmonic W fun w => g w - e.mean p s w := fun w hw => by
    have a1 := h1 w (hWA hw)
    have a2 := hN.1.1 w hw.2
    exact a1.sub a2
  have hS : ∀ φ : Test V, tsupport φ ⊆ W → ∫ w, (g w - e.mean p s w) * φ w = greenCov (points A) S φ := by
    intro φ hφ
    rw [show points A = points V \ e.trace s from rfl, ← h3 φ (hφ.trans hWA)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    beta_reduce
    by_cases hw : w ∈ tsupport φ
    · rw [hψ₁ (hφ hw).1.1]; ring
    · rw [image_eq_zero_of_notMem_tsupport hw]; ring
  have hK1 : ∀ᶠ u in 𝓝[IGBlueprint.H] (t : ℂ), chE (e.trace s) u ∈ V₁ ∩ points V :=
    (chE_tendsto hH t).eventually ((hV₁.inter V.isOpen).mem_nhds ⟨hKV₁ (chE_real hH t), hKV (chE_real hH t)⟩)
  obtain ⟨ρ, hρ, hρ1⟩ := Metric.mem_nhdsWithin_iff.1 hK1
  set δ : ℝ := min ρ 1
  have hδ : 0 < δ := lt_min hρ one_pos
  have hmap : MapsTo (chE (e.trace s)) (IGBlueprint.H ∩ ball (t : ℂ) δ) W := fun u hu =>
    ⟨hρ1 ⟨ball_subset_ball (min_le_left _ _) hu.2, hu.1⟩, Hull.ext_disjoint (chE_ext hH hu.1)⟩
  have key := N27_1Fin.bank_point hV (A := A) (fun w hw => hw.1) S hWA hd hS hδ
    ((chE_diff hH).mono inter_subset_left)
    ((chE_inj hH t).mono (inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _)))) hmap
    (fun t' _ L hL hLc => (chE_tendsto hH t').eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h =>
      (hL h).2 (chE_real hH t')))
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  show g _ - e.mean p s _ = _
  rw [PlaneRay.mean, ite_eq_left (show chE (e.trace s) u ∈ e.exterior s from chE_ext hH hu)]

end IGBlueprint.Lib.N27_1Q14
