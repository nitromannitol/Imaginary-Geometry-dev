import IGBlueprint.Lib.N73_1FinNear
import IGBlueprint.Lib.N73_1FinErg
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N24_4Ray
import IGBlueprint.Lib.N24_4BoundedMix

/-! Reversal symmetry of the stationary trace from symmetric laws with bounded
mean square density over asymptotically dominated laws. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.N17_2Rev

attribute [-instance] curveTopology

theorem dilation_comp (a b : ℝ) (x : Sph) : dilation b (dilation a x) = dilation (b * a) x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt ((b : ℂ) * ((a : ℂ) * z)) = pt (((b * a : ℝ) : ℂ) * z)
    push_cast
    rw [mul_assoc]

theorem invert_dilation {a : ℝ} (ha : 0 < a) (x : Sph) :
    invert (dilation a x) = dilation a⁻¹ (invert x) := by
  have hdil : ∀ (b : ℝ) (z : ℂ), dilation b (pt z) = pt ((b : ℂ) * z) := fun _ _ => rfl
  have hdilp : ∀ b : ℝ, dilation b pole = pole := fun _ => rfl
  induction x using OnePoint.rec with
  | infty =>
    rw [show (OnePoint.infty : Sph) = pole from rfl, hdilp, SphereTopology.invert_pole, hdil, mul_zero]
  | coe z =>
    rw [show (z : Sph) = pt z from rfl]
    by_cases hz : z = 0
    · subst hz
      rw [hdil, mul_zero, SphereTopology.invert_pt_zero, hdilp]
    · have hz' : (a : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast ha.ne') hz
      rw [hdil, SphereTopology.invert_pt_of_ne hz, SphereTopology.invert_pt_of_ne hz', hdil]
      congr 1
      push_cast
      rw [mul_inv]

theorem map_map_univ (c : Curve) {f g : SphereMap} (hf : Continuous f) (hg : Continuous g) :
    (c.map f).map g = c.map (g ∘ f) :=
  map_map isCompact_univ isCompact_univ (subset_univ _) hf.continuousOn (mapsTo_univ _ _) hg.continuousOn

/-- Rescaling by the exponential of `s`. -/
def sc (s : ℝ) (c : Curve) : Curve := c.map (dilation (Real.exp s))

theorem continuous_sc (s : ℝ) : Continuous (sc s) :=
  continuous_mapCurve (continuous_dilation (Real.exp_pos s))

theorem sc_sc (s t : ℝ) (c : Curve) : sc t (sc s c) = sc (s + t) c := by
  unfold sc
  rw [map_map_univ c (continuous_dilation (Real.exp_pos s)) (continuous_dilation (Real.exp_pos t))]
  congr 1
  funext x
  rw [Function.comp_apply, dilation_comp, ← Real.exp_add, add_comm]

theorem continuous_invertedReverse : Continuous invertedReverse :=
  (continuous_mapCurve SphereTopology.continuous_invert).comp continuous_rev

theorem invertedReverse_sc (s : ℝ) (c : Curve) : invertedReverse (sc s c) = sc (-s) (invertedReverse c) := by
  have hd := continuous_dilation (Real.exp_pos s)
  have hd' := continuous_dilation (Real.exp_pos (-s))
  have hi := SphereTopology.continuous_invert
  unfold invertedReverse sc
  rw [N3_2.rev_map isCompact_univ (subset_univ _) hd.continuousOn, map_map_univ _ hd hi, map_map_univ _ hi hd']
  congr 1
  funext x
  rw [Function.comp_apply, Function.comp_apply, invert_dilation (Real.exp_pos s), ← Real.exp_neg]

theorem Good.path_view {b : Prop} {r : PlaneRay} (h : Good b r) (s : ℝ) :
    (r.viewedAt s).path = sc (-s) r.path := N24_5Scale.viewedAt_path h.gen h.trans s

section Stationary
variable {q ρ μ : ℝ} (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ)
include hq hρ

theorem wp_ae_good : ∀ᵐ r ∂wpLaw q ρ μ, Good (avoid q ≤ ρ) r := (wp_good μ hq hρ).mono fun _ h => h.1

theorem wpTrace_eq : wpTrace q ρ μ = (wpLaw q ρ μ).map N24_5.pathM := map_path (wp_ae_good hq hρ)

theorem wpTrace_prob : IsProbabilityMeasure (wpTrace q ρ μ) := by
  haveI := wp_prob (μ := μ) hq.1 hρ
  rw [wpTrace_eq hq hρ]
  exact prob_map N24_5.measurable_pathM.aemeasurable

/-- The trace is invariant under every rescaling. -/
theorem wpTrace_sc (s : ℝ) : (wpTrace q ρ μ).map (sc s) = wpTrace q ρ μ := by
  have hs : (wpLaw q ρ μ).map (fun e => e.viewedAt (-s)) = wpLaw q ρ μ := ((wp_law μ hq.1 hρ).2.2 (-s)).1
  have hV := N24_5.measurable_viewedAt (-s)
  rw [wpTrace_eq hq hρ, Measure.map_map (continuous_sc s).measurable N24_5.measurable_pathM]
  conv_rhs => rw [← hs, Measure.map_map N24_5.measurable_pathM hV]
  refine Measure.map_congr ?_
  filter_upwards [wp_ae_good hq hρ] with r hr
  simp only [Function.comp_apply]
  rw [← path_eq_M hr, ← path_eq_M (hr.viewedAt (-s)), hr.path_view, neg_neg]

theorem integral_sc {G : Curve → ℝ} (hG : Continuous G) (s : ℝ) :
    ∫ c, G (sc s c) ∂wpTrace q ρ μ = ∫ c, G c ∂wpTrace q ρ μ := by
  conv_rhs => rw [← wpTrace_sc hq hρ s]
  exact (integral_map (continuous_sc s).measurable.aemeasurable hG.aestronglyMeasurable).symm

/-- Rescalings are mixing on bounded continuous tests. -/
theorem mixing {G : Curve → ℝ} (hG : Continuous G) (hG1 : ∀ c, |G c| ≤ 1) :
    Tendsto (fun i : ℕ => ∫ c, G c * G (sc (-(i : ℝ)) c) ∂wpTrace q ρ μ) atTop
      (𝓝 ((∫ c, G c ∂wpTrace q ρ μ) * ∫ c, G c ∂wpTrace q ρ μ)) := by
  haveI := wp_prob (μ := μ) hq.1 hρ
  have hP := wp_law μ hq.1 hρ
  let T : PlaneRay → PlaneRay := fun a => a.viewedAt 1
  have hmix := N24_4.mix_ray hq.1 hρ hP one_pos
  have hT : MeasurePreserving T (wpLaw q ρ μ) (wpLaw q ρ μ) := ⟨N24_5.measurable_viewedAt 1, (hP.2.2 1).1⟩
  let f : PlaneRay → ℂ := fun r => (G (N24_5.pathM r) : ℂ)
  have hf : Measurable f := Complex.measurable_ofReal.comp (hG.measurable.comp N24_5.measurable_pathM)
  have hf1 : ∀ᵐ r ∂wpLaw q ρ μ, ‖f r‖ ≤ 1 := ae_of_all _ fun r => by
    rw [Complex.norm_real]; exact hG1 _
  have h := N24_4.bounded_mix (P := wpLaw q ρ μ) (T := T) le_rfl hT hmix.2 hf hf hf1 hf1
  have hiter : ∀ᵐ r ∂wpLaw q ρ μ, ∀ n : ℕ, Good (avoid q ≤ ρ) (T^[n] r) ∧
      (T^[n] r).path = sc (-(n : ℝ)) r.path := by
    filter_upwards [wp_ae_good hq hρ] with r hr n
    induction n with
    | zero =>
      refine ⟨hr, ?_⟩
      have := hr.path_view 0
      rw [Function.iterate_zero, id, Nat.cast_zero, ← this]
      unfold PlaneRay.path PlaneRay.viewedAt
      simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1.viewedAt 1, ?_⟩
      rw [show T (T^[n] r) = (T^[n] r).viewedAt 1 from rfl, ih.1.path_view, ih.2, sc_sc]
      push_cast
      congr 1
      ring
  have hint {g : Curve → ℝ} (hg : Continuous g) :
      ∫ c, g c ∂wpTrace q ρ μ = ∫ r, g (N24_5.pathM r) ∂wpLaw q ρ μ := by
    rw [wpTrace_eq hq hρ]
    exact integral_map N24_5.measurable_pathM.aemeasurable hg.aestronglyMeasurable
  have h1 (n : ℕ) : ∫ r, f r * f (T^[n] r) ∂wpLaw q ρ μ =
      ((∫ c, G c * G (sc (-(n : ℝ)) c) ∂wpTrace q ρ μ : ℝ) : ℂ) := by
    rw [hint (g := fun c => G c * G (sc (-(n : ℝ)) c)) (hG.mul (hG.comp (continuous_sc _))), ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [wp_ae_good hq hρ, hiter] with r hr hr2
    simp only [f]
    rw [← path_eq_M hr, ← path_eq_M (hr2 n).1, (hr2 n).2]
    push_cast
    rfl
  have h2 : ∫ r, f r ∂wpLaw q ρ μ = ((∫ c, G c ∂wpTrace q ρ μ : ℝ) : ℂ) := by
    rw [hint hG, ← integral_complex_ofReal]
  have h3 : Tendsto (fun n : ℕ => ((∫ c, G c * G (sc (-(n : ℝ)) c) ∂wpTrace q ρ μ : ℝ) : ℂ)) atTop
      (𝓝 (((∫ c, G c ∂wpTrace q ρ μ) * ∫ c, G c ∂wpTrace q ρ μ : ℝ) : ℂ)) := by
    have h' : Tendsto (fun n : ℕ => ∫ r, f r * f (T^[n] r) ∂wpLaw q ρ μ) atTop
      (𝓝 ((∫ r, f r ∂wpLaw q ρ μ) * ∫ r, f r ∂wpLaw q ρ μ)) := h
    simp only [h1, h2] at h'
    exact_mod_cast h'
  exact (Complex.continuous_re.tendsto _).comp h3

theorem lln_fwd {G : Curve → ℝ} (hG : Continuous G) (hG1 : ∀ c, |G c| ≤ 1) :
    Tendsto (fun m : ℕ => ∫ c, ((∑ k ∈ Finset.range m, G (sc (-(k : ℝ)) c)) / m -
      ∫ c, G c ∂wpTrace q ρ μ) ^ 2 ∂wpTrace q ρ μ) atTop (𝓝 0) := by
  haveI := wpTrace_prob (μ := μ) hq hρ
  refine lln_avg (ξ := fun k c => G (sc (-(k : ℝ)) c)) (fun k => (hG.comp (continuous_sc _)).aestronglyMeasurable)
    (fun _ _ => hG1 _) (fun k => integral_sc hq hρ hG _) (fun j i => ?_) (mixing hq hρ hG hG1)
  have h := integral_sc (μ := μ) hq hρ (G := fun c => G c * G (sc (-(i : ℝ)) c))
    (hG.mul (hG.comp (continuous_sc _))) (-(j : ℝ))
  rw [← h]
  simp only [sc_sc]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  simp only
  rw [show -(j : ℝ) + -(i : ℝ) = -((j + i : ℕ) : ℝ) by push_cast; ring]

theorem lln_bwd {G : Curve → ℝ} (hG : Continuous G) (hG1 : ∀ c, |G c| ≤ 1) :
    Tendsto (fun m : ℕ => ∫ c, ((∑ k ∈ Finset.range m, G (sc (k : ℝ) c)) / m -
      ∫ c, G c ∂wpTrace q ρ μ) ^ 2 ∂wpTrace q ρ μ) atTop (𝓝 0) := by
  haveI := wpTrace_prob (μ := μ) hq hρ
  refine lln_avg (ξ := fun k c => G (sc (k : ℝ) c)) (fun k => (hG.comp (continuous_sc _)).aestronglyMeasurable)
    (fun _ _ => hG1 _) (fun k => integral_sc hq hρ hG _) (fun j i => ?_) (mixing hq hρ hG hG1)
  have h := integral_sc (μ := μ) hq hρ (G := fun c => G c * G (sc (-(i : ℝ)) c))
    (hG.mul (hG.comp (continuous_sc _))) ((j + i : ℕ) : ℝ)
  rw [← h]
  simp only [sc_sc]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  simp only
  rw [show ((j + i : ℕ) : ℝ) + -(i : ℝ) = (j : ℝ) by push_cast; ring, mul_comm]

/-- Reversal symmetry of the stationary trace. -/
theorem wpTrace_symm {H Q : ℕ → Measure Curve} (hdom : AsDom H (wpTrace q ρ μ))
    (hQ : ∀ n, IsProbabilityMeasure (Q n) ∧ (Q n).map invertedReverse = Q n) (hL : uniformlyL2 Q H) :
    (wpTrace q ρ μ).map invertedReverse = wpTrace q ρ μ := by
  haveI := wpTrace_prob (μ := μ) hq hρ
  have hJ := continuous_invertedReverse
  haveI : IsProbabilityMeasure ((wpTrace q ρ μ).map invertedReverse) := prob_map hJ.measurable.aemeasurable
  obtain ⟨N, M, hNM⟩ := hL
  have hM : M < ⊤ := (hNM N le_rfl).choose_spec.2.2.2
  have key {F : Curve → ℝ} (hF : Continuous F) (h0 : ∀ c, 0 ≤ F c) (h1 : ∀ c, F c ≤ 1) :
      ∫ c, F c ∂wpTrace q ρ μ = ∫ c, F (invertedReverse c) ∂wpTrace q ρ μ := by
    have hb (c : Curve) : |F c| ≤ 1 := abs_le.2 ⟨by linarith [h0 c], h1 c⟩
    have hmem {G : Curve → ℝ} (hG : Continuous G) (h0 : ∀ c, 0 ≤ G c) (h1 : ∀ c, G c ≤ 1) :
        ∫ c, G c ∂wpTrace q ρ μ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨integral_nonneg h0, ?_⟩
      have hi : Integrable G (wpTrace q ρ μ) := Integrable.of_bound hG.aestronglyMeasurable 1
        (ae_of_all _ fun c => by rw [Real.norm_of_nonneg (h0 c)]; exact h1 c)
      refine (integral_mono hi (integrable_const 1) h1).trans ?_
      simp
    have hFJ : Continuous fun c => F (invertedReverse c) := hF.comp hJ
    have l1 := lln_fwd (μ := μ) hq hρ (G := fun c => F (invertedReverse c)) hFJ fun c => hb _
    have l2 := lln_bwd (μ := μ) hq hρ hF hb
    have hL2 : ∀ n ≥ N, ∃ f : Curve → ℝ≥0∞, Measurable f ∧ Q n = (H n).withDensity f ∧ ∫⁻ x, (f x) ^ 2 ∂H n ≤ M := by
      intro n hn
      obtain ⟨f, a, b, c, -⟩ := hNM n hn
      exact ⟨f, a, b, c⟩
    have hSJ (k : ℕ) (c : Curve) : invertedReverse (sc (-(k : ℝ)) c) = sc (k : ℝ) (invertedReverse c) := by
      rw [invertedReverse_sc, neg_neg]
    exact means_eq (J := invertedReverse) (F := F) (S := fun k => sc (-(k : ℝ))) (S' := fun k => sc (k : ℝ))
      (E := ∫ c, F c ∂wpTrace q ρ μ) (E' := ∫ c, F (invertedReverse c) ∂wpTrace q ρ μ)
      hdom (fun n => (hQ n).1) hJ (fun n => (hQ n).2) hM hL2 hF h0 h1
      (fun k => continuous_sc _) (fun k => continuous_sc _) hSJ (hmem hF h0 h1)
      (hmem hFJ (fun _ => h0 _) fun _ => h1 _) l1 l2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hJ.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  let C : ℝ := ‖f‖ + 1
  have hC : 0 < C := by positivity
  have hfC (c : Curve) : |f c| ≤ C := (f.norm_coe_le_norm c).trans (by simp [C])
  have h := key (F := fun c => (f c + C) / (2 * C)) (by fun_prop)
    (fun c => div_nonneg (by linarith [neg_abs_le (f c), hfC c]) (by positivity))
    (fun c => (div_le_one (by positivity)).2 (by linarith [le_abs_self (f c), hfC c]))
  have hi1 : Integrable (fun c => f c) (wpTrace q ρ μ) := f.integrable _
  have hi2 : Integrable (fun c => f (invertedReverse c)) (wpTrace q ρ μ) :=
    Integrable.of_bound (f.continuous.comp hJ).aestronglyMeasurable C (ae_of_all _ fun c => hfC _)
  rw [integral_div, integral_div, integral_add hi1 (integrable_const _), integral_add hi2 (integrable_const _)] at h
  have h2 := (div_left_inj' (by positivity : (2 * C) ≠ 0)).1 h
  exact (add_right_cancel h2).symm

end Stationary

end IGBlueprint.Lib.N73_1Fin
