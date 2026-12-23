import IGBlueprint.Lib.N68_4FinBox
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Node 68.4: conformal maps keep the winding of a pair of paths

`ratio_log`: on an open convex set the quotient `(φ z - φ w) / (z - w)` of an injective holomorphic function has a continuous logarithm in both variables.
`box_conf`: such a map keeps the winding, also for paths on the closed disc if the map is continuous there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

variable {P P' Q Q' : ℝ → ℂ} {a b c d m : ℝ}

/-- An injective holomorphic function has no critical point. -/
theorem deriv_ne {S : Set ℂ} (hS : IsOpen S) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ S) (hi : InjOn φ S) {z : ℂ} (hz : z ∈ S) : deriv φ z ≠ 0 :=
  QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hS hφ hi hz

/-- **The logarithm of the difference quotient.** -/
theorem ratio_log {S : Set ℂ} (hS : IsOpen S) (hc : Convex ℝ S) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ S) (hi : InjOn φ S) :
    ∃ L : ℂ × ℂ → ℂ, ContinuousOn L (S ×ˢ S) ∧ ∀ z ∈ S, ∀ w ∈ S, φ z - φ w = (z - w) * Complex.exp (L (z, w)) := by
  have hd : ContinuousOn (deriv φ) S := (hφ.deriv hS).continuousOn
  have hseg : ∀ z ∈ S, ∀ w ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, w + t * (z - w) ∈ S := fun z hz w hw t ht => by
    have := hc hw hz (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert this using 1
    simp only [Complex.real_smul]; push_cast; ring
  set G : ℂ × ℂ → ℂ := fun p => ∫ t in (0 : ℝ)..1, deriv φ (p.2 + t * (p.1 - p.2)) with hG
  have hGc : ContinuousOn G (S ×ˢ S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (Function.uncurry fun (p : (S ×ˢ S : Set (ℂ × ℂ))) (t : ℝ) => deriv φ (p.1.2 + (cl 0 1 t : ℝ) * (p.1.1 - p.1.2))) := by
      refine hd.comp_continuous ?_ fun x => hseg _ x.1.2.1 _ x.1.2.2 _ (cl_mem zero_le_one _)
      have := cl_cont (a := 0) (b := 1)
      fun_prop
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume) h1 0 1).congr fun p => ?_
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [cl_of ht]
  have hGe : ∀ z ∈ S, ∀ w ∈ S, φ z - φ w = (z - w) * G (z, w) := fun z hz w hw => by
    have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => φ (w + t * (z - w))) (deriv φ (w + t * (z - w)) * (z - w)) t := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have h2 := (hφ.differentiableAt (hS.mem_nhds (hseg z hz w hw t ht))).hasDerivAt
      have h3 : HasDerivAt (fun t : ℝ => w + (t : ℂ) * (z - w)) (z - w) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - w) |>.const_add w
      exact h2.comp t h3
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact (hd.comp (by fun_prop) fun t ht => hseg z hz w hw t ht).mul continuousOn_const))
    rw [intervalIntegral.integral_mul_const] at h2
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, add_sub_cancel] at h2
    rw [← h2, hG, mul_comm]
  have hG0 : ∀ p ∈ S ×ˢ S, G p ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩ h0
    by_cases h : z = w
    · subst h
      have : G (z, z) = deriv φ z := by simp [hG]
      exact deriv_ne hS hφ hi hz (this ▸ h0)
    · have h1 := hGe z hz w hw
      rw [h0, mul_zero, sub_eq_zero] at h1
      exact h (hi hz hw h1)
  obtain ⟨L, h1, h2⟩ := log_open (hS.prod hS) (hc.prod hc) hGc hG0
  exact ⟨L, h1, fun z hz w hw => by rw [h2 _ ⟨hz, hw⟩, hGe z hz w hw]⟩

/-- A conformal map of an open convex set keeps the winding. -/
theorem box_inj {S : Set ℂ} (hS : IsOpen S) (hc : Convex ℝ S) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ S) (hi : InjOn φ S) (h : Gd P a b Q c d)
    (hP : MapsTo P (Icc a b) S) (hQ : MapsTo Q (Icc c d) S) :
    Gd (φ ∘ P) a b (φ ∘ Q) c d ∧ box (φ ∘ P) a b (φ ∘ Q) c d = box P a b Q c d := by
  obtain ⟨L, h1, h2⟩ := ratio_log hS hc hφ hi
  have h' : Gd (φ ∘ P) a b (φ ∘ Q) c d := ⟨h.hab, h.hcd, hφ.continuousOn.comp h.cP hP, hφ.continuousOn.comp h.cQ hQ,
    fun t ht e => h.p0 t ht (hi (hP (left_mem_Icc.2 h.hab)) (hQ ht) e), fun t ht e => h.p1 t ht (hi (hP (right_mem_Icc.2 h.hab)) (hQ ht) e),
    fun s hs e => h.q0 s hs (hi (hP hs) (hQ (left_mem_Icc.2 h.hcd)) e), fun s hs e => h.q1 s hs (hi (hP hs) (hQ (right_mem_Icc.2 h.hcd)) e)⟩
  refine ⟨h', box_ratio (L := fun p => L (P p.1, Q p.2)) h h' (h1.comp ((h.cP.comp continuousOn_fst fun p hp => hp.1).prodMk
    (h.cQ.comp continuousOn_snd fun p hp => hp.2)) fun p hp => ⟨hP hp.1, hQ hp.2⟩) ?_ ?_ ?_ ?_⟩
  · exact fun s hs => h2 _ (hP hs) _ (hQ (left_mem_Icc.2 h.hcd))
  · exact fun s hs => h2 _ (hP hs) _ (hQ (right_mem_Icc.2 h.hcd))
  · exact fun t ht => h2 _ (hP (left_mem_Icc.2 h.hab)) _ (hQ ht)
  · exact fun t ht => h2 _ (hP (right_mem_Icc.2 h.hab)) _ (hQ ht)

theorem Nz.low {γ : ℝ → ℂ} (h : Nz γ a b) : ∃ ε > 0, ∀ t ∈ Icc a b, ε ≤ ‖γ t‖ := by
  rcases (Icc a b).eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, by simp [h0]⟩
  · obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn h0 h.1.norm
    exact ⟨_, norm_pos_iff.2 (h.2 t ht), fun s hs => hm hs⟩

/-- **Stability**: a uniform bound for the changes. -/
theorem box_stable (h : Gd P a b Q c d) : ∃ ε > 0, ∀ P' Q' : ℝ → ℂ, ContinuousOn P' (Icc a b) → ContinuousOn Q' (Icc c d) →
    (∀ s ∈ Icc a b, ‖P' s - P s‖ < ε) → (∀ t ∈ Icc c d, ‖Q' t - Q t‖ < ε) → Gd P' a b Q' c d ∧ box P' a b Q' c d = box P a b Q c d := by
  obtain ⟨e1, p1, h1⟩ := h.n1.low
  obtain ⟨e2, p2, h2⟩ := h.n2.low
  obtain ⟨e3, p3, h3⟩ := h.n3.low
  obtain ⟨e4, p4, h4⟩ := h.n4.low
  set e := min (min e1 e2) (min e3 e4) with he
  have hp : 0 < e := lt_min (lt_min p1 p2) (lt_min p3 p4)
  have l1 : e ≤ e1 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : e ≤ e2 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : e ≤ e3 := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : e ≤ e4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e / 2, half_pos hp, fun P' Q' hP hQ k1 k2 => ?_⟩
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, ‖(P' s - Q' t) - (P s - Q t)‖ < e := fun s hs t ht => by
    have := norm_sub_le (P' s - P s) (Q' t - Q t)
    rw [show (P' s - Q' t) - (P s - Q t) = (P' s - P s) - (Q' t - Q t) by ring]
    linarith [k1 s hs, k2 t ht]
  exact box_near h hP hQ (fun s hs => (key s hs c (left_mem_Icc.2 h.hcd)).trans_le (l1.trans (h1 s hs)))
    (fun s hs => (key s hs d (right_mem_Icc.2 h.hcd)).trans_le (l3.trans (h3 s hs)))
    (fun t ht => (key a (left_mem_Icc.2 h.hab) t ht).trans_le (l4.trans (h4 t ht)))
    (fun t ht => (key b (right_mem_Icc.2 h.hab) t ht).trans_le (l2.trans (h2 t ht)))

/-- **The closed disc.** -/
theorem box_conf {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hi : InjOn φ (ball 0 1)) (hc : ContinuousOn φ (closedBall 0 1))
    (hP : ContinuousOn P (Icc a b)) (hQ : ContinuousOn Q (Icc c d)) (mP : MapsTo P (Icc a b) (closedBall 0 1)) (mQ : MapsTo Q (Icc c d) (closedBall 0 1))
    (h : Gd (φ ∘ P) a b (φ ∘ Q) c d) : Gd P a b Q c d ∧ box (φ ∘ P) a b (φ ∘ Q) c d = box P a b Q c d := by
  have h0 : Gd P a b Q c d := ⟨h.hab, h.hcd, hP, hQ, fun t ht e => h.p0 t ht (congrArg φ e), fun t ht e => h.p1 t ht (congrArg φ e),
    fun s hs e => h.q0 s hs (congrArg φ e), fun s hs e => h.q1 s hs (congrArg φ e)⟩
  refine ⟨h0, ?_⟩
  obtain ⟨e1, p1, h1⟩ := box_stable h
  obtain ⟨e2, p2, h2⟩ := box_stable h0
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hc) e1 p1
  set r : ℝ := min (min δ e2) 1 / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min (lt_min hδ p2) one_pos)
  have hr1 : r < 1 := by have := min_le_right (min δ e2) 1; linarith
  have hrδ : r < δ := by have := (min_le_left (min δ e2) 1).trans (min_le_left _ _); linarith
  have hre : r < e2 := by have := (min_le_left (min δ e2) 1).trans (min_le_right _ _); linarith
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, ((1 - r : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg z]
  have hdist : ∀ z ∈ closedBall (0 : ℂ) 1, ‖((1 - r : ℝ) : ℂ) * z - z‖ ≤ r := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [show ((1 - r : ℝ) : ℂ) * z - z = ((-r : ℝ) : ℂ) * z by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr0]
    nlinarith [norm_nonneg z]
  have cP : ContinuousOn (fun s => ((1 - r : ℝ) : ℂ) * P s) (Icc a b) := continuousOn_const.mul hP
  have cQ : ContinuousOn (fun s => ((1 - r : ℝ) : ℂ) * Q s) (Icc c d) := continuousOn_const.mul hQ
  obtain ⟨g2, b2⟩ := h2 _ _ cP cQ (fun s hs => (hdist _ (mP hs)).trans_lt hre) (fun s hs => (hdist _ (mQ hs)).trans_lt hre)
  obtain ⟨g3, b3⟩ := box_inj isOpen_ball (convex_ball _ _) hφ hi g2 (fun s hs => hin _ (mP hs)) (fun s hs => hin _ (mQ hs))
  obtain ⟨g1, b1⟩ := h1 _ _ g3.cP g3.cQ (fun s hs => by
      have := hu _ (ball_subset_closedBall (hin _ (mP hs))) _ (mP hs) (by rw [dist_eq_norm]; exact (hdist _ (mP hs)).trans_lt hrδ)
      rwa [dist_eq_norm] at this) (fun s hs => by
      have := hu _ (ball_subset_closedBall (hin _ (mQ hs))) _ (mQ hs) (by rw [dist_eq_norm]; exact (hdist _ (mQ hs)).trans_lt hrδ)
      rwa [dist_eq_norm] at this)
  rw [← b1, b3, b2]

end IGBlueprint.Lib.N68_4Fin
