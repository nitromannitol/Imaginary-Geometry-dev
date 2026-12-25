import IGBlueprint.Lib.N76_1FinRefl
import MoT.S03F1B
import MoT.S10BrA

/-!
# S10, slit field, part a: a distribution is the limit of its smooth averages

`mb ε y`: the radial mollifier of radius `ε` at `y` (moved up if `y` is too close to the line).
`h φ = lim ∫ φ(y) h(mb ε_n y) dy` for every `h` on `ℍ` and every test `φ`, and `(h, y) ↦ h (mb ε y)` is
measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open LQGMetric.MarkovWeyl LQGMetric.MarkovWeyl2 LQGMetric.MarkovWeyl3
open scoped NNReal ENNReal Real Distributions

namespace MoT.S10

/-- The center, moved up. -/
def cl (ε : ℝ) (y : ℂ) : ℂ := ⟨y.re, max y.im (2 * ε)⟩

theorem continuous_cl (ε : ℝ) : Continuous (cl ε) := by
  have h : cl ε = fun y : ℂ => ((y.re : ℝ) : ℂ) + ((max y.im (2 * ε) : ℝ) : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp [cl]
  rw [h]
  exact (Complex.continuous_ofReal.comp Complex.continuous_re).add ((Complex.continuous_ofReal.comp
    (Complex.continuous_im.max continuous_const)).mul continuous_const)

/-- The mollifier at `y`. -/
def mb (ε : ℝ) (y : ℂ) : HTest := asTest hWin fun x => rbump ε (x - cl ε y)

theorem mb_supp {ε : ℝ} (hε : 0 < ε) {c x : ℂ} (hx : rbump ε (x - c) ≠ 0) : x ∈ closedBall c ε := by
  rw [mem_closedBall_iff_norm]
  exact not_lt.1 fun h => hx (rbump_eq_zero hε.le h)

theorem ball_up {ε : ℝ} (hε : 0 < ε) {c : ℂ} (hc : 2 * ε ≤ c.im) : closedBall c ε ⊆ (hWin : Set ℂ) := by
  intro x hx
  show 0 < x.im
  have h := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hx)
  rw [Complex.sub_im] at h
  linarith [(abs_le.1 h).1]

theorem rb_coe {ε : ℝ} (hε : 0 < ε) {c : ℂ} (hc : 2 * ε ≤ c.im) (x : ℂ) :
    asTest hWin (fun x => rbump ε (x - c)) x = rbump ε (x - c) := by
  have hs : tsupport (fun x => rbump ε (x - c)) ⊆ closedBall c ε :=
    closure_minimal (fun x hx => mb_supp hε hx) isClosed_closedBall
  exact asTest_coe ((contDiff_rbump ε).comp (contDiff_id.sub contDiff_const))
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans (ball_up hε hc)) x

theorem cl_im (ε : ℝ) (y : ℂ) : 2 * ε ≤ (cl ε y).im := le_max_right _ _

theorem cl_eq {ε : ℝ} {y : ℂ} (h : 2 * ε ≤ y.im) : cl ε y = y := by
  apply Complex.ext <;> simp [cl, max_eq_left h]

theorem mb_coe {ε : ℝ} (hε : 0 < ε) (y x : ℂ) : mb ε y x = rbump ε (x - cl ε y) := rb_coe hε (cl_im ε y) x

theorem continuous_mb {ε : ℝ} (hε : 0 < ε) (h : HField) : Continuous fun y => h (mb ε y) := by
  have key : ∀ p₀ : ℂ, 2 * ε ≤ p₀.im → ∃ f : ℂ → ℝ, ContinuousAt f p₀ ∧
      ∀ p : ℂ, ‖p - p₀‖ ≤ ε / 2 → 2 * ε ≤ p.im → h (asTest hWin fun x => rbump ε (x - p)) = f p := by
    intro p₀ hp₀
    let K : Compacts ℂ := ⟨closedBall p₀ (3 / 2 * ε), isCompact_closedBall _ _⟩
    have hK : (K : Set ℂ) ⊆ (hWin : Set ℂ) := by
      intro x hx
      show 0 < x.im
      have h := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hx)
      rw [Complex.sub_im] at h
      linarith [(abs_le.1 h).1]
    have hqK : ∀ p : ℂ, closedBall (projB p₀ (ε / 2) p) ε ⊆ (K : Set ℂ) := fun p =>
      closedBall_subset_closedBall' (by
        rw [dist_eq_norm]; linarith [norm_projB_sub_le (half_pos hε) p₀ p])
    have hρ : ∀ y : ℂ, ε < ‖y‖ → rbump ε y = 0 := fun y hy => rbump_eq_zero hε.le hy
    have hc := continuous_transFam (contDiff_rbump ε) hρ hqK (continuous_projB p₀ (ε / 2))
    refine ⟨fun p => h (TestFunction.ofSupportedIn hK (transFam (contDiff_rbump ε) hρ hqK p)),
      ((h.continuous.comp (TestFunction.continuous_ofSupportedIn hK)).comp hc).continuousAt, fun p hp hpi => ?_⟩
    congr 1
    refine TestFunction.ext fun x => ?_
    rw [rb_coe hε hpi]
    show _ = rbump ε (x - projB p₀ (ε / 2) p)
    rw [projB_eq (half_pos hε) hp]
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨f, hf, he⟩ := key (cl ε y₀) (cl_im ε y₀)
  have h1 : ContinuousAt (fun y => f (cl ε y)) y₀ :=
    ContinuousAt.comp (g := f) (f := cl ε) hf (continuous_cl ε).continuousAt
  refine h1.congr ?_
  have h2 := (continuous_cl ε).continuousAt.eventually (closedBall_mem_nhds (cl ε y₀) (half_pos hε))
  filter_upwards [h2] with y hy
  exact (he _ (mem_closedBall_iff_norm.1 hy) (cl_im ε y)).symm

theorem measurable_mb {ε : ℝ} (hε : 0 < ε) : Measurable fun q : ℂ × HField => q.2 (mb ε q.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (y : ℂ) (h : HField) => h (mb ε y))
    (fun h => continuous_mb hε h) (fun _ => S03F1.measurable_eval _)

/-- **A distribution is the limit of its smooth averages.** -/
theorem tendsto_mb (T : HField) (φ : HTest) {e : ℕ → ℝ} (he0 : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, φ y * T (mb (e n) y)) atTop (𝓝 (T φ)) := by
  set Kφ := tsupport (φ : ℂ → ℝ)
  have hKc : IsCompact Kφ := φ.hasCompactSupport
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_cthickening_subset_open (hWin : Opens ℂ).isOpen φ.tsupport_subset
  let K' : Compacts ℂ := ⟨cthickening δ Kφ, hKc.cthickening⟩
  have hK'V : (K' : Set ℂ) ⊆ (hWin : Set ℂ) := hδV
  obtain ⟨R, hR0⟩ := hKc.isBounded.subset_closedBall 0
  have hR : ∀ y, R < ‖y‖ → φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => by
    have := hR0 h; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hφs : ∀ y, φ y ≠ 0 → y ∈ Kφ := fun y hy => subset_tsupport _ hy
  have him : ∀ y ∈ Kφ, δ / 2 ≤ y.im := by
    intro y hy
    by_contra hlt
    have h0 : 0 < y.im := φ.tsupport_subset hy
    have h1 : (⟨y.re, 0⟩ : ℂ) ∈ cthickening δ Kφ := mem_cthickening_of_dist_le _ y δ Kφ hy (by
      rw [dist_eq_norm]
      have e : (⟨y.re, 0⟩ : ℂ) - y = ((-y.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h0]
      linarith)
    have h2 : (0 : ℝ) < (⟨y.re, 0⟩ : ℂ).im := hδV h1
    exact lt_irrefl _ h2
  let L : 𝓓^{⊤}_{K'}(ℂ, ℝ) →L[ℝ] ℝ := T.comp (TestFunction.ofSupportedInCLM ℝ hK'V)
  have hqK : ∀ t : ℂ, closedBall (projB 0 δ t) R ⊆ (ballK0 (R + δ) : Set ℂ) := fun t =>
    closedBall_subset_closedBall' (by
      have := norm_projB_sub_le hδ 0 t; rw [sub_zero] at this; rw [dist_zero_right]; linarith)
  have hGs : ∀ t, Function.support (fun x => φ (x - projB 0 δ t)) ⊆ (K' : Set ℂ) :=
    fun t x hx => mem_cthickening_of_dist_le x (x - projB 0 δ t) δ Kφ (hφs _ hx) (by
      rw [dist_eq_norm, sub_sub_cancel]
      simpa using norm_projB_sub_le hδ 0 t)
  let G : ℂ → 𝓓^{⊤}_{K'}(ℂ, ℝ) := fun t => ContDiffMapSupportedIn.of_support_subset
    (φ.contDiff.comp (contDiff_id.sub contDiff_const)) (hGs t)
  have hGc : Continuous G := continuous_of_congr
    (continuous_transFam φ.contDiff hR hqK (continuous_projB 0 δ)) fun t x => rfl
  let c : ℂ → ℝ := fun t => L (G t)
  have hc : Continuous c := L.continuous.comp hGc
  have hc0 : c 0 = T φ := by
    show T (TestFunction.ofSupportedIn hK'V (G 0)) = T φ
    congr 1
    refine TestFunction.ext fun x => ?_
    show φ (x - projB 0 δ 0) = φ x
    rw [projB_eq hδ (by simpa using hδ.le), sub_zero]
  have key : ∀ ε, 0 < ε → ε ≤ δ / 4 → ∫ y, φ y * T (mb ε y) = ∫ t, rbump ε t * c t := by
    intro ε hε hε4
    have hεδ : ε ≤ δ := by linarith
    obtain ⟨FA, hFA, IA, hIA, hLA⟩ := exists_conv_pairing_on (K' := K') (contDiff_rbump ε)
      (S := ε) (fun x hx => rbump_eq_zero hε.le hx) hR φ.continuous (fun y x hyx => by
        have h1 := hφs y (left_ne_zero_of_mul hyx)
        have h2 : ‖x - y‖ ≤ ε :=
          not_lt.1 fun h => right_ne_zero_of_mul hyx (rbump_eq_zero hε.le h)
        exact mem_cthickening_of_dist_le x y δ Kφ h1 (by rw [dist_eq_norm]; linarith))
    obtain ⟨FB, hFB, IB, hIB, hLB⟩ := exists_conv_pairing_on (K' := K') φ.contDiff
      (R := ε) hR (fun y hy => rbump_eq_zero hε.le hy) (continuous_rbump ε) (fun t x htx => by
        have h1 : ‖t‖ ≤ ε :=
          not_lt.1 fun h => left_ne_zero_of_mul htx (rbump_eq_zero hε.le h)
        have h2 := hφs _ (right_ne_zero_of_mul htx)
        exact mem_cthickening_of_dist_le x (x - t) δ Kφ h2 (by
          rw [dist_eq_norm, sub_sub_cancel]; linarith))
    have hIAB : IA = IB := ContDiffMapSupportedIn.ext fun x => by
      rw [hIA, hIB]
      have := integral_sub_left_eq_self (fun t => rbump ε t * φ (x - t)) (volume : Measure ℂ) x
      simp only [sub_sub_cancel] at this
      rw [← this]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    have hA : ∀ y, L (FA y) = φ y * T (mb ε y) := by
      intro y
      by_cases hy : φ y = 0
      · have : FA y = 0 := ContDiffMapSupportedIn.ext fun x => by rw [hFA, hy, zero_mul]; rfl
        rw [this, map_zero, hy, zero_mul]
      · rw [← smul_eq_mul, ← map_smul]
        show T (TestFunction.ofSupportedIn hK'V (FA y)) = _
        congr 1
        refine TestFunction.ext fun x => ?_
        show FA y x = φ y * mb ε y x
        rw [hFA, mb_coe hε, cl_eq (by linarith [him y (hφs y hy)])]
    have hB : ∀ t, L (FB t) = rbump ε t * c t := by
      intro t
      by_cases ht : ‖t‖ ≤ ε
      · have hp : projB 0 δ t = t := projB_eq hδ (by rw [sub_zero]; linarith)
        have : FB t = rbump ε t • G t := ContDiffMapSupportedIn.ext fun x => by
          rw [hFB]
          show _ = rbump ε t * φ (x - projB 0 δ t)
          rw [hp]
        rw [this, map_smul, smul_eq_mul]
      · have h0 := rbump_eq_zero hε.le (not_le.1 ht)
        have : FB t = 0 := ContDiffMapSupportedIn.ext fun x => by rw [hFB, h0, zero_mul]; rfl
        rw [this, map_zero, h0, zero_mul]
    calc ∫ y, φ y * T (mb ε y) = ∫ y, L (FA y) :=
          integral_congr_ae (Eventually.of_forall fun y => (hA y).symm)
      _ = L IB := by rw [← hLA, hIAB]
      _ = ∫ t, rbump ε t * c t := by rw [hLB]; exact integral_congr_ae (Eventually.of_forall hB)
  rw [← hc0, Metric.tendsto_atTop]
  intro η hη
  obtain ⟨ε₀, hε₀, hcε⟩ := Metric.continuous_iff.mp hc 0 (η / 2) (half_pos hη)
  have hev : ∀ᶠ n in atTop, e n < min (ε₀ / 2) (δ / 4) :=
    he.eventually (gt_mem_nhds (lt_min (by positivity) (by positivity)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn => ?_⟩
  have hlt := hn₀ n hn
  have hε := he0 n
  have hεle : e n ≤ ε₀ / 2 := (hlt.trans_le (min_le_left _ _)).le
  rw [key (e n) hε (hlt.trans_le (min_le_right _ _)).le]
  have hint : Integrable fun t => rbump (e n) t * c t :=
    integrable_of_vanish ((continuous_rbump (e n)).mul hc) (r := e n) fun t ht => by
      rw [rbump_eq_zero hε.le ht, zero_mul]
  have hiρ : Integrable (rbump (e n)) :=
    integrable_of_vanish (continuous_rbump (e n)) (r := e n) fun t ht => rbump_eq_zero hε.le ht
  have e1 : (∫ t, rbump (e n) t * c t) - c 0 = ∫ t, rbump (e n) t * (c t - c 0) := by
    simp_rw [mul_sub]
    rw [integral_sub hint (hiρ.mul_const _), integral_mul_const, integral_rbump hε, one_mul]
  rw [dist_eq_norm, e1]
  refine lt_of_le_of_lt ?_ (half_lt_self hη)
  calc ‖∫ t, rbump (e n) t * (c t - c 0)‖ ≤ ∫ t, rbump (e n) t * (η / 2) := by
        refine norm_integral_le_of_norm_le (hiρ.mul_const _) (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (rbump_nonneg (e n) t)]
        by_cases ht : ‖t‖ ≤ e n
        · refine mul_le_mul_of_nonneg_left ?_ (rbump_nonneg (e n) t)
          have := hcε t (by rw [dist_zero_right]; linarith)
          rw [Real.norm_eq_abs, ← Real.dist_eq]; exact this.le
        · rw [rbump_eq_zero hε.le (not_le.1 ht), zero_mul, zero_mul]
    _ = η / 2 := by rw [integral_mul_const, integral_rbump hε, one_mul]

end MoT.S10
