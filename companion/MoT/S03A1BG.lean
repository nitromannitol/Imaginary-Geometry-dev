import MoT.S03A1BF
import MoT.S03F1B

/-!
# A1b, part G: the three families of tests at one scale

`Geo`: base points `t` in a compact set `K` of `X` (the line or the plane), embedded by the isometry `ι`; the function `g` is Lipschitz
near them. `Adm φ`: the profile `φ` at each scale `e^{-s}`, `s ≥ s₀`, around each point of `K` lies in `U`. `tst φ s t`: the test.
Under a field with covariance `lk σ g` the tests of two profiles `a`, `b` and of a ring `χ` form a `Fam`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Window} {g : ℂ → ℂ → ℝ} {σ Λ s₀ B s : ℝ}
  {ι : X → ℂ} {K : Set X} {φ ψ a b χ : ℂ → ℝ}

/-- The symmetric part of `g` at the base points. -/
def Rb (g : ℂ → ℂ → ℝ) (ι : X → ℂ) (t u : X) : ℝ := (g (ι t) (ι u) + g (ι u) (ι t)) / 2

structure Geo (σ : ℝ) (U : Window) (g : ℂ → ℂ → ℝ) (ι : X → ℂ) (K : Set X) (Λ s₀ : ℝ) : Prop where
  iso : Isometry ι
  refl : σ = 0 ∨ ∀ t, star (ι t) = ι t
  σ0 : 0 ≤ σ
  σ1 : σ ≤ 1
  comp : IsCompact K
  cts : Cts U g
  Λ0 : 0 ≤ Λ
  s1 : 1 ≤ s₀
  diam : ∀ t ∈ K, ∀ u ∈ K, Real.log ‖ι t - ι u‖ ≤ Λ
  Rc : ContinuousOn (fun t => Rb g ι t t) K
  Rle : ∀ t ∈ K, ∀ u ∈ K, |Rb g ι t u| ≤ Λ
  lip : ∀ t ∈ K, ∀ u ∈ K, ∀ z ∈ points U, ∀ w ∈ points U, ‖z - ι t‖ ≤ 10 * Real.exp (-s₀) → ‖w - ι u‖ ≤ 10 * Real.exp (-s₀) →
    |sy U g z w - Rb g ι t u| ≤ Λ * (‖z - ι t‖ + ‖w - ι u‖)

/-- The diagonal of `g` at the base points. -/
def Rk (g : ℂ → ℂ → ℝ) (ι : X → ℂ) (K : Set X) : X → ℝ := K.indicator fun t => Rb g ι t t

structure Adm (U : Window) (ι : X → ℂ) (K : Set X) (s₀ : ℝ) (φ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  comp : HasCompactSupport φ
  fits : ∀ t ∈ K, ∀ s ≥ s₀, ∀ z ∈ tsupport φ, ι t + Real.exp (-s) • z ∈ points U

theorem atScale_eq (φ : ℂ → ℝ) (x : ℂ) (s : ℝ) : atScale φ x s = fun w => Real.exp s ^ 2 * φ (Real.exp s • (w - x)) := by
  funext w; unfold atScale; rw [Complex.real_smul]

theorem tsupport_atScale (φ : ℂ → ℝ) (x : ℂ) (s : ℝ) {w : ℂ} (hw : w ∈ tsupport (atScale φ x s)) :
    Real.exp s • (w - x) ∈ tsupport φ := by
  have hc : Continuous fun w : ℂ => Real.exp s • (w - x) := by fun_prop
  have h1 : tsupport (atScale φ x s) ⊆ (fun w : ℂ => Real.exp s • (w - x)) ⁻¹' tsupport φ := by
    refine closure_minimal (fun w hw => subset_tsupport _ ?_) ((isClosed_tsupport φ).preimage hc)
    rw [atScale_eq] at hw
    exact fun h => hw (by simp only [h, mul_zero])
  exact h1 hw

theorem Adm.good (H : Adm U ι K s₀ φ) {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (atScale φ (ι t) s) ∧ HasCompactSupport (atScale φ (ι t) s) ∧
      tsupport (atScale φ (ι t) s) ⊆ points U := by
  have he := Real.exp_pos s
  have hid : ∀ w : ℂ, ι t + Real.exp (-s) • Real.exp s • (w - ι t) = w := fun w => by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, add_sub_cancel]
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · rw [atScale_eq]
    exact contDiff_const.mul (H.smooth.comp ((contDiff_id.sub contDiff_const).const_smul (Real.exp s)))
  · refine HasCompactSupport.intro (K := (fun z : ℂ => ι t + Real.exp (-s) • z) '' tsupport φ)
      (H.comp.isCompact.image (by fun_prop)) fun w hw => ?_
    rw [atScale_eq]
    have : φ (Real.exp s • (w - ι t)) = 0 := image_eq_zero_of_notMem_tsupport fun h => hw ⟨_, h, hid w⟩
    simp only [this, mul_zero]
  · have := H.fits t ht s hs _ (tsupport_atScale φ _ s hw)
    rwa [hid] at this

open Classical in
/-- The test of the profile `φ` at scale `e^{-s}` around `t ∈ K`. -/
def tst (U : Window) (ι : X → ℂ) (K : Set X) (φ : ℂ → ℝ) (s : ℝ) (t : X) : Test U :=
  if t ∈ K then asTest U (atScale φ (ι t) s) else 0

theorem asTest_co {f : ℂ → ℝ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ points U) :
    (asTest U f : ℂ → ℝ) = f :=
  funext (Classical.epsilon_spec (p := fun ψ : Test U => ∀ z, ψ z = f z) ⟨⟨f, hd, hc, hs⟩, fun _ => rfl⟩)

theorem Adm.coe (H : Adm U ι K s₀ φ) {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) : (tst U ι K φ s t : ℂ → ℝ) = atScale φ (ι t) s := by
  obtain ⟨h1, h2, h3⟩ := H.good ht hs
  unfold tst; rw [ite_eq_left ht]; exact asTest_co h1 h2 h3

theorem Adm.meas (H : Adm U ι K s₀ φ) (hι : Continuous ι) (hK : MeasurableSet K) (hs : s₀ ≤ s) :
    Measurable fun p : Fld U × X => p.1 (tst U ι K φ s p.2) := by
  classical
  have h := Lib.N76_1CircleKernel.measurable_guarded_pairing (U := U) hK (f := fun t => atScale φ (ι t) s)
    (fun z => by
      unfold atScale
      exact measurable_const.mul (H.smooth.continuous.measurable.comp (measurable_const.mul (measurable_const.sub hι.measurable))))
    (fun t ht => H.good ht hs)
  have e : (fun p : Fld U × X => p.1 (tst U ι K φ s p.2)) =
      fun p => if p.2 ∈ K then p.1 (asTest U (atScale φ (ι p.2) s)) else 0 := by
    funext p; unfold tst; split_ifs <;> simp
  rw [e]; exact h

theorem Geo.Rm (G : Geo σ U g ι K Λ s₀) : Measurable (Rk g ι K) := by
  classical
  have h := G.Rc.measurable_piecewise (g := (0 : X → ℝ)) continuousOn_const G.comp.measurableSet
  rwa [piecewise_eq_indicator] at h

/-! ## Covariances -/

theorem Prof.refl (h : Prof B φ) : Prof B fun z => φ (star z) := by
  refine ⟨h.toDns.star, fun x hx => ?_⟩
  have := h.pot (star x) (by rwa [norm_star])
  rw [← integral_star fun w => |Real.log ‖star x - w‖| * φ w] at this
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun w => ?_)) this
  simp only [norm_star_sub]

theorem Geo.pair (G : Geo σ U g ι K Λ s₀) (hφ : Adm U ι K s₀ φ) (hψ : Adm U ι K s₀ ψ) (pφ : Dns φ) (pψ : Dns ψ)
    {t u : X} (ht : t ∈ K) (hu : u ∈ K) (hs : s₀ ≤ s) :
    |pair (lk σ (sy U g)) (tst U ι K φ s t) (tst U ι K ψ s u) - ((1 + σ) * s - Lam φ ψ (Real.exp s • (ι t - ι u)) -
      σ * Lam φ (fun z => ψ (star z)) (Real.exp s • (ι t - ι u)) + Rb g ι t u)| ≤ 20 * Λ * Real.exp (-s) := by
  rw [hφ.coe ht hs, hψ.coe hu hs]
  have he := Real.exp_pos (-s)
  have hle : Real.exp (-s) ≤ Real.exp (-s₀) := Real.exp_le_exp.2 (by linarith)
  refine pair_prof pφ pψ (measurable_sy G.cts) (G.refl.imp_right fun h => h u) fun z w hz hw => ?_
  have hz' := pφ.supp z hz
  have hw' := pψ.supp w hw
  have n1 : ‖ι t + Real.exp (-s) • z - ι t‖ = Real.exp (-s) * ‖z‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.le]
  have n2 : ‖ι u + Real.exp (-s) • w - ι u‖ = Real.exp (-s) * ‖w‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.le]
  have m1 : Real.exp (-s) * ‖z‖ ≤ 10 * Real.exp (-s) := by nlinarith
  have m2 : Real.exp (-s) * ‖w‖ ≤ 10 * Real.exp (-s) := by nlinarith
  refine (G.lip t ht u hu _ (hφ.fits t ht s hs z (subset_tsupport _ hz)) _ (hψ.fits u hu s hs w (subset_tsupport _ hw))
    (by rw [n1]; linarith) (by rw [n2]; linarith)).trans ?_
  rw [n1, n2]
  have := mul_le_mul_of_nonneg_left (add_le_add m1 m2) G.Λ0
  linarith

/-- The logarithmic distance cut at `s`. -/
def qd (ι : X → ℂ) (s : ℝ) (t u : X) : ℝ := min s (max 0 (-Real.log ‖ι t - ι u‖))

theorem lams (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (pφ : Prof B φ) (pψ : Prof B ψ) (v : ℂ) :
    (‖v‖ ≤ 90 → |Lam φ ψ v + σ * Lam φ (fun z => ψ (star z)) v| ≤ 2 * B) ∧
    (40 ≤ ‖v‖ → |Lam φ ψ v + σ * Lam φ (fun z => ψ (star z)) v - (1 + σ) * Real.log ‖v‖| ≤ 80 / ‖v‖) := by
  constructor
  · intro hv
    have a1 := lam_near pφ.toDns pψ hv
    have a2 := lam_near pφ.toDns pψ.refl hv
    have hB : 0 ≤ B := (abs_nonneg _).trans a1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [mul_le_mul_of_nonneg_left a2 h0]
  · intro hv
    have a1 := lam_far pφ.toDns pψ.toDns hv
    have a2 := lam_far pφ.toDns pψ.toDns.star hv
    have e : Lam φ ψ v + σ * Lam φ (fun z => ψ (star z)) v - (1 + σ) * Real.log ‖v‖ =
      (Lam φ ψ v - Real.log ‖v‖) + σ * (Lam φ (fun z => ψ (star z)) v - Real.log ‖v‖) := by ring
    have hB : 0 ≤ 40 / ‖v‖ := (abs_nonneg _).trans a1
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]
    have : 80 / ‖v‖ = 40 / ‖v‖ + 40 / ‖v‖ := by ring
    nlinarith [mul_le_mul_of_nonneg_left a2 h0]

/-- `q` against the distance at scale `e^{-s}`. -/
theorem qd_est (G : Geo σ U g ι K Λ s₀) {t u : X} (ht : t ∈ K) (hu : u ∈ K) (htu : t ≠ u) (hs : s₀ ≤ s) :
    Real.log ‖Real.exp s • (ι t - ι u)‖ = s + Real.log ‖ι t - ι u‖ ∧
    (‖Real.exp s • (ι t - ι u)‖ ≤ 40 → s - qd ι s t u ≤ 39 ∧ 1 / 40 ≤ Real.exp (-(s - qd ι s t u))) ∧
    (40 < ‖Real.exp s • (ι t - ι u)‖ → |qd ι s t u + Real.log ‖ι t - ι u‖| ≤ Λ ∧
      1 / ‖Real.exp s • (ι t - ι u)‖ ≤ Real.exp (-(s - qd ι s t u))) := by
  have hr : 0 < ‖ι t - ι u‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => htu (G.iso.injective h))
  have he := Real.exp_pos s
  have hs0 : 0 < s := by linarith [G.s1]
  have hv : ‖Real.exp s • (ι t - ι u)‖ = Real.exp s * ‖ι t - ι u‖ := by rw [norm_smul, Real.norm_of_nonneg he.le]
  have hl : Real.log ‖Real.exp s • (ι t - ι u)‖ = s + Real.log ‖ι t - ι u‖ := by
    rw [hv, Real.log_mul he.ne' hr.ne', Real.log_exp]
  have hv0 : 0 < ‖Real.exp s • (ι t - ι u)‖ := by rw [hv]; positivity
  set l := Real.log ‖ι t - ι u‖ with hldef
  refine ⟨hl, fun h => ?_, fun h => ?_⟩
  · have h1 : s + l ≤ Real.log 40 := by rw [← hl]; exact Real.log_le_log hv0 h
    have h2 : Real.log 40 ≤ 39 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h0 : 0 ≤ Real.log 40 := Real.log_nonneg (by norm_num)
    have h3 : s - Real.log 40 ≤ qd ι s t u := le_min (by linarith) (le_max_of_le_right (by linarith))
    refine ⟨by linarith, ?_⟩
    have h4 : (1 : ℝ) / 40 = Real.exp (-Real.log 40) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [h4]; exact Real.exp_le_exp.2 (by linarith)
  · have h1 : 0 < s + l := by rw [← hl]; exact Real.log_pos (by linarith)
    have hq : qd ι s t u = max 0 (-l) := min_eq_right (max_le hs0.le (by linarith))
    have hd : l ≤ Λ := G.diam t ht u hu
    refine ⟨?_, ?_⟩
    · rw [hq]
      rcases le_total l 0 with h2 | h2
      · rw [max_eq_right (by linarith), neg_add_cancel, abs_zero]; exact G.Λ0
      · rw [max_eq_left (by linarith), zero_add, abs_of_nonneg h2]; exact hd
    · rw [← Real.exp_log hv0, one_div, ← Real.exp_neg, hl, hq]
      exact Real.exp_le_exp.2 (by linarith [le_max_right 0 (-l)])

/-- The process of the tests, multiplied by `lam`. -/
def Yp {Ω : Type} (lam : ℝ) (h : Ω → Fld U) (φ : Test U) (ω : Ω) : ℝ := lam * h ω φ

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} {lam : ℝ}

theorem covK_Yp (hg : Cts U g) (H : IsGauss U (lk σ g) P h) (φ ψ : Test U) :
    covK (Yp lam h) P φ ψ = lam ^ 2 * pair (lk σ (sy U g)) φ ψ := by
  have h1 := (isGauss_iff_gau.1 (isGauss_sy hg H)).cov (ker_lk hg σ) (φ := φ) (ψ := ψ) trivial trivial
  unfold covK
  rw [← h1]
  show cov[fun ω => lam * h ω φ, fun ω => lam * h ω ψ; P] = _
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

theorem gauss_Yp (hg : Cts U g) (H : IsGauss U (lk σ g) P h) : IsGaussianProcess (Yp lam h) P := by
  have h1 := (isGauss_iff_gau.1 (isGauss_sy hg H)).gaussian (ker_lk hg σ)
  exact (h1.comp_right fun φ : Test U => (⟨φ, trivial⟩ : (⊤ : Submodule ℝ (Test U)))).smul fun _ => lam

theorem cent_Yp (hg : Cts U g) (H : IsGauss U (lk σ g) P h) (φ : Test U) : P[Yp lam h φ] = 0 := by
  have h1 := (isGauss_iff_gau.1 (isGauss_sy hg H)).mean (ker_lk hg σ) (φ := φ) trivial
  show ∫ ω, lam * h ω φ ∂P = 0
  rw [integral_const_mul, h1, mul_zero]

theorem meas_Yp (hm : Measurable h) (φ : Test U) : Measurable (Yp lam h φ) := ((measurable_eval φ).comp hm).const_mul lam

end

end MoT.S03A1B
