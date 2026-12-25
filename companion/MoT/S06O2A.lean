import MoT.S06O2Def

/-!
# O2, part A: tests of the form `f(x) q(y)` and their pairing with a distribution
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S06O2

/-! ## Horizontal and vertical factors -/

/-- Smooth with compact support. -/
structure Hor (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  cpt : HasCompactSupport f

/-- Smooth, zero near the edges of `(0, π)` and outside. -/
structure Ver (q : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  edge : ∃ a : ℝ, 0 < a ∧ ∀ y, y < a ∨ π - a < y → q y = 0

theorem mem_strip {z : ℂ} : z ∈ points quantumStrip ↔ 0 < z.im ∧ z.im < π := by
  have h : IsOpen stripArea := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  show z ∈ interior stripArea ↔ _
  rw [h.interior_eq]; rfl

theorem points_strip : points quantumStrip = stripArea := by ext z; exact mem_strip

theorem Hor.exists_bound {f : ℝ → ℝ} (hf : Hor f) : ∃ R : ℝ, 0 < R ∧ ∀ x, R < |x| → f x = 0 := by
  obtain ⟨R, hR⟩ := hf.cpt.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR h
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  exact absurd (this.trans (le_max_left _ _)) (not_le.2 hx)

/-- The closed rectangle `[-R,R] × [a, π - a]`. -/
def rect (R a : ℝ) : TopologicalSpace.Compacts ℂ :=
  ⟨Icc (-R) R ×ℂ Icc a (π - a), isCompact_Icc.reProdIm isCompact_Icc⟩

theorem mem_rect {R a : ℝ} {z : ℂ} : z ∈ rect R a ↔ |z.re| ≤ R ∧ a ≤ z.im ∧ z.im ≤ π - a := by
  show z ∈ Icc (-R) R ×ℂ Icc a (π - a) ↔ _
  rw [Complex.mem_reProdIm, mem_Icc, mem_Icc, abs_le]

theorem rect_sub {R a : ℝ} (ha : 0 < a) : ((rect R a : TopologicalSpace.Compacts ℂ) : Set ℂ) ⊆ quantumStrip :=
  fun z hz => mem_strip.2 (by have := mem_rect.1 hz; constructor <;> linarith)

theorem exists_prodTest {f q : ℝ → ℝ} (hf : Hor f) (hq : Ver q) :
    ∃ φ : Test quantumStrip, ∀ z, φ z = f z.re * q z.im := by
  obtain ⟨R, -, hR⟩ := hf.exists_bound
  obtain ⟨a, ha, hqa⟩ := hq.edge
  have hz : ∀ z, z ∉ rect R a → f z.re * q z.im = 0 := fun z h => by
    rw [mem_rect, not_and_or, not_and_or, not_le, not_le, not_le] at h
    rcases h with h | h
    · rw [hR _ h, zero_mul]
    · rw [hqa _ h, mul_zero]
  have hs : ContDiff ℝ ∞ fun z : ℂ => f z.re * q z.im :=
    (hf.smooth.comp Complex.reCLM.contDiff).mul (hq.smooth.comp Complex.imCLM.contDiff)
  exact ⟨TestFunction.ofSupportedIn (rect_sub ha) (ContDiffMapSupportedIn.of_support_subset hs
    (fun z h => by_contra fun h' => h (hz z h'))), fun z => rfl⟩

theorem prodTest_apply {f q : ℝ → ℝ} (hf : Hor f) (hq : Ver q) (z : ℂ) : prodTest f q z = f z.re * q z.im :=
  Classical.epsilon_spec (p := fun φ : Test quantumStrip => ∀ z, φ z = f z.re * q z.im) (exists_prodTest hf hq) z

theorem test_ext {U : Window} {φ ψ : Test U} (h : ∀ z, φ z = ψ z) : φ = ψ := TestFunction.ext h

theorem Hor.sub {f g : ℝ → ℝ} (hf : Hor f) (hg : Hor g) : Hor fun x => f x - g x :=
  ⟨hf.smooth.sub hg.smooth, hf.cpt.sub hg.cpt⟩

theorem Ver.sub {q r : ℝ → ℝ} (hq : Ver q) (hr : Ver r) : Ver fun y => q y - r y := by
  obtain ⟨a, ha, h1⟩ := hq.edge
  obtain ⟨b, hb, h2⟩ := hr.edge
  refine ⟨hq.smooth.sub hr.smooth, min a b, lt_min ha hb, fun y hy => ?_⟩
  have h3 := min_le_left a b
  have h4 := min_le_right a b
  rw [h1 y (hy.imp (fun h => by linarith) fun h => by linarith),
    h2 y (hy.imp (fun h => by linarith) fun h => by linarith), sub_zero]

theorem prodTest_sub_left {f g q : ℝ → ℝ} (hf : Hor f) (hg : Hor g) (hq : Ver q) :
    prodTest (fun x => f x - g x) q = prodTest f q - prodTest g q :=
  test_ext fun z => by
    rw [prodTest_apply (hf.sub hg) hq, sub_mul, ← prodTest_apply hf hq, ← prodTest_apply hg hq]; rfl

theorem prodTest_sub_right {f q r : ℝ → ℝ} (hf : Hor f) (hq : Ver q) (hr : Ver r) :
    prodTest f (fun y => q y - r y) = prodTest f q - prodTest f r :=
  test_ext fun z => by
    rw [prodTest_apply hf (hq.sub hr), mul_sub, ← prodTest_apply hf hq, ← prodTest_apply hf hr]; rfl

/-! ## Families of tests -/

theorem exists_cutoff (R : ℝ) (hR : 0 < R) : ∃ θ : ContDiffBump (0 : ℝ), θ.rIn = R ∧ θ.rOut = R + 1 :=
  ⟨⟨R, R + 1, hR, by linarith⟩, rfl, rfl⟩

/-- A smooth family of tests in the horizontal variable. -/
structure Fam (Φ : ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry Φ)
  cpt : ∀ S : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ s, |s| ≤ S → ∀ x, R < |x| → Φ s x = 0

theorem Fam.hor {Φ : ℝ → ℝ → ℝ} (h : Fam Φ) (s : ℝ) : Hor (Φ s) := by
  refine ⟨h.smooth.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  obtain ⟨R, -, hR⟩ := h.cpt |s|
  exact HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx =>
    hR s le_rfl x (by simpa using hx)

/-- The kernel on `ℂ × ℂ` behind a family: the parameter is `Re ξ`, cut off at `|Re ξ| ≤ S`, `|Im ξ| ≤ 1`. -/
theorem fam_kernel {Φ : ℝ → ℝ → ℝ} (h : Fam Φ) {q : ℝ → ℝ} (hq : Ver q) (S : ℝ) (hS : 0 < S) :
    ∃ (R a : ℝ) (_ : 0 < a) (k : ℂ → ℂ → ℝ), ContDiff ℝ ∞ (Function.uncurry k) ∧
      (∀ ξ x, x ∉ rect R a → k ξ x = 0) ∧
      (∀ i : ℕ, ∃ C, ∀ ξ x, ‖iteratedFDeriv ℝ i (k ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ i) ∧
      ∀ ξ : ℂ, |ξ.re| ≤ S → |ξ.im| ≤ 1 → ∀ x, k ξ x = prodTest (Φ ξ.re) q x := by
  obtain ⟨θ, h1, h2⟩ := exists_cutoff S hS
  obtain ⟨η, h3, h4⟩ := exists_cutoff 1 one_pos
  obtain ⟨R, -, hR⟩ := h.cpt (S + 1)
  obtain ⟨a, ha, hqa⟩ := hq.edge
  let k : ℂ → ℂ → ℝ := fun ξ x => θ ξ.re * η ξ.im * (Φ ξ.re x.re * q x.im)
  have hθ : ∀ s : ℝ, S + 1 < |s| → θ s = 0 := fun s hs => θ.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, h2]; exact hs.le)
  have hη : ∀ s : ℝ, 2 < |s| → η s = 0 := fun s hs => η.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, h4]; linarith)
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := by
    have e1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have e2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    have e3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have e4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    exact ((θ.contDiff.comp e1).mul (η.contDiff.comp e2)).mul
      ((h.smooth.comp (e1.prodMk e3)).mul (hq.smooth.comp e4))
  have hz : ∀ ξ x, x ∉ rect R a → k ξ x = 0 := fun ξ x hx => by
    rw [mem_rect, not_and_or, not_and_or, not_le, not_le, not_le] at hx
    show θ ξ.re * η ξ.im * (Φ ξ.re x.re * q x.im) = 0
    rcases hx with hx | hx
    · by_cases hs : |ξ.re| ≤ S + 1
      · rw [hR _ hs _ hx, zero_mul, mul_zero]
      · rw [hθ _ (not_le.1 hs), zero_mul, zero_mul]
    · rw [hqa _ hx, mul_zero, mul_zero]
  refine ⟨R, a, ha, k, hk, hz, fun i => ?_, fun ξ hξ hξ' x => ?_⟩
  · have hc : HasCompactSupport (Function.uncurry k) := by
      refine HasCompactSupport.intro
        (((isCompact_Icc (a := -(S + 1)) (b := S + 1)).reProdIm (isCompact_Icc (a := -2) (b := 2))).prod
          (rect R a).isCompact) fun p hp => ?_
      by_cases h5 : p.2 ∈ rect R a
      · have h6 : p.1 ∉ Icc (-(S + 1)) (S + 1) ×ℂ Icc (-2) 2 := fun h7 => hp ⟨h7, h5⟩
        rw [Complex.mem_reProdIm, mem_Icc, mem_Icc, ← abs_le, ← abs_le, not_and_or, not_le, not_le] at h6
        show θ p.1.re * η p.1.im * _ = 0
        rcases h6 with h6 | h6
        · rw [hθ _ h6, zero_mul, zero_mul]
        · rw [hη _ h6, mul_zero, zero_mul]
      · exact hz p.1 p.2 h5
    obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (hk.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    refine ⟨C, fun ξ x => (InteractingSLE.Sobolev.norm_iteratedFDeriv_kernel_le hk i ξ x).trans
      ((hC (ξ, x)).trans ?_)⟩
    exact le_mul_of_one_le_right ((norm_nonneg _).trans (hC (ξ, x)))
      (one_le_pow₀ (by linarith [norm_nonneg ξ]))
  · rw [prodTest_apply (h.hor _) hq]
    show θ ξ.re * η ξ.im * _ = _
    rw [θ.one_of_mem_closedBall (by simpa [h1] using hξ), η.one_of_mem_closedBall (by simpa [h3] using hξ'),
      one_mul, one_mul]

/-- The pairing depends continuously on the parameter. -/
theorem continuous_fam {Φ : ℝ → ℝ → ℝ} (hΦ : Fam Φ) {q : ℝ → ℝ} (hq : Ver q) (h : Fld quantumStrip) :
    Continuous fun s => h (prodTest (Φ s) q) := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  obtain ⟨R, a, ha, k, hk, hkz, -, he⟩ := fam_kernel hΦ hq (|s₀| + 1) (by positivity)
  let T : ℂ → ℝ := fun ξ => h (TestFunction.ofSupportedIn (rect_sub ha) (InteractingSLE.Sobolev.kernelIn hk hkz ξ))
  have hT : Continuous T := (InteractingSLE.Sobolev.restrictIn h (rect_sub ha)).continuous.comp
    (InteractingSLE.Sobolev.continuous_kernelIn hk hkz)
  refine (hT.comp Complex.continuous_ofReal).continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds s₀ one_pos] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have h1 : |s| ≤ |s₀| + 1 := by
    have := abs_sub_abs_le_abs_sub s s₀
    linarith
  show h _ = h _
  congr 1
  exact test_ext fun z => he (s : ℂ) (by simpa using h1) (by simp) z

/-- A weight on the imaginary axis, of mass one. -/
def side : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem side_zero {t : ℝ} (ht : 1 / 2 < |t|) : side.normed volume t = 0 := by
  have h : t ∉ Function.support (side.normed volume) := by
    rw [side.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]; exact ht.le
  exact Function.notMem_support.1 h

theorem integral_side (F : ℝ → ℝ) : ∫ ξ : ℂ, F ξ.re * side.normed volume ξ.im = ∫ s, F s := by
  have h := (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding (fun ξ : ℂ => F ξ.re * side.normed volume ξ.im)
  rw [← h]
  show ∫ p : ℝ × ℝ, F p.1 * side.normed volume p.2 = _
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul F (side.normed volume), side.integral_normed, mul_one]

theorem fubini_aux {Φ : ℝ → ℝ → ℝ} (hΦ : Fam Φ) {q : ℝ → ℝ} (hq : Ver q) {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun z : ℂ => (∫ s, g s * Φ s z.re) * q z.im) ∧
      ∀ (h : Fld quantumStrip) (ψ : Test quantumStrip), (∀ z, ψ z = (∫ s, g s * Φ s z.re) * q z.im) →
        ∫ s, g s * h (prodTest (Φ s) q) = h ψ := by
  obtain ⟨S₀, hS₀⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  set S := max S₀ 1
  have hS : 0 < S := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hgS : ∀ s, S < |s| → g s = 0 := fun s hs => image_eq_zero_of_notMem_tsupport fun h' => by
    have := hS₀ h'
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    exact absurd (this.trans (le_max_left _ _)) (not_le.2 hs)
  obtain ⟨R, a, ha, k, hk, hkz, hbd, he⟩ := fam_kernel hΦ hq S hS
  let w : ℂ → ℝ := fun ξ => g ξ.re * side.normed volume ξ.im
  have hwc : Continuous w := (hg.comp Complex.continuous_re).mul
    (side.continuous_normed.comp Complex.continuous_im)
  have hw0 : ∀ ξ : ℂ, w ξ ≠ 0 → |ξ.re| ≤ S ∧ |ξ.im| ≤ 1 := fun ξ hξ => by
    constructor <;> by_contra h'
    · exact hξ (by simp only [w]; rw [hgS _ (not_le.1 h'), zero_mul])
    · exact hξ (by simp only [w]; rw [side_zero (by linarith [not_le.1 h']), mul_zero])
  have hwi : ∀ m : ℕ, Integrable fun ξ => (1 + ‖ξ‖) ^ m * w ξ := fun m => by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro
      ((isCompact_Icc (a := -S) (b := S)).reProdIm (isCompact_Icc (a := -1) (b := 1))) fun ξ hξ => ?_
    by_contra h'
    have := hw0 ξ (right_ne_zero_of_mul h')
    exact hξ (Complex.mem_reProdIm.2 ⟨abs_le.1 this.1, abs_le.1 this.2⟩)
  have hval : ∀ z : ℂ, (∫ ξ, w ξ * k ξ z) = (∫ s, g s * Φ s z.re) * q z.im := fun z => by
    rw [← integral_mul_const, ← integral_side]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    by_cases h0 : w ξ = 0
    · have h1 : g ξ.re * Φ ξ.re z.re * q z.im * side.normed volume ξ.im = w ξ * (Φ ξ.re z.re * q z.im) := by
        simp only [w]; ring
      show w ξ * _ = g ξ.re * Φ ξ.re z.re * q z.im * side.normed volume ξ.im
      rw [h1, h0, zero_mul, zero_mul]
    · show w ξ * _ = g ξ.re * Φ ξ.re z.re * q z.im * side.normed volume ξ.im
      rw [he ξ (hw0 ξ h0).1 (hw0 ξ h0).2, prodTest_apply (hΦ.hor _) hq]; simp only [w]; ring
  refine ⟨?_, fun h ψ hψ => ?_⟩
  · rw [← show (fun z => ∫ ξ, w ξ * k ξ z) = _ from funext hval]
    exact InteractingSLE.Sobolev.contDiff_integral_kernel hk hbd hwi
  · rw [InteractingSLE.Sobolev.apply_integral_kernel h (rect_sub ha) hk hkz hbd hwi ψ
      (fun z => by rw [hψ, hval]), ← integral_side]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    show g ξ.re * h _ * side.normed volume ξ.im = w ξ * h _
    by_cases h0 : w ξ = 0
    · rw [h0, zero_mul, mul_right_comm]
      show w ξ * _ = 0
      rw [h0, zero_mul]
    · have h1 : prodTest (Φ ξ.re) q =
          TestFunction.ofSupportedIn (rect_sub ha) (InteractingSLE.Sobolev.kernelIn hk hkz ξ) :=
        test_ext fun z => (he ξ (hw0 ξ h0).1 (hw0 ξ h0).2 z).symm
      rw [h1]; simp only [w]; ring

theorem exists_ver_one : ∃ q : ℝ → ℝ, Ver q ∧ q (π / 2) = 1 := by
  let b : ContDiffBump (π / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨b, ⟨b.contDiff, 1, one_pos, fun y hy => b.zero_of_le_dist ?_⟩,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))⟩
  have h3 := Real.pi_gt_three
  rw [Real.dist_eq]
  rcases hy with hy | hy
  · rw [abs_of_neg (by linarith)]; show (1 : ℝ) / 2 ≤ _; linarith
  · rw [abs_of_pos (by linarith)]; show (1 : ℝ) / 2 ≤ _; linarith

/-- The superposition of a family is a horizontal factor. -/
theorem Fam.hor_integral {Φ : ℝ → ℝ → ℝ} (hΦ : Fam Φ) {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) : Hor (fun x => ∫ s, g s * Φ s x) := by
  obtain ⟨q, hq, hq1⟩ := exists_ver_one
  have h1 := (fubini_aux hΦ hq hg hgc).1
  have h2 : (fun x => ∫ s, g s * Φ s x) =
      (fun z : ℂ => (∫ s, g s * Φ s z.re) * q z.im) ∘ fun x : ℝ => (x : ℂ) + (π / 2 : ℝ) * Complex.I := by
    funext x; simp [hq1]
  refine ⟨by rw [h2]; exact h1.comp (Complex.ofRealCLM.contDiff.add contDiff_const), ?_⟩
  obtain ⟨S, hS⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, -, hR⟩ := hΦ.cpt S
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx => ?_
  refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
  show g s * Φ s x = 0
  by_cases hs : |s| ≤ S
  · rw [hR s hs x (by simpa using hx), mul_zero]
  · have h0 : g s = 0 := image_eq_zero_of_notMem_tsupport fun h' => hs (by simpa using hS h')
    rw [h0, zero_mul]

/-- **Fubini**: a distribution commutes with the superposition of a family. -/
theorem fubini_fam {Φ : ℝ → ℝ → ℝ} (hΦ : Fam Φ) {q : ℝ → ℝ} (hq : Ver q) (h : Fld quantumStrip)
    {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ s, g s * h (prodTest (Φ s) q) = h (prodTest (fun x => ∫ s, g s * Φ s x) q) :=
  (fubini_aux hΦ hq hg hgc).2 h _ (prodTest_apply (hΦ.hor_integral hg hgc) hq)

end MoT.S06O2
