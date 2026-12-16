import IGBlueprint.Lib.N21_3Mode
import IGBlueprint.Lib.N21_3HadPlane

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal Real

open QuantumZipper (zeroGFFTestCov)

/-! # Node 21.3: the first modes of the Hadamard kernel (IG.tex (firstS))

The kernel `P_u(w) = Re radQ(g_u(w) cis(−W_u))` is the real part of a holomorphic function `H_u`
with `H_u'(0) = 2 e^u cis(−W_u)` (`g_u(0) = 0`, `g_u'(0) = e^u`). Against the linear modes
`a(w) Re w`, `a(w) Im w` of a radial bump `a` (`integral_re_mul_hadK`, `integral_im_mul_hadK`):

  `P_u(a Re w) = e^u cos W_u ∫ a|w|²`,   `P_u(a Im w) = e^u sin W_u ∫ a|w|²`,

the first modes of `P_t(z) = 1 + 2e^t Re(W_t z) + O(|z|²)`. With the integrated Hadamard formula
(`zeroGFFTestCov_cmp_sub`) for a ray generated on `[s, s + t]` (`zeroGFFTestCov_cmp_sub_cos`,
`zeroGFFTestCov_cmp_sub_sin`):

  `G_𝔻(a Re w, p) − G_{U_t}(a Re w, p) = (∫ p)(∫ a|w|²) ∫₀ᵗ e^u cos W_u du`, and likewise with
  `sin`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib

theorem hasDerivAt_radQ_zero : HasDerivAt radQ 2 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).const_add 1).div ((hasDerivAt_id (0 : ℂ)).const_sub 1)
    (by norm_num)
  exact (show HasDerivAt radQ _ 0 from h).congr_deriv (by norm_num)

theorem differentiableAt_radQ {ξ : ℂ} (hξ : ‖ξ‖ < 1) : DifferentiableAt ℂ radQ ξ := by
  have h1 : (1 : ℂ) - ξ ≠ 0 := by
    intro h
    have : ξ = 1 := by linear_combination -h
    rw [this, norm_one] at hξ
    exact lt_irrefl _ hξ
  exact ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).div
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1

section Kernel

variable {g : ℂ → ℂ} {V : Set ℂ} {c : ℂ} {δ : ℝ} {a : ℂ → ℝ}

/-- The holomorphic kernel and its derivative at the centre. -/
theorem kernel_props (hV : IsOpen V) (hg : DifferentiableOn ℂ g V) (hgD : MapsTo g V D)
    (hc : ‖c‖ = 1) (h0V : (0 : ℂ) ∈ V) (hg0 : g 0 = 0) :
    DifferentiableOn ℂ (fun w => radQ (g w * c)) V ∧
      deriv (fun w => radQ (g w * c)) 0 = 2 * (deriv g 0 * c) := by
  have hn : ∀ w ∈ V, ‖g w * c‖ < 1 := fun w hw => by
    rw [norm_mul, hc, mul_one]; exact mem_ball_zero_iff.1 (hgD hw)
  refine ⟨fun w hw => ?_, ?_⟩
  · exact ((differentiableAt_radQ (hn w hw)).comp w
      (((hg w hw).differentiableAt (hV.mem_nhds hw)).mul_const c)).differentiableWithinAt
  · have hgd : HasDerivAt g (deriv g 0) 0 :=
      ((hg 0 h0V).differentiableAt (hV.mem_nhds h0V)).hasDerivAt
    have h2 : HasDerivAt radQ 2 (g 0 * c) := by rw [hg0, zero_mul]; exact hasDerivAt_radQ_zero
    exact (h2.comp 0 (hgd.mul_const c)).deriv

variable (hδ : 0 ≤ δ) (hV : IsOpen V) (hg : DifferentiableOn ℂ g V) (hgD : MapsTo g V D)
  (hB : closedBall 0 δ ⊆ V) (hg0 : g 0 = 0) {T : ℝ} (hgd : deriv g 0 = (Real.exp T : ℂ))
  (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)
include hδ hV hg hgD hB hg0 hgd hac hsupp hrad

/-- **The cosine mode of the kernel.** -/
theorem integral_re_mul_kernel (W : ℝ) :
    ∫ w, a w * w.re * (radQ (g w * cis (-W))).re =
      Real.exp T * Real.cos W * ∫ w, a w * ‖w‖ ^ 2 := by
  have h0V : (0 : ℂ) ∈ V := hB (mem_closedBall_self hδ)
  obtain ⟨hHd, hHd0⟩ := kernel_props hV hg hgD (norm_cis (-W)) h0V hg0
  rw [integral_re_mul_re hδ hV hHd hB hac hsupp hrad, hHd0, hgd]
  congr 1
  simp only [cis, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re,
    Complex.exp_im, Complex.re_ofNat, Complex.im_ofNat]
  simp only [Complex.ofReal_neg, neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  first
    | (simp [Real.cos_neg, Real.sin_neg]; done)
    | (simp [Real.cos_neg, Real.sin_neg]; ring)

/-- **The sine mode of the kernel.** -/
theorem integral_im_mul_kernel (W : ℝ) :
    ∫ w, a w * w.im * (radQ (g w * cis (-W))).re =
      Real.exp T * Real.sin W * ∫ w, a w * ‖w‖ ^ 2 := by
  have h0V : (0 : ℂ) ∈ V := hB (mem_closedBall_self hδ)
  obtain ⟨hHd, hHd0⟩ := kernel_props hV hg hgD (norm_cis (-W)) h0V hg0
  rw [integral_im_mul_re hδ hV hHd hB hac hsupp hrad, hHd0, hgd]
  congr 1
  simp only [cis, Complex.ofReal_neg, neg_mul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_re, Complex.exp_im, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  first
    | (simp [Real.cos_neg, Real.sin_neg]; done)
    | (simp [Real.cos_neg, Real.sin_neg]; ring)

end Kernel

section Plane

theorem radialDomain_anti {W : Angle} {u t : ℝ≥0} (hut : u ≤ t) :
    radialDomain W t ⊆ radialDomain W u :=
  fun _ ⟨y, hy⟩ => ⟨y, diskSol_restrict hy hut⟩

theorem radialMap_zero (W : Angle) (u : ℝ≥0) : radialMap W u 0 = 0 :=
  radialMap_eq (diskSol_zero W u)

variable {e : PlaneRay} {s : ℝ} {t : ℝ≥0} {δ : ℝ} {b : ℂ → ℝ}

/-- The two modes of the kernel at time `u ≤ t` in the chart at `s`. -/
theorem kernel_modes_plane (hs : e.atTip s)
    (hgen : ∀ u : ℝ≥0, u ≤ t → e.atTip (s + u) ∧ e.step s u) (hδ : 0 ≤ δ)
    (hB : closedBall 0 δ ⊆ cmpDom (e.inv s) (e.inv (s + t)))
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) t) :
    (∫ w, b w * w.re * hadK (e.inward s).W u (radialMap (e.inward s).W u.toNNReal w) =
      Real.exp u * Real.cos ((e.inward s).W u.toNNReal) * ∫ w, b w * ‖w‖ ^ 2) ∧
    (∫ w, b w * w.im * hadK (e.inward s).W u (radialMap (e.inward s).W u.toNNReal w) =
      Real.exp u * Real.sin ((e.inward s).W u.toNNReal) * ∫ w, b w * ‖w‖ ^ 2) := by
  set W := (e.inward s).W with hWdef
  have hut : u.toNNReal ≤ t := by rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
  obtain ⟨htu, hstep⟩ := hgen _ hut
  obtain ⟨htt, hstept⟩ := hgen t le_rfl
  have hK : e.trace s ⊆ e.trace (s + u.toNNReal) :=
    trace_mono e (by linarith [(u.toNNReal).coe_nonneg])
  have hdom := cmpDom_eq_radialDomain hs hstep
  have hdomt := cmpDom_eq_radialDomain hs hstept
  have hΦ := isConformalBijection_cmpMap hs.1 htu.1 hK (zero_mem_trace e s)
  have hV : IsOpen (radialDomain W u.toNNReal) :=
    hdom ▸ isOpen_cmpDom hs.1 htu.1 hK (zero_mem_trace e s)
  have hg : DifferentiableOn ℂ (radialMap W u.toNNReal) (radialDomain W u.toNNReal) := by
    have h1 := hΦ.1
    rw [hdom] at h1
    exact h1.congr fun w hw => (cmpMap_eq_radialMap htu hstep hw).symm
  have hgD : MapsTo (radialMap W u.toNNReal) (radialDomain W u.toNNReal) D :=
    fun w hw => radialMap_mem hw
  have hBu : closedBall 0 δ ⊆ radialDomain W u.toNNReal :=
    (hdomt ▸ hB).trans (radialDomain_anti hut)
  have hgd : deriv (radialMap W u.toNNReal) 0 = (Real.exp (u.toNNReal : ℝ) : ℂ) :=
    hstep.1.2.2.2.2.1
  rw [Real.coe_toNNReal _ hu.1] at hgd
  exact ⟨integral_re_mul_kernel hδ hV hg hgD hBu (radialMap_zero W _) hgd hbc hsupp hrad _,
    integral_im_mul_kernel hδ hV hg hgD hBu (radialMap_zero W _) hgd hbc hsupp hrad _⟩

theorem hasCompactSupport_of_supp {b : ℂ → ℝ} (hsupp : ∀ x, δ < ‖x‖ → b x = 0) :
    HasCompactSupport b :=
  (isCompact_closedBall (0 : ℂ) δ).of_isClosed_subset (isClosed_tsupport b)
    (tsupport_subset_closedBall (z := 0) fun x hx => hsupp x (by rwa [sub_zero] at hx))

/-- **(firstS), cosine mode, integrated.** -/
theorem zeroGFFTestCov_cmp_sub_cos (hs : e.atTip s)
    (hgen : ∀ u : ℝ≥0, u ≤ t → e.atTip (s + u) ∧ e.step s u)
    (hW : ContinuousOn (fun r : ℝ => (e.inward s).W r.toNNReal) (Icc 0 (t : ℝ)))
    {δp : ℝ} (hδp : 0 ≤ δp) (hBp : closedBall 0 δp ⊆ cmpDom (e.inv s) (e.inv (s + t)))
    {p : ℂ → ℝ} (hpc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p) (hp0 : ∀ x, 0 ≤ p x)
    (hpsupp : ∀ x, δp < ‖x‖ → p x = 0) (hprad : ∀ (c : Circle) (y : ℂ), p (c * y) = p y)
    (hδ : 0 ≤ δ) (hB : closedBall 0 δ ⊆ cmpDom (e.inv s) (e.inv (s + t)))
    (hbc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) :
    zeroGFFTestCov (ball 0 1) (fun w => b w * w.re) p -
        zeroGFFTestCov (cmpDom (e.inv s) (e.inv (s + t))) (fun w => b w * w.re) p =
      (∫ x, p x) * ((∫ u in (0 : ℝ)..t, Real.exp u * Real.cos ((e.inward s).W u.toNNReal)) *
        ∫ w, b w * ‖w‖ ^ 2) := by
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ => b w * w.re) :=
    hbc.mul Complex.reCLM.contDiff
  have hfc : HasCompactSupport (fun w : ℂ => b w * w.re) :=
    (hasCompactSupport_of_supp hsupp).mul_right
  have hfs : tsupport (fun w : ℂ => b w * w.re) ⊆ cmpDom (e.inv s) (e.inv (s + t)) :=
    (tsupport_mul_subset_left (f := b)).trans
      ((tsupport_subset_closedBall (z := 0) fun x hx => hsupp x (by rwa [sub_zero] at hx)).trans hB)
  rw [zeroGFFTestCov_cmp_sub hs hgen hW hδp hBp hf hfc hfs hpc hp0 hpsupp hprad,
    ← intervalIntegral.integral_mul_const]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  exact (kernel_modes_plane hs hgen hδ hB hbc.continuous hsupp hrad hu).1

/-- **(firstS), sine mode, integrated.** -/
theorem zeroGFFTestCov_cmp_sub_sin (hs : e.atTip s)
    (hgen : ∀ u : ℝ≥0, u ≤ t → e.atTip (s + u) ∧ e.step s u)
    (hW : ContinuousOn (fun r : ℝ => (e.inward s).W r.toNNReal) (Icc 0 (t : ℝ)))
    {δp : ℝ} (hδp : 0 ≤ δp) (hBp : closedBall 0 δp ⊆ cmpDom (e.inv s) (e.inv (s + t)))
    {p : ℂ → ℝ} (hpc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p) (hp0 : ∀ x, 0 ≤ p x)
    (hpsupp : ∀ x, δp < ‖x‖ → p x = 0) (hprad : ∀ (c : Circle) (y : ℂ), p (c * y) = p y)
    (hδ : 0 ≤ δ) (hB : closedBall 0 δ ⊆ cmpDom (e.inv s) (e.inv (s + t)))
    (hbc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) :
    zeroGFFTestCov (ball 0 1) (fun w => b w * w.im) p -
        zeroGFFTestCov (cmpDom (e.inv s) (e.inv (s + t))) (fun w => b w * w.im) p =
      (∫ x, p x) * ((∫ u in (0 : ℝ)..t, Real.exp u * Real.sin ((e.inward s).W u.toNNReal)) *
        ∫ w, b w * ‖w‖ ^ 2) := by
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ => b w * w.im) :=
    hbc.mul Complex.imCLM.contDiff
  have hfc : HasCompactSupport (fun w : ℂ => b w * w.im) :=
    (hasCompactSupport_of_supp hsupp).mul_right
  have hfs : tsupport (fun w : ℂ => b w * w.im) ⊆ cmpDom (e.inv s) (e.inv (s + t)) :=
    (tsupport_mul_subset_left (f := b)).trans
      ((tsupport_subset_closedBall (z := 0) fun x hx => hsupp x (by rwa [sub_zero] at hx)).trans hB)
  rw [zeroGFFTestCov_cmp_sub hs hgen hW hδp hBp hf hfc hfs hpc hp0 hpsupp hprad,
    ← intervalIntegral.integral_mul_const]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  exact (kernel_modes_plane hs hgen hδ hB hbc.continuous hsupp hrad hu).2

end Plane

end IGBlueprint.Lib.N21_3
