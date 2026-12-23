import IGBlueprint.Lib.N11_1FinCapTr

/-!
# Node 78.1, limit step: comparison of the variances of two open sets

Let `A' ⊆ A ⊆ H` be open, `b ≥ 0` a test. Let `u, q ≥ 0` be smooth on `H`, with `-Δu/(2π) ≥ b` and `-Δq ≥ 0`, and `u ≤ q` near
every point of `A \ A'`. Then the variance of `b` in `A` is at most the one in `A'` plus `∫ b q` (`compare`). Proof: truncate
functions of `C_c^∞(A)` near the potential of `b`, first at `u`, then remove `q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Function InnerProductSpace
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open QuantumZipper.Thm11Asm (covVec)
open InteractingSLE.LocalSets
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinCap
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N78_Mli

variable {A A' : Set ℂ}

/-- The Dirichlet pairing. -/
def dp (f g : ℂ → ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ z, gradInner f g z

theorem zs1 {f : ℂ → ℝ} (hf : f ∈ zeroSpace A) : ContDiff ℝ 1 f := hf.1.of_le (by exact_mod_cast le_top)

theorem gi_int {f g : ℂ → ℝ} (hf : f ∈ zeroSpace A) (hg : g ∈ zeroSpace A) : Integrable (gradInner f g) :=
  integrable_gradInner_K3 (zs1 hf) (zs1 hg) hg.2.1

theorem energyC_eq (f : ℂ → ℝ) : energyC f = dp f f := by
  unfold energyC dp; congr 1; exact integral_congr_ae (Eventually.of_forall fun z => norm_fderiv_sq_eq_gradInner f z)

theorem inner_grad {f g : ℂ → ℝ} (hf : f ∈ zeroSpace A) (hg : g ∈ zeroSpace A) : ⟪gradFeat A f, gradFeat A g⟫ = dp f g := by
  have hV := isDNSpace_zeroSpace A
  have hs : f + g ∈ zeroSpace A := hV.add_mem f hf g hg
  have h1 : ‖gradFeat A f + gradFeat A g‖ ^ 2 = energyC (f + g) := by rw [← gradFeat_add hV hf hg, norm_gradFeat_sq_eq_energyC hs]
  have h2 : energyC (f + g) = energyC f + 2 * dp f g + energyC g := by
    simp only [energyC_eq, dp]
    have e : ∀ z, gradInner (f + g) (f + g) z = gradInner f f z + 2 * gradInner f g z + gradInner g g z := fun z => by
      have d1 := ((zs1 hf).differentiable one_ne_zero) z
      have d2 := ((zs1 hg).differentiable one_ne_zero) z
      simp only [gradInner, fderiv_add d1 d2, _root_.add_apply]; ring
    simp only [e]
    have i1 : Integrable fun z => gradInner f f z + 2 * gradInner f g z := (gi_int hf hf).add ((gi_int hf hg).const_mul 2)
    rw [integral_add i1 (gi_int hg hg), integral_add (gi_int hf hf) ((gi_int hf hg).const_mul 2), integral_const_mul]
    ring
  rw [norm_add_sq_real, norm_gradFeat_sq_eq_energyC hf, norm_gradFeat_sq_eq_energyC hg, h2] at h1
  linarith

/-- Minus the normalised Laplacian. -/
def nl (g : ℂ → ℝ) (z : ℂ) : ℝ := -(2 * Real.pi)⁻¹ * Laplacian.laplacian g z

/-- The truncated difference. -/
def tru (ε : ℝ) (f g : ℂ → ℝ) : ℂ → ℝ := cutT H (fun _ => 1) (tr ε) (fun z => f z - g z)

variable {f g : ℂ → ℝ} {ε : ℝ}

theorem tru_eq {z : ℂ} (hz : z ∈ H) : tru ε f g z = tr ε (f z - g z) := by rw [tru, cutT_eq hz, one_mul]

theorem tru_nonneg (hε : 0 < ε) (z : ℂ) : 0 ≤ tru ε f g z := by
  by_cases hz : z ∈ H
  · rw [tru_eq hz]; exact tr_nonneg hε _
  · exact (ite_eq_right hz).ge

theorem tru_zero (hε : 0 < ε) (hg0 : ∀ z ∈ H, 0 ≤ g z) {z : ℂ} (hz : f z = 0) : tru ε f g z = 0 := by
  by_cases hH : z ∈ H
  · rw [tru_eq hH]; exact tr_zero hε (by rw [hz]; linarith [hg0 z hH])
  · exact ite_eq_right hH

theorem tru_mem (hAH : A ⊆ H) (hε : 0 < ε) (hf : f ∈ zeroSpace A)
    (hg : ∀ z ∈ H, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g z) (hg0 : ∀ z ∈ H, 0 ≤ g z) :
    tru ε f g ∈ zeroSpace A ∧ tsupport (tru ε f g) ⊆ tsupport f :=
  ext_mem hf.2.1 hf.2.2 (fun z hz => by
    have hzH := hAH hz
    have h1 := (contDiffAt_const (c := (1 : ℝ))).mul ((tr_smooth ε).contDiffAt.comp z (hf.1.contDiffAt.sub (hg z hzH)))
    exact h1.congr_of_eventuallyEq (cutT_near isOpen_H hzH)) fun z hz => tru_zero hε hg0 (image_eq_zero_of_notMem_tsupport hz)

/-- **The energy of the truncated difference.** -/
theorem tru_energy (hAH : A ⊆ H) (hε : 0 < ε) (hf : f ∈ zeroSpace A)
    (hg : ∀ z ∈ H, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g z) (hg0 : ∀ z ∈ H, 0 ≤ g z) :
    energyC (tru ε f g) ≤ dp f (tru ε f g) - ∫ z, tru ε f g z * nl g z := by
  obtain ⟨hw, hws⟩ := tru_mem hAH hε hf hg hg0
  set w := tru ε f g with hwd
  obtain ⟨χ, hχd, -, hχc, hχU, hχ1⟩ := FrozenMart.exists_cutoff_of_isCompact hf.2.1 isOpen_H (hf.2.2.trans hAH)
  let G : ℂ → ℝ := fun x => χ x * g x
  have hG : ContDiff ℝ 2 G := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ H
    · exact (hχd.contDiffAt.of_le (by norm_num)).mul ((hg x hx).of_le (by simp))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hχU h)] with y hy
      show χ y * g y = 0
      rw [hy, Pi.zero_apply, zero_mul]
  have hGc : HasCompactSupport G := hχc.mul_right
  have hGn : ∀ x ∈ tsupport f, G =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [hχ1 x hx] with y hy
    show χ y * g y = g y
    rw [hy, Pi.one_apply, one_mul]
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have e1 : ∫ z, gradInner w G z = (2 * Real.pi) * ∫ z, w z * nl g z := by
    rw [integral_gradInner_eq_neg_integral_mul_laplacian (zs1 hw) hG hGc, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ tsupport f
    · rw [nl, (laplacian_congr_nhds (hGn z hz)).eq_of_nhds]
      field_simp
    · rw [hwd, tru_zero hε hg0 (image_eq_zero_of_notMem_tsupport hz)]; simp
  have i1 : Integrable (gradInner f w) := gi_int hf hw
  have i2 : Integrable (gradInner w G) := integrable_gradInner_K3 (zs1 hw) hG1 hGc
  have key : ∀ z, gradInner w w z ≤ gradInner f w z - gradInner w G z := fun z => by
    by_cases hz : z ∈ tsupport f
    · have hzH := hAH (hf.2.2 hz)
      have d1 := ((zs1 hf).differentiable one_ne_zero) z
      have d2 := (hg z hzH).differentiableAt (by simp)
      set s := Real.smoothTransition ((f z - g z) / ε - 1) with hs
      have h1 : fderiv ℝ w z = s • (fderiv ℝ f z - fderiv ℝ g z) := by
        have e : w =ᶠ[𝓝 z] fun y => tr ε (f y - g y) := by
          filter_upwards [isOpen_H.mem_nhds hzH] with y hy using tru_eq hy
        rw [e.fderiv_eq]
        exact ((tr_deriv hε (f z - g z)).comp_hasFDerivAt z (d1.hasFDerivAt.sub d2.hasFDerivAt)).fderiv
      have h0 : 0 ≤ s := Real.smoothTransition.nonneg _
      have h2 : s ≤ 1 := Real.smoothTransition.le_one _
      simp only [gradInner, h1, (hGn z hz).fderiv_eq, _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
      set a := fderiv ℝ f z 1 - fderiv ℝ g z 1
      set c := fderiv ℝ f z Complex.I - fderiv ℝ g z Complex.I
      nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h2)) (add_nonneg (sq_nonneg a) (sq_nonneg c))]
    · have h1 : fderiv ℝ w z = 0 := by
        have : w =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with v hv
          exact tru_zero hε hg0 (image_eq_zero_of_notMem_tsupport hv)
        rw [this.fderiv_eq]; simp
      simp [gradInner, h1]
  have h3 := integral_mono (gi_int hw hw) (i1.sub i2) key
  simp only [Pi.sub_apply] at h3
  rw [integral_sub i1 i2, e1] at h3
  rw [energyC_eq, dp, dp]
  have hp : 0 < (2 * Real.pi)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3 hp.le
  rw [mul_sub, ← mul_assoc _ (2 * Real.pi), inv_mul_cancel₀ (by positivity), one_mul] at h4
  exact h4

theorem zs_int {w k : ℂ → ℝ} (hw : w ∈ zeroSpace H) (hk : ContinuousOn k H) : Integrable fun z => w z * k z := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_) hw.2.1.mul_right
  by_cases hz : z ∈ tsupport w
  · exact hw.1.continuous.continuousAt.mul (hk.continuousAt (isOpen_H.mem_nhds (hw.2.2 hz)))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with v hv
    rw [hv, Pi.zero_apply, zero_mul]

theorem tr_ge (hε : 0 < ε) (x : ℝ) : x - 2 * ε ≤ tr ε x := by
  have h1 := (abs_le.1 (tr_near hε x)).1
  linarith [le_max_left x 0]

/-- **Comparison of two open sets.** -/
theorem compare (hA : IsOpen A) (hAH : A ⊆ H) (hA' : IsOpen A') (hA'A : A' ⊆ A) (b : TestOn upperHalfPlaneOpens) (hb : ∀ z, 0 ≤ b z)
    {u q : ℂ → ℝ} (hu : ∀ z ∈ H, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u z) (hu0 : ∀ z ∈ H, 0 ≤ u z)
    (hul : ContinuousOn (nl u) H) (hub : ∀ z ∈ H, b z ≤ nl u z)
    (hq : ∀ z ∈ H, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q z) (hq0 : ∀ z ∈ H, 0 ≤ q z) (hqs : ∀ z ∈ H, 0 ≤ nl q z)
    (hbar : ∀ x ∈ A \ A', ∀ᶠ y in 𝓝 x, u y ≤ q y) :
    zeroGFFTestCov A b b ≤ zeroGFFTestCov A' b b + ∫ z, b z * q z := by
  have hA'H := hA'A.trans hAH
  have hbz : (b : ℂ → ℝ) ∈ zeroSpace H := ⟨b.contDiff, b.hasCompactSupport, b.tsupport_subset⟩
  set F := covVec A b with hF
  set F' := covVec A' b with hF'
  rw [zeroGFFTestCov_eq_inner_covVec hA hAH, zeroGFFTestCov_eq_inner_covVec hA' hA'H, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have ib : Integrable fun z => b z := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have ibq := zs_int hbz (k := q) fun z hz => (hq z hz).continuousAt.continuousWithinAt
  set B := ∫ z, b z with hB
  have hB0 : 0 ≤ B := integral_nonneg hb
  -- the inequality with small errors
  have main : ∀ η > 0, ‖F‖ ^ 2 ≤ ‖F'‖ ^ 2 + (∫ z, b z * q z) + (4 * η * B + 2 * η * ‖F‖ + 2 * η * (‖F‖ + 2 * η)) := fun η hη => by
    obtain ⟨fs, hfs⟩ := exists_tendsto_gradFeat_covVec ⟨A, hA⟩ b
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hfs η hη).exists
    set f := (fs n).1 with hfd
    have hf : f ∈ zeroSpace A := (fs n).2
    have hn' : ‖gradFeat A f - F‖ < η := by rw [← dist_eq_norm]; exact hn
    have hV := isDNSpace_zeroSpace A
    -- first truncation
    obtain ⟨m1, -⟩ := tru_mem hAH hη hf hu hu0
    have e1 := tru_energy hAH hη hf hu hu0
    set w := tru η f u with hw
    have hwH : w ∈ zeroSpace H := zeroSpace_mono hAH m1
    have a1 : ∫ z, w z * b z ≤ ∫ z, w z * nl u z := by
      refine integral_mono (zs_int hwH b.continuous.continuousOn) (zs_int hwH hul) fun z => ?_
      by_cases hz : z ∈ H
      · exact mul_le_mul_of_nonneg_left (hub z hz) (tru_nonneg hη z)
      · have : w z = 0 := ite_eq_right hz
        simp [this]
    have a2 : ‖gradFeat A w‖ ^ 2 ≤ ⟪gradFeat A f - F, gradFeat A w⟫ := by
      rw [norm_gradFeat_sq_eq_energyC m1, inner_sub_left, inner_grad hf m1, real_inner_comm, inner_pair hA hAH m1]
      linarith
    have a3 : ‖gradFeat A w‖ ≤ η := by
      have h1 := a2.trans (real_inner_le_norm _ _)
      by_contra h2
      push Not at h2
      nlinarith [norm_nonneg (gradFeat A w)]
    let f1 : ℂ → ℝ := f - w
    have hf1 : f1 ∈ zeroSpace A := by
      have := hV.add_mem f hf _ (hV.smul_mem (-1) w m1)
      rwa [neg_one_smul, ← sub_eq_add_neg] at this
    have a4 : ‖gradFeat A f1 - F‖ ≤ 2 * η := by
      rw [show gradFeat A f1 = gradFeat A f - gradFeat A w from gradFeat_sub_of_mem hf m1, sub_right_comm]
      exact (norm_sub_le _ _).trans (by linarith)
    have a5 : ∀ z ∈ H, f1 z ≤ u z + 2 * η := fun z hz => by
      show f z - w z ≤ _
      have := tr_ge hη (f z - u z)
      rw [hw, tru_eq hz]; linarith
    -- second truncation
    let q1 : ℂ → ℝ := fun z => q z + 2 * η
    have hq1 : ∀ z ∈ H, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q1 z := fun z hz => (hq z hz).add contDiffAt_const
    have hq10 : ∀ z ∈ H, 0 ≤ q1 z := fun z hz => by have := hq0 z hz; show 0 ≤ q z + 2 * η; linarith
    have hq1l : ∀ z ∈ H, 0 ≤ nl q1 z := fun z hz => by
      have h1 : Laplacian.laplacian q1 z = Laplacian.laplacian q z := by
        have h2 := ((hq z hz).of_le (m := 2) (by simp)).laplacian_add (contDiffAt_const (c := 2 * η))
        have h3 : Laplacian.laplacian (fun _ : ℂ => 2 * η) z = 0 := congrFun InnerProductSpace.laplacian_const z
        rw [h3, add_zero] at h2
        exact h2
      rw [nl, h1]; exact hqs z hz
    obtain ⟨m2, s2⟩ := tru_mem hAH hη hf1 hq1 hq10
    have e2 := tru_energy hAH hη hf1 hq1 hq10
    set v := tru η f1 q1 with hv
    have hvH : v ∈ zeroSpace H := zeroSpace_mono hAH m2
    have m3 : v ∈ zeroSpace A' := ⟨m2.1, m2.2.1, fun x hx => by
      by_contra hxA
      obtain ⟨y, ⟨hy, hyH⟩, h1⟩ := (((hbar x ⟨m2.2.2 hx, hxA⟩).and (isOpen_H.mem_nhds (hAH (m2.2.2 hx)))).and_frequently
        (mem_closure_iff_frequently.1 hx)).exists
      refine h1 ?_
      rw [hv, tru_eq hyH]
      refine tr_zero hη ?_
      show f1 y - (q y + 2 * η) ≤ η
      linarith [a5 y hyH]⟩
    have c1 : 0 ≤ ∫ z, v z * nl q1 z := integral_nonneg fun z => by
      by_cases hz : z ∈ H
      · exact mul_nonneg (tru_nonneg hη z) (hq1l z hz)
      · have : v z = 0 := ite_eq_right hz
        simp [this]
    have c2 : ‖gradFeat A v‖ ^ 2 ≤ ⟪gradFeat A f1, gradFeat A v⟫ := by
      rw [norm_gradFeat_sq_eq_energyC m2, inner_grad hf1 m2]; linarith
    have c3 : ‖gradFeat A v‖ ≤ ‖gradFeat A f1‖ := by
      have h1 := c2.trans (real_inner_le_norm _ _)
      by_contra h2
      push Not at h2
      nlinarith [norm_nonneg (gradFeat A v), norm_nonneg (gradFeat A f1)]
    have c4 : ‖gradFeat A f1‖ ≤ ‖F‖ + 2 * η := by
      have := norm_sub_norm_le (gradFeat A f1) F
      linarith
    have p1 : ⟪gradFeat A f1, F⟫ = ∫ z, f1 z * b z := inner_pair hA hAH hf1 b
    have p2 : ⟪gradFeat A v, F⟫ = ∫ z, v z * b z := inner_pair hA hAH m2 b
    have p3 : ⟪gradFeat A' v, F'⟫ = ∫ z, v z * b z := inner_pair hA' hA'H m3 b
    have p4 : ‖gradFeat A v‖ = ‖gradFeat A' v‖ := norm_gradFeat_eq hA'A m3
    have c5 : (∫ z, f1 z * b z) - (∫ z, b z * q z) - 4 * η * B ≤ ∫ z, v z * b z := by
      have i1 := zs_int (zeroSpace_mono hAH hf1) b.continuous.continuousOn
      have i2 : Integrable fun z => f1 z * b z - b z * q z := i1.sub ibq
      rw [← integral_const_mul, ← integral_sub i1 ibq, ← integral_sub i2 (ib.const_mul _)]
      refine integral_mono (i2.sub (ib.const_mul _)) (zs_int hvH b.continuous.continuousOn) fun z => ?_
      show f1 z * b z - b z * q z - 4 * η * b z ≤ v z * b z
      by_cases hz : z ∈ H
      · have := tr_ge hη (f1 z - (q z + 2 * η))
        rw [hv, tru_eq hz]
        nlinarith [mul_le_mul_of_nonneg_right this (hb z)]
      · have : b z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (b.tsupport_subset h)
        simp [this]
    have c6 : ‖F‖ ^ 2 - 2 * η * ‖F‖ ≤ ∫ z, f1 z * b z := by
      have h1 : ⟪gradFeat A f1, F⟫ = ‖F‖ ^ 2 + ⟪gradFeat A f1 - F, F⟫ := by rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      have h2 := (abs_le.1 (abs_real_inner_le_norm (gradFeat A f1 - F) F)).1
      have h3 := mul_le_mul_of_nonneg_right a4 (norm_nonneg F)
      rw [← p1, h1]; linarith
    have c7 : ⟪gradFeat A f1, gradFeat A v⟫ ≤ (∫ z, v z * b z) + 2 * η * (‖F‖ + 2 * η) := by
      have h1 : ⟪gradFeat A f1, gradFeat A v⟫ = ⟪gradFeat A v, F⟫ + ⟪gradFeat A f1 - F, gradFeat A v⟫ := by
        rw [inner_sub_left, real_inner_comm F]; ring
      have h2 := real_inner_le_norm (gradFeat A f1 - F) (gradFeat A v)
      have h3 := mul_le_mul a4 (c3.trans c4) (norm_nonneg _) (by positivity)
      rw [h1, p2]; linarith
    have c8 : 2 * (∫ z, v z * b z) ≤ ‖gradFeat A v‖ ^ 2 + ‖F'‖ ^ 2 := by
      have h1 := real_inner_le_norm (gradFeat A' v) F'
      rw [p3, ← p4] at h1
      nlinarith [sq_nonneg (‖gradFeat A v‖ - ‖F'‖)]
    linarith
  have hl : Tendsto (fun η : ℝ => ‖F'‖ ^ 2 + (∫ z, b z * q z) + (4 * η * B + 2 * η * ‖F‖ + 2 * η * (‖F‖ + 2 * η))) (𝓝[>] 0)
      (𝓝 (‖F'‖ ^ 2 + ∫ z, b z * q z)) := by
    have : Continuous fun η : ℝ => ‖F'‖ ^ 2 + (∫ z, b z * q z) + (4 * η * B + 2 * η * ‖F‖ + 2 * η * (‖F‖ + 2 * η)) := by fun_prop
    have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h1
  exact ge_of_tendsto hl (eventually_nhdsWithin_of_forall main)

end IGBlueprint.Lib.N78_Mli
