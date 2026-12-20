import IGBlueprint.Lib.N37_3Hm
import LQGMetric.Field.GreenFn

/-!
# Node 37.3, item 3: the function form of the Green vector

For an open `V ⊆ H` with a conformal map `m : V → H`, take tests `ψ_k` of `V` dominated by a
bounded density `ρ` of bounded support, with `ψ_k → ρ` pointwise on `V`. The covariances
`⟨σ, ψ_k⟩_{H⁻¹(V)}` then converge to `∫ σ · greenPotV m V ρ`, where
`greenPotV m V ρ x = ∫_V G_ℍ(m x, m y) ρ(y) dy` is the Green potential of `ρ` on `V`
(`tendsto_cov_greenPotV`). The argument is the Green form of the covariance
(`LQGMetric.zeroGFFTestCov_eq_green`) and dominated convergence on `ℂ × ℂ`. So a limit `L` of the
Gram vectors `covVec V ψ_k` pairs with `covVec V σ` as `∫ σ · greenPotV m V ρ`
(`inner_covVec_greenPotV`): this is the function form of the Green vector, with no harmonic
extension needed.

For the collar tests `ψ_k = −lift_{n_k} ΔG / 2π` in a chart domain, `ρ = −ΔG/2π`. The shift of
the patched kernel at a good stage is then the pairing with the function
`greenPotV c.1 dom ρ ∘ c.2.1` (`map_NP_eq_gffLaw_pot`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N37_3Gr

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm
open InteractingSLE (Chart)

/-! ### Green potentials on a conformally mapped domain -/

section General

variable {V : TopologicalSpace.Opens ℂ} {m : ℂ → ℂ}

/-- The Green potential of `ρ` on `V`, through the conformal map `m`. -/
def greenPotV (m : ℂ → ℂ) (V : Set ℂ) (ρ : ℂ → ℝ) (x : ℂ) : ℝ :=
  ∫ y, V.indicator ρ y * greenH (confMod m V x) (confMod m V y)

/-- The dominating kernel `|f(x)| |g(y)| G_ℍ(m x, m y)` on `V × V`. -/
def domK (m : ℂ → ℂ) (V : Set ℂ) (f g : ℂ → ℝ) (p : ℂ × ℂ) : ℝ :=
  (kerDens m V (fun z => ENNReal.ofReal |f z|) (fun z => ENNReal.ofReal |g z|) p).toReal

theorem bddDens_abs {f : ℂ → ℝ} (hf : Measurable f) {C R : ℝ} (hC : ∀ z, |f z| ≤ C)
    (hR : ∀ z, R < ‖z‖ → f z = 0) :
    BddDens (fun z => ENNReal.ofReal |f z|) (ENNReal.ofReal C) R where
  meas := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)
  lt_top := ENNReal.ofReal_lt_top
  le z := ENNReal.ofReal_le_ofReal (hC z)
  zero z hz := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    rw [hR z hz, abs_zero, ENNReal.ofReal_zero]

theorem integrable_domK (hm : IsConformalOnto m V H) (hVH : (V : Set ℂ) ⊆ H) {f g : ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {C D R S : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (hgD : ∀ z, |g z| ≤ D) (hfR : ∀ z, R < ‖z‖ → f z = 0) (hgS : ∀ z, S < ‖z‖ → g z = 0) :
    Integrable (domK m V f g) ((volume : Measure ℂ).prod volume) := by
  have hu := bddDens_abs hf hfC hfR
  have hv := bddDens_abs hg hgD hgS
  refine integrable_toReal_of_lintegral_ne_top
    (measurable_kerDens hm hu.meas hv.meas).aemeasurable ?_
  have := kerInt_ne_top hm hVH hu hv
  unfold kerInt at this
  exact this

/-- `domK` off the diagonal on `V × V`. -/
theorem domK_eq (hm : IsConformalOnto m V H) {f g : ℂ → ℝ} {p : ℂ × ℂ} (h1 : p.1 ∈ V)
    (h2 : p.2 ∈ V) (hp : p.1 ≠ p.2) :
    domK m V f g p = |f p.1| * |g p.2| * greenH (m p.1) (m p.2) := by
  have hm1 : m p.1 ∈ H := hm.image_eq ▸ mem_image_of_mem m h1
  have hm2 : m p.2 ∈ H := hm.image_eq ▸ mem_image_of_mem m h2
  unfold domK
  simp only [kerDens, confKer, indicator_of_mem h1, indicator_of_mem h2, confMod_eqOn h1,
    confMod_eqOn h2]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (abs_nonneg _), mul_assoc]
  congr 2
  exact ENNReal.toReal_ofReal (greenH_nonneg (H_subset_Hbar_K3 hm1) (H_subset_Hbar_K3 hm2)
    fun h => hp (hm.injOn h1 h2 h))

theorem domK_nonneg (f g : ℂ → ℝ) (p : ℂ × ℂ) : 0 ≤ domK m V f g p := ENNReal.toReal_nonneg

/-- The integrand of the Green form, with the measurable modification of `m`. -/
def greenInt (m : ℂ → ℂ) (V : Set ℂ) (f g : ℂ → ℝ) (p : ℂ × ℂ) : ℝ :=
  f p.1 * g p.2 * greenH (confMod m V p.1) (confMod m V p.2)

theorem measurable_greenInt (hm : IsConformalOnto m V H) {f g : ℂ → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable (greenInt m V f g) := by
  have hc := measurable_confMod hm
  exact ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul
    (measurable_greenH.comp ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd)))

/-- `greenInt` is dominated by `domK` off the diagonal when `g` is dominated by `ρ`. -/
theorem abs_greenInt_le (hm : IsConformalOnto m V H) {f g ρ : ℂ → ℝ}
    (hf0 : ∀ x ∉ (V : Set ℂ), f x = 0) (hg0 : ∀ x ∉ (V : Set ℂ), g x = 0)
    (hgρ : ∀ z, |g z| ≤ |ρ z|) {p : ℂ × ℂ} (hp : p.1 ≠ p.2) :
    |greenInt m V f g p| ≤ domK m V f ρ p := by
  by_cases h1 : p.1 ∈ (V : Set ℂ)
  · by_cases h2 : p.2 ∈ (V : Set ℂ)
    · rw [domK_eq hm h1 h2 hp]
      have hm1 : m p.1 ∈ H := hm.image_eq ▸ mem_image_of_mem m h1
      have hm2 : m p.2 ∈ H := hm.image_eq ▸ mem_image_of_mem m h2
      have hG : 0 ≤ greenH (m p.1) (m p.2) :=
        greenH_nonneg (H_subset_Hbar_K3 hm1) (H_subset_Hbar_K3 hm2)
          fun h => hp (hm.injOn h1 h2 h)
      simp only [greenInt, confMod_eqOn h1, confMod_eqOn h2, abs_mul, abs_of_nonneg hG]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgρ p.2) (abs_nonneg _)) hG
    · simp only [greenInt, hg0 _ h2, mul_zero, zero_mul, abs_zero]
      exact domK_nonneg _ _ _
  · simp only [greenInt, hf0 _ h1, zero_mul, abs_zero]
    exact domK_nonneg _ _ _

/-- **The covariances converge to the pairing with the Green potential.** -/
theorem tendsto_cov_greenPotV (hm : IsConformalOnto m V H) (hVH : (V : Set ℂ) ⊆ H)
    (σ : TestOn V) (ψ : ℕ → TestOn V) {ρ : ℂ → ℝ} (hρm : Measurable ρ) {C R : ℝ}
    (hρC : ∀ z, |ρ z| ≤ C) (hρR : ∀ z, R < ‖z‖ → ρ z = 0) (hψb : ∀ k z, |ψ k z| ≤ |ρ z|)
    (hψρ : ∀ z ∈ (V : Set ℂ), Tendsto (fun k => ψ k z) atTop (𝓝 (ρ z))) :
    Tendsto (fun k => zeroGFFTestCov V σ (ψ k)) atTop
      (𝓝 (∫ x, σ x * greenPotV m V ρ x)) := by
  have hσ0 : ∀ x ∉ (V : Set ℂ), σ x = 0 := fun x hx => σ.zero_on_compl hx
  have hψ0 : ∀ k, ∀ x ∉ (V : Set ℂ), ψ k x = 0 := fun k x hx => (ψ k).zero_on_compl hx
  have hρ0 : ∀ x ∉ (V : Set ℂ), (V : Set ℂ).indicator ρ x = 0 := fun x hx =>
    indicator_of_notMem hx _
  have hindρ : ∀ z, |(V : Set ℂ).indicator ρ z| ≤ |ρ z| := fun z => by
    by_cases hz : z ∈ (V : Set ℂ)
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, abs_zero]; exact abs_nonneg _
  obtain ⟨Cσ, hCσ⟩ := σ.hasCompactSupport.exists_bound_of_continuous σ.continuous
  obtain ⟨Rσ, hRσ⟩ := σ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  have hσR : ∀ z, Rσ < ‖z‖ → σ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hRσ h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
  have hD := integrable_domK hm hVH σ.continuous.measurable hρm
    (fun z => by simpa [Real.norm_eq_abs] using hCσ z) hρC hσR hρR
  -- the covariances as Green integrals
  have e : ∀ k, zeroGFFTestCov V σ (ψ k) =
      ∫ p, greenInt m V σ (ψ k) p ∂((volume : Measure ℂ).prod volume) := fun k => by
    rw [zeroGFFTestCov_eq_green hVH hm σ (ψ k)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [greenInt]
    by_cases h1 : p.1 ∈ (V : Set ℂ)
    · by_cases h2 : p.2 ∈ (V : Set ℂ)
      · rw [confMod_eqOn h1, confMod_eqOn h2]
      · simp [hψ0 k _ h2]
    · simp [hσ0 _ h1]
  simp only [e]
  have hlim : Tendsto (fun k => ∫ p, greenInt m V σ (ψ k) p ∂((volume : Measure ℂ).prod volume))
      atTop (𝓝 (∫ p, greenInt m V σ ((V : Set ℂ).indicator ρ) p
        ∂((volume : Measure ℂ).prod volume))) := by
    refine tendsto_integral_of_dominated_convergence (domK m V σ ρ)
      (fun k => (measurable_greenInt hm σ.continuous.measurable
        (ψ k).continuous.measurable).aestronglyMeasurable) hD
      (fun k => ae_ne_diag.mono fun p hp => ?_) (Eventually.of_forall fun p => ?_)
    · rw [Real.norm_eq_abs]
      exact abs_greenInt_le hm hσ0 (hψ0 k) (hψb k) hp
    · by_cases h2 : p.2 ∈ (V : Set ℂ)
      · simp only [greenInt, indicator_of_mem h2]
        exact (tendsto_const_nhds.mul (hψρ _ h2)).mul tendsto_const_nhds
      · simp only [greenInt, hψ0 _ _ h2, indicator_of_notMem h2, mul_zero, zero_mul]
        exact tendsto_const_nhds
  -- Fubini
  have hint : Integrable (greenInt m V σ ((V : Set ℂ).indicator ρ))
      ((volume : Measure ℂ).prod volume) :=
    hD.mono' (measurable_greenInt hm σ.continuous.measurable
      (hρm.indicator V.isOpen.measurableSet)).aestronglyMeasurable
      (ae_ne_diag.mono fun p hp => by
        rw [Real.norm_eq_abs]
        exact abs_greenInt_le hm hσ0 hρ0 hindρ hp)
  rw [integral_prod _ hint] at hlim
  convert hlim using 2
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [greenPotV, ← integral_const_mul]
  congr 1
  funext y
  simp only [greenInt]
  ring

theorem zeroGFFTestCov_eq_inner' (hVH : (V : Set ℂ) ⊆ H) (σ τ : TestOn V) :
    zeroGFFTestCov V σ τ = ⟪covVec V σ, covVec V τ⟫ :=
  zeroGFFTestCov_eq_inner V.isOpen hVH ⟨σ, σ.contDiff, σ.hasCompactSupport,
    σ.tsupport_subset.trans hVH⟩ ⟨τ, τ.contDiff, τ.hasCompactSupport,
    τ.tsupport_subset.trans hVH⟩

/-- **The function form of the Green vector.** A limit of the Gram vectors of the dominated tests
pairs with every Gram vector as the integral against the Green potential. -/
theorem inner_covVec_greenPotV (hm : IsConformalOnto m V H) (hVH : (V : Set ℂ) ⊆ H)
    (σ : TestOn V) (ψ : ℕ → TestOn V) {ρ : ℂ → ℝ} (hρm : Measurable ρ) {C R : ℝ}
    (hρC : ∀ z, |ρ z| ≤ C) (hρR : ∀ z, R < ‖z‖ → ρ z = 0) (hψb : ∀ k z, |ψ k z| ≤ |ρ z|)
    (hψρ : ∀ z ∈ (V : Set ℂ), Tendsto (fun k => ψ k z) atTop (𝓝 (ρ z)))
    {L : GradSpace (V : Set ℂ)}
    (hL : Tendsto (fun k => covVec (V : Set ℂ) (ψ k)) atTop (𝓝 L)) :
    ⟪covVec (V : Set ℂ) σ, L⟫ = ∫ x, σ x * greenPotV m V ρ x := by
  have h1 : Tendsto (fun k => ⟪covVec (V : Set ℂ) σ, covVec (V : Set ℂ) (ψ k)⟫) atTop
      (𝓝 ⟪covVec (V : Set ℂ) σ, L⟫) := tendsto_const_nhds.inner hL
  have h2 := tendsto_cov_greenPotV hm hVH σ ψ hρm hρC hρR hψb hψρ
  simp only [zeroGFFTestCov_eq_inner' hVH] at h2
  exact tendsto_nhds_unique h1 h2

end General

/-! ### The chart domains -/

section Chart

open Laplacian

variable {c : Chart}

/-- A conformal chart maps its domain conformally onto `H`. -/
theorem isConformalOnto_chart (hc : c.IsConformal) : IsConformalOnto c.1 c.dom H where
  isOpen := c.dom.isOpen
  diffOn := hc.differentiableOn_fwd
  injOn z₁ h₁ z₂ h₂ e := by rw [← hc.inv_fwd h₁, ← hc.inv_fwd h₂, e]
  image_eq := by
    ext w
    refine ⟨?_, fun hw => ⟨c.2.1 w, hc.inv_mem_dom hw, hc.2.2 w hw⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact hc.fwd_mem hz
  deriv_ne z hz := by
    have hw := hc.fwd_mem hz
    have h := N37_3.deriv_fwd_mul_deriv_inv hc hw
    rw [hc.inv_fwd hz] at h
    exact left_ne_zero_of_mul_eq_one h

/-- A test of `H` supported in `V`, as a test of `V`. -/
def toDom {V : TopologicalSpace.Opens ℂ} (φ : HTest) (h : tsupport φ ⊆ V) : TestOn V where
  toFun := φ
  contDiff' := φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport
  tsupport_subset' := h

/-- The density `−ΔG/2π` of the collar tests. -/
def lapDen (G : ℂ → ℝ) (z : ℂ) : ℝ := -(2 * Real.pi)⁻¹ * Δ G z

theorem continuous_lapDen {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) : Continuous (lapDen G) :=
  continuous_const.mul (N37_3Ob.contDiff_laplacian hG hGc).continuous

theorem hasCompactSupport_lapDen {G : ℂ → ℝ} (hGc : HasCompactSupport G) :
    HasCompactSupport (lapDen G) :=
  (hasCompactSupport_laplacian_K3 hGc).mul_left

theorem abs_collarT_le {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (n : ℕ) (z : ℂ) :
    |N37_3Ob.collarT hG hGc n z| ≤ |lapDen G z| := by
  rw [N37_3Ob.collarT_apply, lapDen, abs_mul, abs_mul, abs_mul]
  have h1 := N37_3.abs_lift_le n z
  have h2 : 0 ≤ |-(2 * Real.pi)⁻¹| := abs_nonneg _
  calc |-(2 * Real.pi)⁻¹| * (|N37_3.lift n z| * |Δ G z|) ≤ |-(2 * Real.pi)⁻¹| * (1 * |Δ G z|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2
    _ = _ := by rw [one_mul]

theorem tendsto_collarT_apply {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) {ns : ℕ → ℕ} (hns : StrictMono ns) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k => N37_3Ob.collarT hG hGc (ns k) z) atTop (𝓝 (lapDen G z)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / z.im)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop N)] with k hk
  rw [N37_3Ob.collarT_apply, lapDen, N37_3.lift_eq_one, one_mul]
  have h1 : (N : ℝ) ≤ ns k := Nat.cast_le.2 hk
  have h2 : 2 / z.im * z.im = 2 := by field_simp
  have h3 : (2 / z.im) * z.im ≤ ((ns k : ℝ) + 1) * z.im :=
    mul_le_mul_of_nonneg_right (by linarith) hz.le
  linarith

/-- **The moved kernel at a good stage, through the Green potential.** With collar tests of `G`
along a strictly increasing sequence with fast steps, at a good stage `a`, if the mean change
minus the move is the pairing with `greenPotV (chart) dom (−ΔG/2π) ∘ inv`, the patched kernel
moved by `r` is `gffLaw m`. -/
theorem map_NP_eq_gffLaw_pot {Mn : Stage → ℂ → ℝ} {q : ℝ} {b : ℕ → ℝ} {c' : ℝ}
    (hloc : ∀ a, LocallyIntegrableOn (Mn a) (points hWin))
    (hmeas : ∀ φ : HTest, Measurable fun a => ∫ z, Mn a z * φ z)
    {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    (hfastψ : ∀ k, eLpNorm (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (k + 1))) -
      T (N37_3Ob.collarT hG hGc (ns k))) 2 N37_3Nm.nu0 ≤ (1 / 2 : ℝ≥0∞) ^ k)
    {a : Stage} (ha : a ∈ N37_3Nm.goodS Mn q (fun k => N37_3Ob.collarT hG hGc (ns k)) b)
    {r : HField} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hid : ∀ j : HTest, regular hWin m j - regular hWin (Mn a) j - r j =
      ∫ w, greenPotV (N37_3Gm.chartS a).1 (N37_3Gm.chartS a).dom (lapDen G)
        ((N37_3Gm.chartS a).2.1 w) * j w) :
    (N37_3Nm.NP Mn q (fun k => N37_3Ob.collarT hG hGc (ns k)) b c' a).map (· + r) =
      gffLaw hWin m := by
  have hc := N37_3Gm.isConformal_chartS a
  set ψ : ℕ → HTest := fun k => N37_3Ob.collarT hG hGc (ns k) with hψ
  have hdom : ∀ k, tsupport (ψ k) ⊆ (N37_3Gm.chartS a).dom := ha.1
  obtain ⟨L₀, hL₀, hcov⟩ := N37_3Hm.exists_covVec_limit a ψ hdom hfastψ
  have hρc := continuous_lapDen hG hGc
  have hρs := hasCompactSupport_lapDen hGc
  obtain ⟨C, hC⟩ := hρs.exists_bound_of_continuous hρc
  obtain ⟨R, hR⟩ := hρs.isCompact.isBounded.subset_closedBall 0
  have hρR : ∀ z, R < ‖z‖ → lapDen G z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hR h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
  have key : ∀ j : HTest, ⟪covVec ((N37_3Gm.chartS a).dom : Set ℂ) (Chart.pushTest hc j), L₀⟫ =
      ∫ w, greenPotV (N37_3Gm.chartS a).1 (N37_3Gm.chartS a).dom (lapDen G)
        ((N37_3Gm.chartS a).2.1 w) * j w := fun j => by
    have h := inner_covVec_greenPotV (isConformalOnto_chart hc) hc.dom_subset
      (toDom (Chart.pushTest hc j) (Chart.tsupport_pushTest_subset hc j))
      (fun k => toDom (ψ k) (hdom k)) hρc.measurable (fun z => by
        simpa [Real.norm_eq_abs] using hC z) hρR
      (fun k z => abs_collarT_le hG hGc (ns k) z)
      (fun z hz => tendsto_collarT_apply hG hGc hns (hc.dom_subset hz)) hL₀
    refine h.trans ?_
    rw [← Chart.integral_mul_pushTest hc j]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show Chart.pushTest hc j z * _ = _
    ring
  refine N37_3Hm.map_NP_eq_gffLaw (Mn := Mn) (q := q) (ψ := ψ) (b := b) (c' := c') hloc hmeas
    hfastψ ha hm fun j => ?_
  rw [hid j, ← key j]
  exact hcov j

end Chart

/-! ### One mean for all the collar families -/

section Assemble

/-- `gffLaw` sees the mean only through its pairings with tests. -/
theorem gffLaw_congr_int {m m' : ℂ → ℝ} (h : ∀ φ : HTest, ∫ z, m z * φ z = ∫ z, m' z * φ z) :
    gffLaw hWin m = gffLaw hWin m' := by
  have e : (fun P : Measure HField => GFF P id m) = fun P => GFF P id m' := by
    funext P
    simp only [GFF, h]
  unfold gffLaw
  rw [e]

/-- The transported regular shift at a stage. -/
theorem rsh_regular (q : ℝ) (a : Stage) {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points hWin))
    (hf' : LocallyIntegrableOn (fun w => f ((N37_3Gm.chartS a).2.1 w)) (points hWin)) :
    N37_3Hc.rsh q (regular hWin f) a = regular hWin (fun w => f ((N37_3Gm.chartS a).2.1 w)) := by
  unfold N37_3Hc.rsh
  have h := N37_3Kr.active_add_regular (N37_3Hc.cleanStage a) (N37_3Gm.continuous_clean a)
    (N37_3Gm.clean_zero a) q 0 (N37_3K0.lifeT a) hf hf'
  rw [zero_add] at h
  rw [h, add_sub_cancel_left]

/-- A measurable family of laws moved by a measurable family of fields is measurable. -/
theorem measurable_map_shift {κ : Stage → Measure HField} (hκ : Measurable κ)
    (hκp : ∀ a, IsProbabilityMeasure (κ a)) {r : Stage → HField} (hr : Measurable r) :
    Measurable fun a => (κ a).map (· + r a) := by
  let K : Kernel Stage HField := ⟨κ, hκ⟩
  haveI : IsMarkovKernel K := ⟨hκp⟩
  have hg : Measurable fun p : Stage × HField => p.2 + r p.1 := by
    rw [N25_2.measurable_fld_iff]
    intro φ
    exact (N25_2.measurable_fld_iff.1 measurable_snd φ).add
      (N25_2.measurable_fld_iff.1 (hr.comp measurable_fst) φ)
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : (fun a => (κ a).map (· + r a) B) =
      fun a => K a (Prod.mk a ⁻¹' ((fun p : Stage × HField => p.2 + r p.1) ⁻¹' B)) := by
    funext a
    rw [Measure.map_apply (show Measurable fun x : HField => x + r a from
      hg.comp measurable_prodMk_left) hB]
    rfl
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left (κ := K) (hg hB)

theorem regular_sub_eq {m A B : ℂ → ℝ} (h1 : LocallyIntegrableOn m (points hWin))
    (h2 : LocallyIntegrableOn A (points hWin)) (h3 : LocallyIntegrableOn B (points hWin))
    (j : HTest) :
    regular hWin (fun w => m w + A w + B w) j - regular hWin m j - regular hWin A j =
      ∫ w, B w * j w := by
  have h := (h1.add h2).add h3
  show regular hWin (m + A + B) j - _ - _ = _
  rw [N25_2.regular_apply h, N25_2.regular_apply h1, N25_2.regular_apply h2]
  have i1 := N37_3.integrable_mul_test_of_loc h1 j
  have i2 := N37_3.integrable_mul_test_of_loc h2 j
  have i3 := N37_3.integrable_mul_test_of_loc h3 j
  have e : (fun z => (m + A + B) z * j z) = fun z => m z * j z + A z * j z + B z * j z := by
    funext z
    simp only [Pi.add_apply]
    ring
  have k1 : ∫ z, (m z * j z + A z * j z + B z * j z) =
      (∫ z, (m z * j z + A z * j z)) + ∫ z, B z * j z := integral_add (i1.add i2) i3
  have k2 : ∫ z, (m z * j z + A z * j z) = (∫ z, m z * j z) + ∫ z, A z * j z :=
    integral_add i1 i2
  rw [e, k1, k2]
  ring

/-- The candidate mean at a stage for one collar family: the mean, the transported shift, and the
transported Green potential of `−ΔG/2π`. -/
def potF (Mn : Stage → ℂ → ℝ) (G f : ℂ → ℝ) (a : Stage) (w : ℂ) : ℝ :=
  Mn a w + f ((N37_3Gm.chartS a).2.1 w) +
    greenPotV (N37_3Gm.chartS a).1 (N37_3Gm.chartS a).dom (lapDen G) ((N37_3Gm.chartS a).2.1 w)

/-- The moved patched kernel of one collar family at a good stage is the law of `potF`. -/
theorem law_potF {Mn : Stage → ℂ → ℝ} (hloc : ∀ a, LocallyIntegrableOn (Mn a) (points hWin))
    (hmeas : ∀ φ : HTest, Measurable fun a => ∫ z, Mn a z * φ z) (q : ℝ) {ψ : ℕ → HTest}
    {b : ℕ → ℝ} (c' : ℝ) {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) {ns : ℕ → ℕ} (hns : StrictMono ns)
    (hψ : ∀ k, ψ k = N37_3Ob.collarT hG hGc (ns k))
    (hfast : ∀ k, eLpNorm (fun T : HField => T (ψ (k + 1)) - T (ψ k)) 2 N37_3Nm.nu0 ≤
      (1 / 2 : ℝ≥0∞) ^ k)
    {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points hWin)) {a : Stage}
    (ha : a ∈ N37_3Nm.goodS Mn q ψ b)
    (h1 : LocallyIntegrableOn (fun w => f ((N37_3Gm.chartS a).2.1 w)) (points hWin))
    (h2 : LocallyIntegrableOn (fun w => greenPotV (N37_3Gm.chartS a).1 (N37_3Gm.chartS a).dom
        (lapDen G) ((N37_3Gm.chartS a).2.1 w)) (points hWin)) :
    (N37_3Nm.NP Mn q ψ b c' a).map (· + N37_3Hc.rsh q (regular hWin f) a) =
      gffLaw hWin (potF Mn G f a) := by
  obtain rfl : ψ = fun k => N37_3Ob.collarT hG hGc (ns k) := funext hψ
  rw [rsh_regular q a hf h1]
  have hm := ((hloc a).add h1).add h2
  have e : potF Mn G f a = Mn a + (fun w => f ((N37_3Gm.chartS a).2.1 w)) +
      (fun w => greenPotV (N37_3Gm.chartS a).1 (N37_3Gm.chartS a).dom (lapDen G)
        ((N37_3Gm.chartS a).2.1 w)) := rfl
  rw [e]
  exact map_NP_eq_gffLaw_pot (m := Mn a + (fun w => f ((N37_3Gm.chartS a).2.1 w)) +
      (fun w => greenPotV (N37_3Gm.chartS a).1 (N37_3Gm.chartS a).dom (lapDen G)
        ((N37_3Gm.chartS a).2.1 w))) hloc hmeas hG hGc hns hfast ha hm
    fun φ => regular_sub_eq (hloc a) h1 h2 φ

/-- A measurable index of a set containing the point, among countably many measurable sets. -/
theorem exists_first_mem {X : Type*} [MeasurableSpace X] (S : ℕ → Set X)
    (hS : ∀ j, MeasurableSet (S j)) :
    ∃ J : X → ℕ, Measurable J ∧ ∀ j a, a ∈ S j → a ∈ S (J a) := by
  classical
  have hp : ∀ a, ∃ N, a ∈ S N ∨ ∀ i, a ∉ S i := fun a => by
    by_cases h : ∃ i, a ∈ S i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, Or.inl hi⟩
    · push Not at h
      exact ⟨0, Or.inr h⟩
  refine ⟨fun a => Nat.find (hp a), measurable_find hp fun k => ?_, fun j a ha => ?_⟩
  · have e : {x | x ∈ S k ∨ ∀ i, x ∉ S i} = S k ∪ ⋂ i, (S i)ᶜ := by
      ext x
      simp
    rw [e]
    exact (hS k).union (MeasurableSet.iInter fun i => (hS i).compl)
  · rcases Nat.find_spec (hp a) with h | h
    · exact h
    · exact absurd ha (h j)

/-- Picking measurably among countably many measurable families. -/
theorem measurable_pick_ite {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {S : ℕ → Set X}
    (hS : ∀ j, MeasurableSet (S j)) {κ : ℕ → X → Measure Y} (hκ : ∀ j, Measurable (κ j))
    {ν : X → Measure Y} (hν : Measurable ν) {J : X → ℕ} (hJ : Measurable J) :
    Measurable fun a => @ite _ (a ∈ S (J a)) (Classical.propDecidable _) (κ (J a) a) (ν a) := by
  have hK : Measurable fun p : X × ℕ =>
      @ite _ (p.1 ∈ S p.2) (Classical.propDecidable _) (κ p.2 p.1) (ν p.1) :=
    measurable_from_prod_countable_left fun j => by
      classical
      exact Measurable.ite (hS j) (hκ j) hν
  exact hK.comp (measurable_id.prodMk hJ)

/-- **One mean for all the collar families.** If the candidate means of the families agree in
their pairings wherever two good sets meet, a single measurable family of laws `gffLaw ∘ M` is
reached by every moved patched kernel at its good stages. -/
theorem exists_mean_of_consistent {Mn : Stage → ℂ → ℝ}
    (hloc : ∀ a, LocallyIntegrableOn (Mn a) (points hWin))
    (hmeas : ∀ φ : HTest, Measurable fun a => ∫ z, Mn a z * φ z) (q : ℝ) {ψ : ℕ → ℕ → HTest}
    {b : ℕ → ℕ → ℝ} (c' : ℕ → ℝ) {G : ℕ → ℂ → ℝ}
    (hG : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G j)) (hGc : ∀ j, HasCompactSupport (G j))
    {ns : ℕ → ℕ → ℕ} (hns : ∀ j, StrictMono (ns j))
    (hψ : ∀ j k, ψ j k = N37_3Ob.collarT (hG j) (hGc j) (ns j k))
    (hfast : ∀ j k, eLpNorm (fun T : HField => T (ψ j (k + 1)) - T (ψ j k)) 2 N37_3Nm.nu0 ≤
      (1 / 2 : ℝ≥0∞) ^ k)
    {f : ℕ → ℂ → ℝ} (hf : ∀ j, LocallyIntegrableOn (f j) (points hWin))
    (hS : ∀ j, ∀ a ∈ N37_3Nm.goodS Mn q (ψ j) (b j),
      LocallyIntegrableOn (fun w => f j ((N37_3Gm.chartS a).2.1 w)) (points hWin) ∧
      LocallyIntegrableOn (fun w => greenPotV (N37_3Gm.chartS a).1 (N37_3Gm.chartS a).dom
        (lapDen (G j)) ((N37_3Gm.chartS a).2.1 w)) (points hWin))
    (hcons : ∀ j j', ∀ a ∈ N37_3Nm.goodS Mn q (ψ j) (b j), a ∈ N37_3Nm.goodS Mn q (ψ j') (b j') →
      ∀ φ : HTest, ∫ w, potF Mn (G j) (f j) a w * φ w = ∫ w, potF Mn (G j') (f j') a w * φ w) :
    ∃ M : Stage → ℂ → ℝ, Measurable (fun a => gffLaw hWin (M a)) ∧
      (∀ a, IsProbabilityMeasure (gffLaw hWin (M a))) ∧
      ∀ j, ∀ a ∈ N37_3Nm.goodS Mn q (ψ j) (b j),
        (N37_3Nm.NP Mn q (ψ j) (b j) (c' j) a).map
          (· + N37_3Hc.rsh q (regular hWin (f j)) a) = gffLaw hWin (M a) := by
  obtain ⟨J, hJm, hJ⟩ := exists_first_mem (fun j => N37_3Nm.goodS Mn q (ψ j) (b j))
    fun j => N37_3Nm.measurableSet_goodS q (ψ j) (b j) hloc hmeas
  have hlaw : ∀ j, ∀ a ∈ N37_3Nm.goodS Mn q (ψ j) (b j),
      (N37_3Nm.NP Mn q (ψ j) (b j) (c' j) a).map (· + N37_3Hc.rsh q (regular hWin (f j)) a) =
        gffLaw hWin (potF Mn (G j) (f j) a) := fun j a ha =>
    law_potF hloc hmeas q (c' j) (hG j) (hGc j) (hns j) (hψ j) (hfast j) (hf j) ha
      (hS j a ha).1 (hS j a ha).2
  have hprob : ∀ j a, IsProbabilityMeasure ((N37_3Nm.NP Mn q (ψ j) (b j) (c' j) a).map
      (· + N37_3Hc.rsh q (regular hWin (f j)) a)) := fun j a => by
    have := N37_3Nm.isProb_NP (q := q) (b := b j) hloc hmeas (hfast j) (c' := c' j) a
    have hr : Measurable fun F : HField => F + N37_3Hc.rsh q (regular hWin (f j)) a := by
      rw [N25_2.measurable_fld_iff]
      intro φ
      exact (N25_2.measurable_fld_iff.1 measurable_id φ).add_const _
    exact (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 this
  let M : Stage → ℂ → ℝ := fun a => @ite _ (a ∈ N37_3Nm.goodS Mn q (ψ (J a)) (b (J a)))
    (Classical.propDecidable _) (potF Mn (G (J a)) (f (J a)) a) (Mn a)
  have eM : ∀ a, gffLaw hWin (M a) = @ite _ (a ∈ N37_3Nm.goodS Mn q (ψ (J a)) (b (J a)))
      (Classical.propDecidable _) ((N37_3Nm.NP Mn q (ψ (J a)) (b (J a)) (c' (J a)) a).map
        (· + N37_3Hc.rsh q (regular hWin (f (J a))) a)) (gffLaw hWin (Mn a)) := fun a => by
    by_cases ha : a ∈ N37_3Nm.goodS Mn q (ψ (J a)) (b (J a))
    · simp only [M, if_pos ha]
      exact (hlaw _ a ha).symm
    · simp only [M, if_neg ha]
  refine ⟨M, ?_, fun a => ?_, fun j a ha => ?_⟩
  · have h := measurable_pick_ite (S := fun j => N37_3Nm.goodS Mn q (ψ j) (b j))
      (κ := fun j a => (N37_3Nm.NP Mn q (ψ j) (b j) (c' j) a).map
        (· + N37_3Hc.rsh q (regular hWin (f j)) a))
      (ν := fun a => gffLaw hWin (Mn a)) (J := J)
      (fun j => N37_3Nm.measurableSet_goodS q (ψ j) (b j) hloc hmeas)
      (fun j => measurable_map_shift (N37_3Nm.measurable_NP hloc hmeas (hfast j))
        (fun a => N37_3Nm.isProb_NP hloc hmeas (hfast j) a) (N37_3Hc.measurable_rsh q _))
      (N37_3.measurable_gffLaw_comp hloc hmeas) hJm
    have e : (fun a => gffLaw hWin (M a)) = fun a =>
        @ite _ (a ∈ N37_3Nm.goodS Mn q (ψ (J a)) (b (J a))) (Classical.propDecidable _)
          ((N37_3Nm.NP Mn q (ψ (J a)) (b (J a)) (c' (J a)) a).map
            (· + N37_3Hc.rsh q (regular hWin (f (J a))) a)) (gffLaw hWin (Mn a)) :=
      funext eM
    rw [e]
    exact h
  · rw [eM]
    by_cases ha : a ∈ N37_3Nm.goodS Mn q (ψ (J a)) (b (J a))
    · rw [if_pos ha]
      exact hprob _ a
    · rw [if_neg ha]
      exact N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (hloc a)
  · have ha' := hJ j a ha
    rw [hlaw j a ha]
    have e : M a = potF Mn (G (J a)) (f (J a)) a := by
      simp only [M, if_pos ha']
    rw [e]
    exact gffLaw_congr_int (hcons j _ a ha ha')

end Assemble

end IGBlueprint.Lib.N37_3Gr
