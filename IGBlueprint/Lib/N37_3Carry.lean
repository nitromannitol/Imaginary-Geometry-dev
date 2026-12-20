import IGBlueprint.Lib.N37_3GreenPot
import LQGMetric.Field.MarkovWeyl3
import LQGMetric.Papers.CONF.S3D127D1
import LQGMetric.Field.HarmLocA
import LQGMetric.Complex.HarmonicComp
import InteractingSLE.Spec.Supplement.Aux61Tools

/-!
# Node 37.3, the carried clause: a harmonic mean with the pairings of `potF`

The candidate mean `potF` of a collar family is a sum of the kernel mean, the transported shift
and the transported Green potential of `−ΔG/2π`. `gffLaw` only sees the pairings of a mean
(`N37_3Gr.gffLaw_congr_int`), so it may be replaced by any function with the same pairings. This
file shows that `potF` is weakly harmonic on `H` and gives a harmonic function on `H` with the
same pairings (`exists_harmonic_potF`). This is the first clause of `carried`.

* `laplacian_comp_holo_at`: `Δ(F ∘ m)(y) = |m'(y)|² ΔF(m y)` for `m` holomorphic near `y` (the
  global form is in SmallGammaGeodesics; the proof is repeated with a cutoff of `m`).
* `pullTc c f = 1_dom · f ∘ c.1`: the pullback of a test `f` of `H` through a conformal chart is
  smooth with compact support in the domain, and `−Δ(pullTc c f)/2π` is the chart push of
  `−Δf/2π` (`pushTest_lap_eq`).
* `integral_inv_mul_lap`: `∫ G(inv z) · (−Δf/2π)(z) dz = ∫ (−ΔG/2π) · pullTc c f` (Green's second
  identity on the domain).
* `integral_greenPot_mul_lap`: `∫ greenPotV(ρ)(inv z) · (−Δf/2π)(z) dz = ∫ 1_dom ρ · f ∘ c.1`
  (Fubini, and the Green representation `greenH_represent` on `H`).
* So `greenPotV(−ΔG/2π) ∘ inv − G ∘ inv` is weakly harmonic on `H` (`weak_potDiff`), and Weyl's
  lemma (`MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero`) gives `exists_harmonic_potF`.
* `locInt_greenPot_inv`: the transported Green potential of a bounded density of bounded support
  is locally integrable on `H` for every conformal chart (Tonelli, with Leo's bound
  `G_ℍ(w, z) ≤ log(1 + 2R) + logBump(z − w)` for `‖z‖ ≤ R`). With `locInt_shift_inv` this is
  the input `hS` of `N37_3Gr.exists_mean_of_consistent` at every stage (`hS_chartS`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Laplacian

namespace IGBlueprint.Lib.N37_3Cy

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE (Chart)
open IGBlueprint.Lib.N37_3Gr

/-! ### The Laplacian of a composition with a holomorphic map -/

section Chain

theorem bilin_scaleC (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a : ℂ) :
    B a a + B (Complex.I * a) (Complex.I * a) = ‖a‖ ^ 2 * (B 1 1 + B Complex.I Complex.I) := by
  have ea : a = a.re • (1 : ℂ) + a.im • Complex.I := by apply Complex.ext <;> simp
  have eb : Complex.I * a = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp
  have hn : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  calc B a a + B (Complex.I * a) (Complex.I * a)
      = B (a.re • (1 : ℂ) + a.im • Complex.I) (a.re • (1 : ℂ) + a.im • Complex.I) +
        B ((-a.im) • (1 : ℂ) + a.re • Complex.I) ((-a.im) • (1 : ℂ) + a.re • Complex.I) := by
          rw [← ea, ← eb]
    _ = (a.re ^ 2 + a.im ^ 2) * (B 1 1 + B Complex.I Complex.I) := by
          simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
          ring
    _ = ‖a‖ ^ 2 * (B 1 1 + B Complex.I Complex.I) := by rw [hn]

theorem fderiv_fderiv_compC {F : ℂ → ℝ} {Ψ : ℂ → ℂ} (hF : ContDiff ℝ 2 F) (hΨ : ContDiff ℝ 2 Ψ)
    (z m₀ m₁ : ℂ) :
    fderiv ℝ (fderiv ℝ (fun y => F (Ψ y))) z m₀ m₁ =
      fderiv ℝ (fderiv ℝ F) (Ψ z) (fderiv ℝ Ψ z m₀) (fderiv ℝ Ψ z m₁) +
        fderiv ℝ F (Ψ z) (fderiv ℝ (fderiv ℝ Ψ) z m₀ m₁) := by
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hd1 : fderiv ℝ (fun y => F (Ψ y)) = fun y => (fderiv ℝ F (Ψ y)).comp (fderiv ℝ Ψ y) :=
    funext fun y => fderiv_comp (g := F) (f := Ψ) y (hF.differentiable h2 (Ψ y))
      (hΨ.differentiable h2 y)
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right h11
  have hΨ1 : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨ.fderiv_right h11
  have hc : HasFDerivAt (fun y => fderiv ℝ F (Ψ y))
      ((fderiv ℝ (fderiv ℝ F) (Ψ z)).comp (fderiv ℝ Ψ z)) z :=
    ((hF1.differentiable one_ne_zero (Ψ z)).hasFDerivAt).comp z
      ((hΨ.differentiable h2 z).hasFDerivAt)
  have hd : HasFDerivAt (fun y => fderiv ℝ Ψ y) (fderiv ℝ (fderiv ℝ Ψ) z) z :=
    (hΨ1.differentiable one_ne_zero z).hasFDerivAt
  rw [hd1, (hc.clm_comp hd).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]

theorem laplacian_eq_ffC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (z : ℂ) :
    Δ f z = fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    Complex.orthonormalBasisOneI]
  simp [iteratedFDeriv_two_apply, Fin.sum_univ_two]

theorem laplacian_comp_holoC {F : ℂ → ℝ} {Ψ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ContDiff ℝ 2 F) (hΨ2 : ContDiff ℝ 2 Ψ) (hΨ : DifferentiableOn ℂ Ψ U) {z : ℂ}
    (hz : z ∈ U) :
    Δ (fun y => F (Ψ y)) z = ‖deriv Ψ z‖ ^ 2 * Δ F (Ψ z) := by
  have hdz : HasDerivAt Ψ (deriv Ψ z) z :=
    ((hΨ z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hD : ∀ m : ℂ, fderiv ℝ Ψ z m = Complex.I ^ 0 * (m * deriv Ψ z) := fun m => by
    rw [(hdz.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hD1 : fderiv ℝ Ψ z 1 = deriv Ψ z := by rw [hD]; simp
  have hDI : fderiv ℝ Ψ z Complex.I = Complex.I * deriv Ψ z := by rw [hD]; simp
  have hharm : Δ Ψ z = 0 :=
    ((hΨ.analyticAt (hU.mem_nhds hz)).harmonicAt).2.self_of_nhds
  rw [laplacian_eq_ffC] at hharm
  rw [laplacian_eq_ffC, laplacian_eq_ffC, fderiv_fderiv_compC hF hΨ2,
    fderiv_fderiv_compC hF hΨ2, hD1, hDI]
  have hlin : fderiv ℝ F (Ψ z) (fderiv ℝ (fderiv ℝ Ψ) z 1 1) +
      fderiv ℝ F (Ψ z) (fderiv ℝ (fderiv ℝ Ψ) z Complex.I Complex.I) = 0 := by
    rw [← map_add, hharm, map_zero]
  have key := bilin_scaleC (fderiv ℝ (fderiv ℝ F) (Ψ z)) (deriv Ψ z)
  linear_combination key + hlin

/-- **Conformal covariance of the Laplacian, local form**: for `m` holomorphic on an open set
`V ∋ y`, `Δ(F ∘ m)(y) = |m'(y)|² ΔF(m y)`. -/
theorem laplacian_comp_holo_at {F : ℂ → ℝ} {m : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hF : ContDiff ℝ 2 F) (hm : DifferentiableOn ℂ m V) {y : ℂ} (hy : y ∈ V) :
    Δ (fun z => F (m z)) y = ‖deriv m y‖ ^ 2 * Δ F (m y) := by
  obtain ⟨χ, hχd, -, -, hχV, hχ1⟩ :=
    FrozenMart.exists_cutoff_of_isCompact (isCompact_singleton (x := y)) hV
      (singleton_subset_iff.2 hy)
  set Ψ : ℂ → ℂ := fun z => (χ z : ℂ) * m z with hΨdef
  have hmc : ContDiffOn ℝ 2 m V := (hm.contDiffOn hV).restrict_scalars ℝ
  have hΨ2 : ContDiff ℝ 2 Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ V
    · have h1 : ContDiffAt ℝ 2 (fun z => (χ z : ℂ)) x :=
        (Complex.ofRealCLM.contDiff.comp (hχd.of_le (by norm_num))).contDiffAt
      exact h1.mul ((hmc x hx).contDiffAt (hV.mem_nhds hx))
    · have hx' : x ∉ tsupport χ := fun h => hx (hχV h)
      have : Ψ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx'] with z hz
        simp [hΨdef, image_eq_zero_of_notMem_tsupport hz]
      exact contDiffAt_const.congr_of_eventuallyEq this
  obtain ⟨t, ht1, hto, hyt⟩ := eventually_nhds_iff.1 (hχ1 y rfl)
  have hU : IsOpen (t ∩ V) := hto.inter hV
  have hΨm : EqOn Ψ m (t ∩ V) := fun z hz => by
    have : χ z = 1 := ht1 z hz.1
    simp [hΨdef, this]
  have hΨd : DifferentiableOn ℂ Ψ (t ∩ V) := (hm.mono inter_subset_right).congr hΨm
  have hev : Ψ =ᶠ[𝓝 y] m := Filter.eventuallyEq_of_mem (hU.mem_nhds ⟨hyt, hy⟩) hΨm
  have key := laplacian_comp_holoC hU hF hΨ2 hΨd ⟨hyt, hy⟩
  have hev2 : (fun z => F (Ψ z)) =ᶠ[𝓝 y] fun z => F (m z) := hev.fun_comp F
  rw [← (InnerProductSpace.laplacian_congr_nhds hev2).eq_of_nhds, key, hev.deriv_eq,
    hev.eq_of_nhds]

end Chain

/-! ### Pulling a test of `H` back through a chart -/

section Pull

variable {c : Chart}

/-- The pullback `1_dom · f ∘ c.1` of a function on `H` to the chart domain. -/
def pullTc (c : Chart) (f : ℂ → ℝ) : ℂ → ℝ := (c.dom : Set ℂ).indicator fun y => f (c.1 y)

theorem pullT_eq_zero (hc : c.IsConformal) {f : ℂ → ℝ} {y : ℂ}
    (hy : y ∉ c.2.1 '' tsupport f) : pullTc c f y = 0 := by
  by_cases hyV : y ∈ (c.dom : Set ℂ)
  · rw [pullTc, indicator_of_mem hyV]
    exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨c.1 y, h, hc.inv_fwd hyV⟩
  · rw [pullTc, indicator_of_notMem hyV]

theorem isCompact_inv_tsupport (hc : c.IsConformal) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) :
    IsCompact (c.2.1 '' tsupport f) :=
  hf.2.1.isCompact.image_of_continuousOn (hc.1.continuousOn.mono hf.2.2)

theorem inv_tsupport_subset (hc : c.IsConformal) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) :
    c.2.1 '' tsupport f ⊆ c.dom := by
  rintro _ ⟨z, hz, rfl⟩
  exact hc.inv_mem_dom (hf.2.2 hz)

theorem contDiff_pullT (hc : c.IsConformal) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pullTc c f) := by
  have hm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c.1 c.dom :=
    (hc.differentiableOn_fwd.contDiffOn c.dom.isOpen).restrict_scalars ℝ
  refine contDiff_of_contDiffOn_of_support_subset c.dom.isOpen (isCompact_inv_tsupport hc hf)
    (inv_tsupport_subset hc hf) ?_ fun y hy => pullT_eq_zero hc hy
  exact (hf.1.comp_contDiffOn hm).congr fun y hy => by rw [pullTc, indicator_of_mem hy]; rfl

theorem hasCompactSupport_pullT (hc : c.IsConformal) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) :
    HasCompactSupport (pullTc c f) :=
  HasCompactSupport.intro (isCompact_inv_tsupport hc hf) fun _ hy => pullT_eq_zero hc hy

theorem tsupport_pullT (hc : c.IsConformal) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) :
    tsupport (pullTc c f) ⊆ c.2.1 '' tsupport f :=
  closure_minimal (fun _ hy => by_contra fun h => hy (pullT_eq_zero hc h))
    (isCompact_inv_tsupport hc hf).isClosed

/-- `−Δ(pullTc c f)/2π` is the chart push of `−Δf/2π`. -/
theorem lapDen_pullT (hc : c.IsConformal) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) (y : ℂ) :
    lapDen (pullTc c f) y =
      (c.dom : Set ℂ).indicator (fun y => ‖deriv c.1 y‖ ^ 2 * lapDen f (c.1 y)) y := by
  by_cases hy : y ∈ (c.dom : Set ℂ)
  · rw [indicator_of_mem hy, lapDen, lapDen]
    have hev : pullTc c f =ᶠ[𝓝 y] fun z => f (c.1 z) :=
      Filter.eventuallyEq_of_mem (c.dom.isOpen.mem_nhds hy) fun z hz => by
        rw [pullTc, indicator_of_mem hz]
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
      laplacian_comp_holo_at c.dom.isOpen (hf.1.of_le (by norm_num)) hc.differentiableOn_fwd hy]
    ring
  · rw [indicator_of_notMem hy, lapDen,
      laplacian_eq_zero_of_notMem_tsupport_greenh fun h =>
        hy (inv_tsupport_subset hc hf (tsupport_pullT hc hf h)), mul_zero]

end Pull

/-! ### Two pairing identities on the chart domain -/

section Ident

variable {c : Chart}

/-- The chart push of `−Δf/2π` is `−Δ(pullTc c f)/2π`. -/
theorem coe_pushTest_lap (hc : c.IsConformal) (σ : HTest) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H)
    (hσ : ∀ z, σ z = lapDen f z) : ⇑(InteractingSLE.Chart.pushTest hc σ) = lapDen (pullTc c f) := by
  rw [InteractingSLE.Chart.coe_pushTest]
  funext y
  rw [lapDen_pullT hc hf]
  simp only [hσ]

/-- **Green's second identity through the chart**:
`∫ G(inv z) · (−Δf/2π)(z) dz = ∫ (−ΔG/2π) · pullTc c f`. -/
theorem integral_inv_mul_lap (hc : c.IsConformal) {G : ℂ → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (σ : HTest) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace H) (hσ : ∀ z, σ z = lapDen f z) :
    ∫ z, G (c.2.1 z) * σ z = ∫ x, lapDen G x * pullTc c f x := by
  rw [← InteractingSLE.Chart.integral_mul_pushTest hc σ G, coe_pushTest_lap hc σ hf hσ]
  simp only [lapDen]
  have e := LQGMetric.CONF.ZBM.integral_mul_laplacian_comm (hG.of_le (by norm_num))
    ((contDiff_pullT hc hf).of_le (by norm_num)) (hasCompactSupport_pullT hc hf)
  calc ∫ x, G x * (-(2 * Real.pi)⁻¹ * Δ (pullTc c f) x)
      = -(2 * Real.pi)⁻¹ * ∫ x, G x * Δ (pullTc c f) x := by
        rw [← integral_const_mul]; congr 1; funext x; ring
    _ = -(2 * Real.pi)⁻¹ * ∫ x, pullTc c f x * Δ G x := by rw [e]
    _ = ∫ x, -(2 * Real.pi)⁻¹ * Δ G x * pullTc c f x := by
        rw [← integral_const_mul]; congr 1; funext x; ring

/-- **The Green potential against a Laplacian**: for `ρ` bounded with bounded support,
`∫ greenPotV(ρ)(inv z) · (−Δf/2π)(z) dz = ∫ 1_dom ρ · f ∘ c.1`. -/
theorem integral_greenPot_mul_lap (hc : c.IsConformal) {ρ : ℂ → ℝ} (hρm : Measurable ρ)
    {C R : ℝ} (hρC : ∀ z, |ρ z| ≤ C) (hρR : ∀ z, R < ‖z‖ → ρ z = 0) (σ : HTest)
    {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) (hσ : ∀ z, σ z = lapDen f z) :
    ∫ z, greenPotV c.1 c.dom ρ (c.2.1 z) * σ z =
      ∫ x, (c.dom : Set ℂ).indicator ρ x * f (c.1 x) := by
  have hm := isConformalOnto_chart hc
  have hVH : (c.dom : Set ℂ) ⊆ H := hc.dom_subset
  set τ := InteractingSLE.Chart.pushTest hc σ with hτ
  rw [← InteractingSLE.Chart.integral_mul_pushTest hc σ (greenPotV c.1 c.dom ρ)]
  have hτ0 : ∀ x ∉ (c.dom : Set ℂ), τ x = 0 := fun x hx => by
    rw [hτ, InteractingSLE.Chart.coe_pushTest, indicator_of_notMem hx]
  have hρ0 : ∀ x ∉ (c.dom : Set ℂ), (c.dom : Set ℂ).indicator ρ x = 0 := fun x hx =>
    indicator_of_notMem hx _
  have hindρ : ∀ z, |(c.dom : Set ℂ).indicator ρ z| ≤ |ρ z| := fun z => by
    by_cases hz : z ∈ (c.dom : Set ℂ)
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, abs_zero]; exact abs_nonneg _
  obtain ⟨Cτ, hCτ⟩ := τ.hasCompactSupport.exists_bound_of_continuous τ.continuous
  obtain ⟨Rτ, hRτ⟩ := τ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  have hτR : ∀ z, Rτ < ‖z‖ → τ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hRτ h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
  have hD := integrable_domK hm hVH τ.continuous.measurable hρm
    (fun z => by simpa [Real.norm_eq_abs] using hCτ z) hρC hτR hρR
  have hint : Integrable (greenInt c.1 c.dom τ ((c.dom : Set ℂ).indicator ρ))
      ((volume : Measure ℂ).prod volume) :=
    hD.mono' (measurable_greenInt hm τ.continuous.measurable
      (hρm.indicator c.dom.isOpen.measurableSet)).aestronglyMeasurable
      (ae_ne_diag.mono fun p hp => by
        rw [Real.norm_eq_abs]
        exact abs_greenInt_le hm hτ0 hρ0 hindρ hp)
  have e1 : ∫ y, greenPotV c.1 c.dom ρ y * τ y =
      ∫ p, greenInt c.1 c.dom τ ((c.dom : Set ℂ).indicator ρ) p
        ∂((volume : Measure ℂ).prod volume) := by
    rw [integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [greenPotV, ← integral_mul_const]
    congr 1
    funext x
    simp only [greenInt]
    ring
  rw [e1, integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  by_cases hx : x ∈ (c.dom : Set ℂ)
  · rw [indicator_of_mem hx]
    have hmx : c.1 x ∈ H := hc.fwd_mem hx
    have inner : ∫ y, greenInt c.1 c.dom τ ((c.dom : Set ℂ).indicator ρ) (y, x) =
        ρ x * ∫ y, greenH (confMod c.1 c.dom y) (c.1 x) * τ y := by
      rw [← integral_const_mul]
      congr 1
      funext y
      simp only [greenInt, indicator_of_mem hx, confMod_eqOn hx]
      ring
    rw [inner]
    congr 1
    have hpush := InteractingSLE.Chart.integral_mul_pushTest hc σ
      (fun y => greenH (confMod c.1 c.dom y) (c.1 x))
    rw [hτ, hpush, ← greenH_represent hf (H_subset_Hbar_K3 hmx)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    by_cases hw : w ∈ H
    · rw [confMod_eqOn (hc.inv_mem_dom hw), hc.2.2 w hw, greenH_symm, hσ]
      rfl
    · have hσw : σ w = 0 := σ.zero_on_compl hw
      have hfw : greenDensity f w = 0 := by
        rw [← show lapDen f w = greenDensity f w from rfl, ← hσ, hσw]
      rw [hσw, hfw, mul_zero, mul_zero]
  · simp only [greenInt, indicator_of_notMem hx, mul_zero, zero_mul, integral_zero]

end Ident

/-! ### Weyl's lemma on `H`, and the harmonic replacement -/

section Weyl

/-- A locally integrable function on `H` paired with a test is integrable. -/
theorem integrable_mul_htest {F : ℂ → ℝ} (hF : LocallyIntegrableOn F (points hWin)) (φ : HTest) :
    Integrable (fun z => F z * φ z) := by
  have hK := φ.hasCompactSupport.isCompact
  have h1 : IntegrableOn F (tsupport φ) := hF.integrableOn_compact_subset φ.tsupport_subset hK
  have h2 : IntegrableOn (fun z => F z * φ z) (tsupport φ) :=
    h1.mul_continuousOn φ.continuous.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h2
  exact subset_tsupport _ (right_ne_zero_of_mul hz)

theorem locInt_harmH {g : ℂ → ℝ} (hg : Harmonic H g) :
    LocallyIntegrableOn g (points hWin) :=
  ContinuousOn.locallyIntegrableOn (fun z hz => (hg z hz).1.continuousAt.continuousWithinAt)
    isOpen_H.measurableSet

/-- **Weyl's lemma on `H`**: a locally integrable function whose pairings with `−Δf/2π` vanish
for every test `f` of `H` has a harmonic function on `H` with the same pairings. -/
theorem exists_harmonic_of_weak {F : ℂ → ℝ} (hF : LocallyIntegrableOn F (points hWin))
    (h : ∀ f ∈ zeroSpace H, ∀ σ : HTest, (∀ z, σ z = lapDen f z) → ∫ z, F z * σ z = 0) :
    ∃ g, Harmonic H g ∧ ∀ φ : HTest, ∫ z, g z * φ z = ∫ z, F z * φ z := by
  obtain ⟨g, hg, hT⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero (regular hWin F)
    fun f => by
      rw [N25_2.regular_apply hF]
      exact h f.1 f.2 _ fun z => rfl
  exact ⟨g, hg, fun φ => by rw [← hT φ, N25_2.regular_apply hF]⟩

variable {c : Chart}

theorem locInt_inv (hc : c.IsConformal) {G : ℂ → ℝ} (hG : Continuous G) :
    LocallyIntegrableOn (fun z => G (c.2.1 z)) (points hWin) :=
  ContinuousOn.locallyIntegrableOn (hG.comp_continuousOn hc.1.continuousOn)
    isOpen_H.measurableSet

/-- **`greenPotV(−ΔG/2π) ∘ inv − G ∘ inv` is weakly harmonic on `H`.** -/
theorem weak_potDiff (hc : c.IsConformal) {G : ℂ → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hP : LocallyIntegrableOn (fun z => greenPotV c.1 c.dom (lapDen G) (c.2.1 z)) (points hWin))
    {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) (σ : HTest) (hσ : ∀ z, σ z = lapDen f z) :
    ∫ z, (greenPotV c.1 c.dom (lapDen G) (c.2.1 z) - G (c.2.1 z)) * σ z = 0 := by
  obtain ⟨Cρ, hCρ⟩ := (hasCompactSupport_lapDen hGc).exists_bound_of_continuous
    (continuous_lapDen hG hGc)
  obtain ⟨Rρ, hRρ⟩ := (hasCompactSupport_lapDen hGc).isCompact.isBounded.subset_closedBall 0
  have hρR : ∀ z, Rρ < ‖z‖ → lapDen G z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hRρ h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
  have i1 := integrable_mul_htest hP σ
  have i2 := integrable_mul_htest (locInt_inv hc hG.continuous) σ
  simp only [sub_mul]
  rw [integral_sub i1 i2, integral_greenPot_mul_lap hc (continuous_lapDen hG hGc).measurable
    (fun z => by simpa [Real.norm_eq_abs] using hCρ z) hρR σ hf hσ,
    integral_inv_mul_lap hc hG σ hf hσ, sub_eq_zero]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ (c.dom : Set ℂ)
  · simp only [indicator_of_mem hx, pullTc]
  · simp only [indicator_of_notMem hx, pullTc, mul_zero, zero_mul]

/-- **The harmonic replacement of `greenPotV(−ΔG/2π) ∘ inv − G ∘ inv`.** -/
theorem exists_harmonic_potDiff (hc : c.IsConformal) {G : ℂ → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hP : LocallyIntegrableOn (fun z => greenPotV c.1 c.dom (lapDen G) (c.2.1 z))
      (points hWin)) :
    ∃ g, Harmonic H g ∧ ∀ φ : HTest, ∫ z, g z * φ z =
      ∫ z, (greenPotV c.1 c.dom (lapDen G) (c.2.1 z) - G (c.2.1 z)) * φ z :=
  exists_harmonic_of_weak (hP.sub (locInt_inv hc hG.continuous))
    fun f hf σ hσ => weak_potDiff hc hG hGc hP hf σ hσ

end Weyl


/-! ### Local integrability of the transported Green potential -/

section LocInt

variable {c : Chart}

/-- The integrand of the transported Green potential in the variables `(z, y)`. -/
def gpInt (c : Chart) (ρ : ℂ → ℝ) (p : ℂ × ℂ) : ℝ :=
  (c.dom : Set ℂ).indicator ρ p.2 * greenH p.1 (confMod c.1 c.dom p.2)

theorem greenPot_inv_eq (hc : c.IsConformal) (ρ : ℂ → ℝ) {z : ℂ} (hz : z ∈ H) :
    greenPotV c.1 c.dom ρ (c.2.1 z) = ∫ y, gpInt c ρ (z, y) := by
  rw [greenPotV, confMod_eqOn (hc.inv_mem_dom hz), hc.2.2 z hz]
  rfl

theorem lintegral_gpInt_le (hc : c.IsConformal) (ρ : ℂ → ℝ) {K : Set ℂ} (hKm : MeasurableSet K)
    (hKH : K ⊆ H) {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ z ∈ K, ‖z‖ ≤ R) (y : ℂ) :
    ∫⁻ z in K, ‖gpInt c ρ (z, y)‖ₑ ≤ ENNReal.ofReal |ρ y| *
      (ENNReal.ofReal (Real.log (1 + 2 * R)) * volume K +
        ∫⁻ u, ENNReal.ofReal (InteractingSLE.GB7a.logBump u)) := by
  by_cases hy : y ∈ (c.dom : Set ℂ)
  · have hmy : c.1 y ∈ H := hc.fwd_mem hy
    have hL : 0 ≤ Real.log (1 + 2 * R) := Real.log_nonneg (by linarith)
    have hne : ∀ᵐ z ∂(volume.restrict K), z ≠ c.1 y := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp
    calc ∫⁻ z in K, ‖gpInt c ρ (z, y)‖ₑ
        ≤ ∫⁻ z in K, ENNReal.ofReal |ρ y| * (ENNReal.ofReal (Real.log (1 + 2 * R)) +
            ENNReal.ofReal (InteractingSLE.GB7a.logBump (z - c.1 y))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hne, ae_restrict_mem hKm] with z hz hzK
          have hzH : z ∈ H := hKH hzK
          have hG0 : 0 ≤ greenH z (c.1 y) :=
            greenH_nonneg (H_subset_Hbar_K3 hzH) (H_subset_Hbar_K3 hmy) hz
          have hG : greenH z (c.1 y) ≤ Real.log (1 + 2 * R) +
              InteractingSLE.GB7a.logBump (z - c.1 y) := by
            rw [greenH_symm]
            exact InteractingSLE.GB7a.greenH_le_log_add hmy hzH (hKR z hzK) (Ne.symm hz)
          simp only [gpInt, indicator_of_mem hy, confMod_eqOn hy]
          rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_of_nonneg hG0,
            ← ENNReal.ofReal_add hL (InteractingSLE.GB7a.logBump_nonneg _)]
          gcongr
      _ = ENNReal.ofReal |ρ y| * (ENNReal.ofReal (Real.log (1 + 2 * R)) * volume K +
            ∫⁻ z in K, ENNReal.ofReal (InteractingSLE.GB7a.logBump (z - c.1 y))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left measurable_const, setLIntegral_const]
      _ ≤ _ := by
          refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
          calc ∫⁻ z in K, ENNReal.ofReal (InteractingSLE.GB7a.logBump (z - c.1 y))
              ≤ ∫⁻ z, ENNReal.ofReal (InteractingSLE.GB7a.logBump (z - c.1 y)) :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ u, ENNReal.ofReal (InteractingSLE.GB7a.logBump u) :=
                lintegral_sub_right_eq_self (fun u => ENNReal.ofReal
                  (InteractingSLE.GB7a.logBump u)) (c.1 y)
  · have h0 : ∀ z, gpInt c ρ (z, y) = 0 := fun z => by
      simp only [gpInt, indicator_of_notMem hy, zero_mul]
    simp only [h0, enorm_zero, lintegral_zero, zero_le]

/-- **The transported Green potential is locally integrable on `H`**, for every conformal chart
and every bounded density of bounded support. -/
theorem locInt_greenPot_inv (hc : c.IsConformal) {ρ : ℂ → ℝ} (hρm : Measurable ρ) {C R : ℝ}
    (hρC : ∀ z, |ρ z| ≤ C) (hρR : ∀ z, R < ‖z‖ → ρ z = 0) :
    LocallyIntegrableOn (fun z => greenPotV c.1 c.dom ρ (c.2.1 z)) (points hWin) := by
  refine (locallyIntegrableOn_iff isOpen_H.isLocallyClosed).2 fun K hKH hK => ?_
  obtain ⟨S, hS⟩ := hK.isBounded.subset_closedBall 0
  have hKR : ∀ z ∈ K, ‖z‖ ≤ max S 0 := fun z hz => by
    have := hS hz
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hm := isConformalOnto_chart hc
  have hgm : Measurable (gpInt c ρ) :=
    ((hρm.indicator c.dom.isOpen.measurableSet).comp measurable_snd).mul
      (measurable_greenH.comp (measurable_fst.prodMk ((measurable_confMod hm).comp measurable_snd)))
  set Cst := ENNReal.ofReal (Real.log (1 + 2 * max S 0)) * volume K +
    ∫⁻ u, ENNReal.ofReal (InteractingSLE.GB7a.logBump u) with hCst
  have hCst_lt : Cst < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top,
      InteractingSLE.GB7a.integrable_logBump.lintegral_lt_top⟩
  have hρfin : ∫⁻ y, ENNReal.ofReal |ρ y| < ⊤ := by
    calc ∫⁻ y, ENNReal.ofReal |ρ y|
        ≤ ∫⁻ y, (Metric.closedBall (0 : ℂ) R).indicator (fun _ => ENNReal.ofReal C) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Metric.closedBall (0 : ℂ) R
          · rw [indicator_of_mem hy]; exact ENNReal.ofReal_le_ofReal (hρC y)
          · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
            rw [hρR y hy, abs_zero, ENNReal.ofReal_zero]; exact zero_le
      _ = ENNReal.ofReal C * volume (Metric.closedBall (0 : ℂ) R) :=
          lintegral_indicator_const measurableSet_closedBall _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  have hint : Integrable (gpInt c ρ) ((volume.restrict K).prod volume) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod_symm _ hgm.enorm.aemeasurable]
    calc ∫⁻ y, ∫⁻ z in K, ‖gpInt c ρ (z, y)‖ₑ ≤ ∫⁻ y, ENNReal.ofReal |ρ y| * Cst :=
          lintegral_mono fun y => lintegral_gpInt_le hc ρ hK.measurableSet hKH
            (le_max_right _ _) hKR y
      _ = (∫⁻ y, ENNReal.ofReal |ρ y|) * Cst :=
          lintegral_mul_const _
            (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hρm))
      _ < ⊤ := ENNReal.mul_lt_top hρfin hCst_lt
  refine hint.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact (greenPot_inv_eq hc ρ (hKH hz)).symm

end LocInt

/-! ### The harmonic mean with the pairings of `potF` -/

section Mean

variable {c : Chart}

theorem locInt_greenPot_lapDen (hc : c.IsConformal) {G : ℂ → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G) :
    LocallyIntegrableOn (fun z => greenPotV c.1 c.dom (lapDen G) (c.2.1 z)) (points hWin) := by
  obtain ⟨Cρ, hCρ⟩ := (hasCompactSupport_lapDen hGc).exists_bound_of_continuous
    (continuous_lapDen hG hGc)
  obtain ⟨Rρ, hRρ⟩ := (hasCompactSupport_lapDen hGc).isCompact.isBounded.subset_closedBall 0
  refine locInt_greenPot_inv hc (continuous_lapDen hG hGc).measurable
    (fun z => by simpa [Real.norm_eq_abs] using hCρ z) (R := Rρ) fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => ?_
  have := hRρ h
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- The transported shift `(U − G) ∘ inv` is locally integrable on `H` for `U` harmonic on `H`
and `G` continuous. -/
theorem locInt_shift_inv (hc : c.IsConformal) {U G : ℂ → ℝ} (hU : Harmonic H U)
    (hG : Continuous G) : LocallyIntegrableOn (fun w => (U - G) (c.2.1 w)) (points hWin) :=
  ((locInt_harmH (harmonicOnNhd_comp_holo isOpen_H isOpen_H hU hc.1 hc.2.1)).sub
    (locInt_inv hc hG))

/-- **The integrability input `hS` of `N37_3Gr.exists_mean_of_consistent`, at every stage.** -/
theorem hS_chartS {U G : ℂ → ℝ} (hU : Harmonic H U) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (a : Stage) :
    LocallyIntegrableOn (fun w => (U - G) ((N37_3Gm.chartS a).2.1 w)) (points hWin) ∧
      LocallyIntegrableOn (fun w => greenPotV (N37_3Gm.chartS a).1 (N37_3Gm.chartS a).dom
        (lapDen G) ((N37_3Gm.chartS a).2.1 w)) (points hWin) :=
  ⟨locInt_shift_inv (N37_3Gm.isConformal_chartS a) hU hG.continuous,
    locInt_greenPot_lapDen (N37_3Gm.isConformal_chartS a) hG hGc⟩

end Mean

section Mean2

theorem integral_add3_mul {A B D : ℂ → ℝ} (hA : LocallyIntegrableOn A (points hWin))
    (hB : LocallyIntegrableOn B (points hWin)) (hD : LocallyIntegrableOn D (points hWin))
    (φ : HTest) :
    ∫ z, (A z + B z + D z) * φ z = (∫ z, A z * φ z) + (∫ z, B z * φ z) + ∫ z, D z * φ z := by
  have i1 := integrable_mul_htest hA φ
  have i2 := integrable_mul_htest hB φ
  have i3 := integrable_mul_htest hD φ
  calc ∫ z, (A z + B z + D z) * φ z = ∫ z, ((A z * φ z + B z * φ z) + D z * φ z) := by
        congr 1; funext z; ring
    _ = (∫ z, (A z * φ z + B z * φ z)) + ∫ z, D z * φ z :=
        integral_add (f := fun z => A z * φ z + B z * φ z) (i1.add i2) i3
    _ = _ := by rw [integral_add i1 i2]

/-- **A harmonic mean with the pairings of `potF`.** Suppose the kernel mean `Mn a` is harmonic
on `H`, the transported shift is `(U − G) ∘ inv` with `U` harmonic on `H`, and the transported
Green potential is locally integrable on `H`. Then `potF` has the pairings of the harmonic
function `Mn a + U ∘ inv + g`, where `g` is harmonic on `H` with the pairings of
`greenPotV(−ΔG/2π) ∘ inv − G ∘ inv`. -/
theorem exists_paired_potF {Mn : Stage → ℂ → ℝ} (a : Stage) (hMn : Harmonic H (Mn a))
    {U G : ℂ → ℝ} (hU : Harmonic H U) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) :
    ∃ M : ℂ → ℝ, Harmonic H M ∧
      (∃ g, Harmonic H g ∧
        (∀ φ : HTest, ∫ z, g z * φ z =
          ∫ z, (greenPotV (N37_3Gm.chartS a).1 (N37_3Gm.chartS a).dom (lapDen G)
            ((N37_3Gm.chartS a).2.1 z) - G ((N37_3Gm.chartS a).2.1 z)) * φ z) ∧
        M = fun w => Mn a w + U ((N37_3Gm.chartS a).2.1 w) + g w) ∧
      ∀ φ : HTest, ∫ z, M z * φ z = ∫ z, potF Mn G (U - G) a z * φ z := by
  have hc := N37_3Gm.isConformal_chartS a
  set c := N37_3Gm.chartS a with hcdef
  have hP := locInt_greenPot_lapDen hc hG hGc
  obtain ⟨g, hg, hgφ⟩ := exists_harmonic_potDiff hc hG hGc hP
  have hUi : Harmonic H fun w => U (c.2.1 w) :=
    harmonicOnNhd_comp_holo isOpen_H isOpen_H hU hc.1 hc.2.1
  refine ⟨fun w => Mn a w + U (c.2.1 w) + g w, fun z hz => ?_, ⟨g, hg, hgφ, rfl⟩, fun φ => ?_⟩
  · exact ((hMn z hz).add (hUi z hz)).add (hg z hz)
  · have hD : LocallyIntegrableOn (fun z => greenPotV c.1 c.dom (lapDen G) (c.2.1 z) -
        G (c.2.1 z)) (points hWin) := hP.sub (locInt_inv hc hG.continuous)
    have e : ∀ z, potF Mn G (U - G) a z =
        Mn a z + U (c.2.1 z) + (greenPotV c.1 c.dom (lapDen G) (c.2.1 z) - G (c.2.1 z)) :=
      fun z => by simp only [potF, Pi.sub_apply, hcdef]; ring
    simp only [e]
    have h1 := integral_add3_mul (locInt_harmH hMn) (locInt_harmH hUi)
      (locInt_harmH hg) φ
    have h2 := integral_add3_mul (locInt_harmH hMn) (locInt_harmH hUi) hD φ
    rw [h1, h2, hgφ φ]

theorem exists_harmonic_potF {Mn : Stage → ℂ → ℝ} (a : Stage) (hMn : Harmonic H (Mn a))
    {U G : ℂ → ℝ} (hU : Harmonic H U) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) :
    ∃ M : ℂ → ℝ, Harmonic H M ∧
      (∃ g, Harmonic H g ∧ M = fun w => Mn a w + U ((N37_3Gm.chartS a).2.1 w) + g w) ∧
      ∀ φ : HTest, ∫ z, M z * φ z = ∫ z, potF Mn G (U - G) a z * φ z := by
  obtain ⟨M, hM, ⟨g, hg, -, he⟩, hp⟩ := exists_paired_potF a hMn hU hG hGc
  exact ⟨M, hM, ⟨g, hg, he⟩, hp⟩

/-- **The law of `potF` is the law of a harmonic mean** of the form `Mn a + U ∘ inv + g`. -/
theorem gffLaw_potF_harmonic {Mn : Stage → ℂ → ℝ} (a : Stage) (hMn : Harmonic H (Mn a))
    {U G : ℂ → ℝ} (hU : Harmonic H U) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) :
    ∃ M : ℂ → ℝ, Harmonic H M ∧
      (∃ g, Harmonic H g ∧ M = fun w => Mn a w + U ((N37_3Gm.chartS a).2.1 w) + g w) ∧
      gffLaw hWin (potF Mn G (U - G) a) = gffLaw hWin M := by
  obtain ⟨M, hM, hMg, hMφ⟩ := exists_harmonic_potF a hMn hU hG hGc
  exact ⟨M, hM, hMg, gffLaw_congr_int fun φ => (hMφ φ).symm⟩

end Mean2

end IGBlueprint.Lib.N37_3Cy
