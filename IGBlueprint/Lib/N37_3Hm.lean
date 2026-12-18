import IGBlueprint.Lib.N37_3Good
import InteractingSLE.GFF.LocalSets.Projection

/-!
# Node 37.3, item 3: the moved kernels at good stages

* `measure_eq_of_map_ev`: laws of fields are determined by the laws of their pairings;
* **`map_NP_eq_gffLaw`** (the conversion from pairings to laws): at a good stage, if the
  Cameron–Martin shift of the patched kernel, plus the move `r`, is the mean change
  `regular m − regular (Mn a)`, then the kernel moved by `r` is `gffLaw m`;
* `cov_pullT`: the covariance of a pulled test with any test is a covariance on the chart domain
  (conformal invariance);
* **`exists_covVec_limit`**: along tests with summable steps, the Gram vectors on the chart domain
  converge, and the Cameron–Martin shift of the pulled tests is the pairing of that limit with the
  Gram vector of the pushed test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N37_3Hm

open IGBlueprint LQGMetric QuantumZipper
open InteractingSLE (Chart)
open IGBlueprint.Lib.N37_3Gm IGBlueprint.Lib.N37_3Nm QuantumZipper.Thm11Asm

attribute [local instance] isProb_nu0

/-! ### Laws through their pairings -/

/-- A law of fields is determined by the law of its pairings. -/
theorem measure_eq_of_map_ev {μ ν : Measure HField} (h : μ.map N25_2.ev = ν.map N25_2.ev) :
    μ = ν := by
  ext s hs
  obtain ⟨S, hS, rfl⟩ := hs
  show μ (N25_2.ev ⁻¹' S) = ν (N25_2.ev ⁻¹' S)
  rw [← Measure.map_apply N25_2.measurable_ev hS, ← Measure.map_apply N25_2.measurable_ev hS, h]

theorem measurable_shift (r : HField) :
    Measurable fun (T : HTest → ℝ) (j : HTest) => T j + r j :=
  measurable_pi_iff.2 fun j => (measurable_pi_apply j).add_const _

section Conv

variable {Mn : Stage → ℂ → ℝ} {q : ℝ} {ψ : ℕ → HTest} {b : ℕ → ℝ} {c' : ℝ}

/-- **From the pairings to the law.** At a good stage, if the limit covariances of the pulled
tests are the mean change minus the move `r`, the patched kernel moved by `r` is `gffLaw m`. -/
theorem map_NP_eq_gffLaw (hloc : ∀ a, LocallyIntegrableOn (Mn a) (points hWin))
    (hmeas : ∀ φ : HTest, Measurable fun a => ∫ z, Mn a z * φ z)
    (hfastψ : ∀ k, eLpNorm (fun T : HField => T (ψ (k + 1)) - T (ψ k)) 2 nu0 ≤
      (1 / 2 : ℝ≥0∞) ^ k)
    {a : Stage} (ha : a ∈ goodS Mn q ψ b) {r : HField} {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points hWin))
    (hlim : ∀ j : HTest, Tendsto (fun k => cov[fun T : HField => T j,
      fun T : HField => T (pullT a (ψ k)); nu0]) atTop
        (𝓝 (regular hWin m j - regular hWin (Mn a) j - r j))) :
    (NP Mn q ψ b c' a).map (· + r) = gffLaw hWin m := by
  obtain ⟨μs, hmap, hcov⟩ := NP_good (c' := c') hloc hmeas hfastψ ha
  have hμ : ∀ j, μs j = regular hWin m j - regular hWin (Mn a) j - r j := fun j =>
    tendsto_nhds_unique (hcov j) (hlim j)
  have hadd := N25_2.measurable_add_fld r
  have haddm := N25_2.measurable_add_fld (regular hWin m)
  have hg1 : Measurable fun (T : HField) (j : HTest) => T j + μs j + regular hWin (Mn a) j :=
    measurable_pi_iff.2 fun j => ((N25_2.measurable_eval j).add_const _).add_const _
  refine measure_eq_of_map_ev ?_
  rw [Measure.map_map N25_2.measurable_ev hadd]
  have e1 : N25_2.ev ∘ (· + r) = (fun (T : HTest → ℝ) (j : HTest) => T j + r j) ∘ N25_2.ev := by
    funext T
    rfl
  rw [e1, ← Measure.map_map (measurable_shift r) N25_2.measurable_ev, hmap,
    Measure.map_map (measurable_shift r) hg1, N37_3.gffLaw_eq_map_add hm,
    Measure.map_map N25_2.measurable_ev haddm]
  congr 1
  funext T
  funext j
  show T j + μs j + regular hWin (Mn a) j + r j = T j + regular hWin m j
  rw [hμ]
  ring

end Conv

/-! ### The covariance of the pulled tests on the chart domain -/

/-- The covariance of a pulled test is a covariance on the chart domain. -/
theorem cov_pullT (a : Stage) (j ψ : HTest) (hψ : tsupport ψ ⊆ (chartS a).dom) :
    cov[fun T : HField => T j, fun T : HField => T (pullT a ψ); nu0] =
      zeroGFFTestCov ((chartS a).dom : Set ℂ) (Chart.pushTest (isConformal_chartS a) j) ψ := by
  have hc := isConformal_chartS a
  rw [zb_nu0.covariance_eq, pullT_eq a ψ hψ]
  have e := Chart.zeroGFFTestCov_pushTest hc j (N37_3.pullTest hc ψ hψ)
  rw [← N37_3.pushTest_pullTest hc ψ hψ] at e
  exact e.symm

/-- The covariance on the chart domain is at most the covariance on `H`. -/
theorem cov_dom_le (a : Stage) (φ : HTest) :
    zeroGFFTestCov ((chartS a).dom : Set ℂ) φ φ ≤ zeroGFFTestCov (hWin : Set ℂ) φ φ :=
  InteractingSLE.LocalSets.zeroGFFTestCov_mono (chartS a).dom.isOpen isOpen_H
    (isConformal_chartS a).dom_subset subset_rfl φ

open InteractingSLE.LocalSets in
/-- **The Gram vectors on the chart domain converge** along tests with summable steps, and the
limit covariances of the pulled tests are the pairings of that limit with the Gram vectors of the
pushed tests. -/
theorem exists_covVec_limit (a : Stage) (ψ : ℕ → HTest)
    (hdom : ∀ k, tsupport (ψ k) ⊆ (chartS a).dom)
    (hfastψ : ∀ k, eLpNorm (fun T : HField => T (ψ (k + 1)) - T (ψ k)) 2 nu0 ≤
      (1 / 2 : ℝ≥0∞) ^ k) :
    ∃ L, Tendsto (fun k => covVec ((chartS a).dom : Set ℂ) (ψ k)) atTop (𝓝 L) ∧
      ∀ j : HTest, Tendsto (fun k => cov[fun T : HField => T j,
        fun T : HField => T (pullT a (ψ k)); nu0]) atTop
          (𝓝 ⟪covVec ((chartS a).dom : Set ℂ) (Chart.pushTest (isConformal_chartS a) j), L⟫) := by
  have hc := isConformal_chartS a
  set V : Set ℂ := ((chartS a).dom : Set ℂ) with hV
  have hVo : IsOpen V := (chartS a).dom.isOpen
  have hVH : V ⊆ H := hc.dom_subset
  -- the steps of the Gram vectors
  have hstep : ∀ k, dist (covVec V (ψ k)) (covVec V (ψ (k + 1))) ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    rw [dist_comm, dist_eq_norm, ← covVec_sub hVo hVH]
    have h1 : ‖covVec V ⇑(ψ (k + 1) - ψ k)‖ ^ 2 ≤ ‖zbRiesz hWin (ψ (k + 1) - ψ k)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← zeroGFFTestCov_eq_inner_covVec hVo hVH,
        sq_norm_zbRiesz]
      exact cov_dom_le a _
    have h2 : ‖zbRiesz hWin (ψ (k + 1) - ψ k)‖ ≤ (1 / 2 : ℝ) ^ k := by
      have h3 := hfastψ k
      have e : (fun T : HField => T (ψ (k + 1)) - T (ψ k)) =
          fun T : HField => T (ψ (k + 1) - ψ k) := by
        funext T
        rw [map_sub]
      rw [e, N37_3Ob.eLpNorm_eval] at h3
      have h4 : (1 / 2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [h4] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      (h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2))
  have hcs : CauchySeq fun k => covVec V (ψ k) := by
    refine cauchySeq_of_le_geometric_two (C := 2) fun k => (hstep k).trans ?_
    rw [one_div_pow]
    field_simp
    rfl
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L, hL, fun j => ?_⟩
  have e : ∀ k, cov[fun T : HField => T j, fun T : HField => T (pullT a (ψ k)); nu0] =
      ⟪covVec V (Chart.pushTest hc j), covVec V (ψ k)⟫ := fun k => by
    rw [cov_pullT a j (ψ k) (hdom k), zeroGFFTestCov_eq_inner_covVec hVo hVH]
  simp only [e]
  exact tendsto_const_nhds.inner hL

/-! ### The Green identification of the limit -/

section Green

open QuantumZipper.K3 LQGMetric.MarkovZB InteractingSLE.LocalSets Laplacian

/-- A compact subset of `H` stays a positive distance above the real line. -/
theorem exists_im_lower {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ z.im := by
  by_cases hne : K.Nonempty
  · obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
    exact ⟨z0.im, hKH hz0, fun z hz => hmin hz⟩
  · exact ⟨1, one_pos, fun z hz => absurd ⟨z, hz⟩ hne⟩

/-- Green's symmetry `∫ f ΔG = ∫ G Δf` for smooth compactly supported `f`, `G`. -/
theorem integral_mul_lap_symm {f G : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) :
    ∫ z, f z * Δ G z = ∫ z, G z * Δ f z := by
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have e1 := integral_gradInner_eq_neg_integral_mul_laplacian (hf.of_le h1) (hG.of_le h2) hGc
  have e2 := integral_gradInner_eq_neg_integral_mul_laplacian (hG.of_le h1) (hf.of_le h2) hfc
  have e3 : (fun z => gradInner f G z) = fun z => gradInner G f z := by
    funext z
    unfold gradInner
    ring
  rw [e3, e2] at e1
  linarith

/-- **The collar pairings are eventually Green's pairing.** For `f` smooth with compact support
in an open subset of `H`, `∫ collarT_n · f = ∫ G · (−Δf/2π)` once the collar has passed
the support of `f`. -/
theorem integral_collarT_eventually {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) {V : Set ℂ} (hVH : V ⊆ H) {f : ℂ → ℝ} (hf : f ∈ zeroSpace V) :
    ∀ᶠ n in atTop, ∫ z, N37_3Ob.collarT hG hGc n z * f z = ∫ z, G z * cmTest (zsTest hf) z := by
  obtain ⟨δ, hδ, hδK⟩ := exists_im_lower hf.2.1 (hf.2.2.trans hVH)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpt : ∀ z, N37_3Ob.collarT hG hGc n z * f z = -(2 * Real.pi)⁻¹ * (f z * Δ G z) := by
    intro z
    rw [N37_3Ob.collarT_apply]
    by_cases hz : z ∈ tsupport f
    · have hl : N37_3.lift n z = 1 := by
        refine N37_3.lift_eq_one ?_
        have h1 : (2 / δ) * δ = 2 := by field_simp
        have h2 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
        have h3 : (2 / δ) * δ ≤ ((n : ℝ) + 1) * z.im := by
          refine mul_le_mul (by linarith) (hδK z hz) hδ.le (by positivity)
        linarith
      rw [hl]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hz]
      ring
  have hrhs : ∀ z, G z * cmTest (zsTest hf) z = -(2 * Real.pi)⁻¹ * (G z * Δ f z) := by
    intro z
    show G z * (-(2 * Real.pi)⁻¹ * Δ f z) = _
    ring
  simp only [hpt, hrhs]
  rw [integral_const_mul, integral_const_mul, integral_mul_lap_symm hf.1 hf.2.1 hG hGc]

/-- **The Green identification.** Along a strictly increasing collar sequence, a limit `L` of the
Gram vectors on `V` lies in the closure of the gradients of the tests of `V`, and its pairing with
the gradient of each test `f` is `∫ G · (−Δf/2π)`: `L` is the projection of `∇G`. -/
theorem greenVec_of_limit {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H)
    (hpos : ∃ g ∈ zeroSpace V, 0 < dirichletEnergyOn V g) {ns : ℕ → ℕ} (hns : StrictMono ns)
    {L : GradSpace V}
    (hL : Tendsto (fun k => covVec V (N37_3Ob.collarT hG hGc (ns k))) atTop (𝓝 L)) :
    L ∈ gradClosure V (zeroSpace V) ∧
      ∀ (f : ℂ → ℝ) (hf : f ∈ zeroSpace V),
        ⟪L, gradFeat V f⟫ = ∫ z, G z * cmTest (zsTest hf) z := by
  have hcl : IsClosed (gradClosure V (zeroSpace V) : Set (GradSpace V)) := by
    unfold gradClosure
    exact Submodule.isClosed_topologicalClosure _
  refine ⟨hcl.mem_of_tendsto hL (Eventually.of_forall fun k => covVec_mem V _), fun f hf => ?_⟩
  have h1 : Tendsto (fun k => ⟪covVec V (N37_3Ob.collarT hG hGc (ns k)), gradFeat V f⟫) atTop
      (𝓝 ⟪L, gradFeat V f⟫) := hL.inner tendsto_const_nhds
  have h2 : ∀ k, ⟪covVec V (N37_3Ob.collarT hG hGc (ns k)), gradFeat V f⟫ =
      ∫ z, N37_3Ob.collarT hG hGc (ns k) z * f z := by
    intro k
    have e := inner_covVec_gradFeat hV hVH (toTestFunH (N37_3Ob.collarT hG hGc (ns k))) hpos hf
    change ⟪covVec V (toTestFunH (N37_3Ob.collarT hG hGc (ns k))).1, gradFeat V f⟫ = _
    rw [e, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hf.2.2 h'), mul_zero]]
    rfl
  have h3 : ∀ᶠ k in atTop, ⟪covVec V (N37_3Ob.collarT hG hGc (ns k)), gradFeat V f⟫ =
      ∫ z, G z * cmTest (zsTest hf) z :=
    (hns.tendsto_atTop.eventually (integral_collarT_eventually hG hGc hVH hf)).mono
      fun k hk => (h2 k).trans hk
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h3.mono fun k hk => hk.symm))

/-- **Uniqueness of the Green vector.** Two elements of the closure with Green's pairings agree. -/
theorem greenVec_unique {G : ℂ → ℝ} {V : Set ℂ} {L L' : GradSpace V}
    (hL : L ∈ gradClosure V (zeroSpace V)) (hL' : L' ∈ gradClosure V (zeroSpace V))
    (h : ∀ (f : ℂ → ℝ) (hf : f ∈ zeroSpace V),
      ⟪L, gradFeat V f⟫ = ∫ z, G z * cmTest (zsTest hf) z)
    (h' : ∀ (f : ℂ → ℝ) (hf : f ∈ zeroSpace V),
      ⟪L', gradFeat V f⟫ = ∫ z, G z * cmTest (zsTest hf) z) : L = L' :=
  eq_of_mem_gradClosure_of_inner_eq hL hL' fun f hf => (h f hf).trans (h' f hf).symm

/-- **Changing `G` by a test of `V`** moves the Green vector by the gradient of that test. -/
theorem greenVec_add {G D : ℂ → ℝ} (hG : Continuous G) {V : Set ℂ} (hV : IsOpen V)
    (hVH : V ⊆ H)
    (hpos : ∃ g ∈ zeroSpace V, 0 < dirichletEnergyOn V g) (hD : D ∈ zeroSpace V)
    {L : GradSpace V} (hL : L ∈ gradClosure V (zeroSpace V))
    (h : ∀ (f : ℂ → ℝ) (hf : f ∈ zeroSpace V),
      ⟪L, gradFeat V f⟫ = ∫ z, G z * cmTest (zsTest hf) z) :
    L + gradFeat V D ∈ gradClosure V (zeroSpace V) ∧
      ∀ (f : ℂ → ℝ) (hf : f ∈ zeroSpace V),
        ⟪L + gradFeat V D, gradFeat V f⟫ = ∫ z, (G z + D z) * cmTest (zsTest hf) z := by
  refine ⟨add_mem hL (gradFeat_mem_gradClosure hD), fun f hf => ?_⟩
  have hc := (cmTest (zsTest hf)).continuous
  have hcc := (cmTest (zsTest hf)).hasCompactSupport
  have hGi : Integrable fun z => G z * cmTest (zsTest hf) z :=
    (hG.mul hc).integrable_of_hasCompactSupport hcc.mul_left
  have hDi : Integrable fun z => D z * cmTest (zsTest hf) z :=
    (hD.1.continuous.mul hc).integrable_of_hasCompactSupport hcc.mul_left
  have e : ∀ z, (G z + D z) * cmTest (zsTest hf) z =
      G z * cmTest (zsTest hf) z + D z * cmTest (zsTest hf) z := fun z => add_mul _ _ _
  simp only [e]
  rw [integral_add hGi hDi, inner_add_left, h f hf, real_inner_comm,
    inner_gradFeat_gradFeat hV hVH hpos hf hD]

/-- **Green's pairings see only `V`.** If `G₁ = G₂` on `V`, a vector with the Green pairings of
`G₁` has those of `G₂`; by `greenVec_unique` the Green vectors agree. -/
theorem greenPair_congr_on {G₁ G₂ : ℂ → ℝ} {V : Set ℂ} (hG : ∀ z ∈ V, G₁ z = G₂ z)
    {L : GradSpace V}
    (h : ∀ (f : ℂ → ℝ) (hf : f ∈ zeroSpace V),
      ⟪L, gradFeat V f⟫ = ∫ z, G₁ z * cmTest (zsTest hf) z) :
    ∀ (f : ℂ → ℝ) (hf : f ∈ zeroSpace V),
      ⟪L, gradFeat V f⟫ = ∫ z, G₂ z * cmTest (zsTest hf) z := by
  intro f hf
  rw [h f hf]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ V
  · show G₁ z * cmTest (zsTest hf) z = G₂ z * cmTest (zsTest hf) z
    rw [hG z hz]
  · have h0 : cmTest (zsTest hf) z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' =>
        hz (hf.2.2 (LQGMetric.MarkovHarm.tsupport_cmTest_subset hf h'))
    show G₁ z * cmTest (zsTest hf) z = G₂ z * cmTest (zsTest hf) z
    rw [h0, mul_zero, mul_zero]

end Green

/-! ### The moved kernels through the Green vector -/

section Assemble

open QuantumZipper.K3 LQGMetric.MarkovZB InteractingSLE.LocalSets

variable {Mn : Stage → ℂ → ℝ} {q : ℝ} {b : ℕ → ℝ} {c' : ℝ}

/-- **The moved kernel at a good stage, through the Green vector.** Let the tests be the collar
tests of `G` along a strictly increasing sequence, with fast steps. At a good stage `a`, with
chart domain `V`, let `L` be the Green vector of `G` on `V` (in the closure, with Green's
pairings). If the mean change minus the move is the pairing of `L` with the Gram vectors of the
pushed tests, then the patched kernel moved by `r` is `gffLaw m`. -/
theorem map_NP_eq_gffLaw_green (hloc : ∀ a, LocallyIntegrableOn (Mn a) (points hWin))
    (hmeas : ∀ φ : HTest, Measurable fun a => ∫ z, Mn a z * φ z)
    {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    (hfastψ : ∀ k, eLpNorm (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (k + 1))) -
      T (N37_3Ob.collarT hG hGc (ns k))) 2 nu0 ≤ (1 / 2 : ℝ≥0∞) ^ k)
    {a : Stage} (ha : a ∈ goodS Mn q (fun k => N37_3Ob.collarT hG hGc (ns k)) b)
    (hpos : ∃ g ∈ zeroSpace ((chartS a).dom : Set ℂ),
      0 < dirichletEnergyOn ((chartS a).dom : Set ℂ) g)
    {L : GradSpace ((chartS a).dom : Set ℂ)}
    (hL : L ∈ gradClosure ((chartS a).dom : Set ℂ) (zeroSpace ((chartS a).dom : Set ℂ)))
    (hLg : ∀ (f : ℂ → ℝ) (hf : f ∈ zeroSpace ((chartS a).dom : Set ℂ)),
      ⟪L, gradFeat ((chartS a).dom : Set ℂ) f⟫ = ∫ z, G z * cmTest (zsTest hf) z)
    {r : HField} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hid : ∀ j : HTest, regular hWin m j - regular hWin (Mn a) j - r j =
      ⟪covVec ((chartS a).dom : Set ℂ) (Chart.pushTest (isConformal_chartS a) j), L⟫) :
    (NP Mn q (fun k => N37_3Ob.collarT hG hGc (ns k)) b c' a).map (· + r) = gffLaw hWin m := by
  have hc := isConformal_chartS a
  set ψ : ℕ → HTest := fun k => N37_3Ob.collarT hG hGc (ns k) with hψ
  have hdom : ∀ k, tsupport (ψ k) ⊆ (chartS a).dom := ha.1
  obtain ⟨L₀, hL₀, hcov⟩ := exists_covVec_limit a ψ hdom hfastψ
  have hgr := greenVec_of_limit hG hGc (chartS a).dom.isOpen hc.dom_subset hpos hns hL₀
  have e : L₀ = L := greenVec_unique (G := G) hgr.1 hL hgr.2 hLg
  have hlim : ∀ j : HTest, Tendsto (fun k => cov[fun T : HField => T j,
      fun T : HField => T (pullT a (ψ k)); nu0]) atTop
        (𝓝 (regular hWin m j - regular hWin (Mn a) j - r j)) := fun j => by
    rw [hid j, ← e]
    exact hcov j
  exact map_NP_eq_gffLaw (Mn := Mn) (q := q) (ψ := ψ) (b := b) (c' := c') hloc hmeas hfastψ ha hm
    hlim

end Assemble

end IGBlueprint.Lib.N37_3Hm
