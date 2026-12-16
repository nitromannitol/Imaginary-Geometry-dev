import IGBlueprint.Lib.GaussCM
import IGBlueprint.Lib.N25_2CM
import IGBlueprint.Lib.N37_3Kernel

/-!
# Node 37.3, Core part 3: Cameron–Martin for the cut-off shift

The printed proof (IG.tex 16958-16966) cuts `δ = u − u₀` off to `v`, equal to `δ` on a larger cap,
with compact support meeting `ℝ` only in `I`; odd reflection gives `v ∈ H¹₀(ℍ)`, and Cameron–Martin
gives the equivalence of the laws of means `u₀ + v` and `u₀`. Here `v` is not compactly supported
in `ℍ`, so `N25_2.equivalent_shift_zb` does not apply as it stands.

* `equivalent_shift_lim`: Cameron–Martin for a shift `g` that is the limit of `f n ∈ C_c^∞(W)`
  with `∇f n` converging in `L²` and `∫ f n φ → ∫ g φ` for every test `φ` (the abstract
  `GaussCM.map_shift_equiv`, with `σ n = δ_{−Δ f n / 2π}`).
* `cutH G n = G · θ((n+1) Im z − 1)` (θ the smooth transition): for `G` smooth with compact
  support in `ℂ` and `G = 0` on `ℝ`, `cutH G n ∈ C_c^∞(ℍ)` (`mem_zeroSpace_cutH`), the gradients
  are uniformly bounded (`exists_fderiv_cutH_bound`: `|G| = O(Im z)` against `|∇θ_n| = O(n)` on
  the strip), so they converge in Dirichlet energy by dominated convergence
  (`exists_tendsto_gradFeat_cutH`), and `∫ cutH G n φ → ∫ G φ` (`tendsto_integral_cutH`).
* `equivalent_shift_cut`, `equivalent_gffLaw_add`: Cameron–Martin for such `G`;
  `gffLaw hWin (m + G)` and `gffLaw hWin m` are equivalent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N37_3

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin
  MarkovZB MarkovHarm

variable {W : Window}

theorem comb_cmSigma {Ω : Type*} {X : Test W → Ω → ℝ} (f : zsSub (W : Set ℂ)) :
    CameronMartin.comb X (MQ.cmSigma f) = X (cmTestOn f) := by
  funext ω
  simp [CameronMartin.comb, MQ.cmSigma, Finsupp.support_single_ne_zero]

/-- **Cameron–Martin for a limit of compactly supported shifts** on `Fld W`. -/
theorem equivalent_shift_lim (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld W}
    (hh : IsZeroBoundaryGFF W h P) {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points W))
    (f : ℕ → zsSub (W : Set ℂ)) (v : GradSpace (W : Set ℂ))
    (hfv : Tendsto (fun n => gradFeat (W : Set ℂ) (f n).1) atTop (𝓝 v))
    (hfg : ∀ φ : Test W, Tendsto (fun n => ∫ z, (f n).1 z * φ z) atTop
      (𝓝 (∫ z, g z * φ z))) :
    Equivalent ((P.map h).map (· + regular W g)) (P.map h) := by
  set X : Test W → Ω → ℝ := fun φ ω => h ω φ with hXdef
  have hX : IsZBGFFProcess W X P := hh.process
  set σ : ℕ → Test W →₀ ℝ := fun n => MQ.cmSigma (f n) with hσ
  have hc : Tendsto (fun p : ℕ × ℕ => cov[CameronMartin.comb X (σ p.1), CameronMartin.comb X (σ p.2); P]) atTop
      (𝓝 ⟪v, v⟫) := by
    have e : ∀ p : ℕ × ℕ, cov[CameronMartin.comb X (σ p.1), CameronMartin.comb X (σ p.2); P] =
        ⟪gradFeat (W : Set ℂ) (f p.1).1, gradFeat (W : Set ℂ) (f p.2).1⟫ := by
      intro p
      rw [hσ, comb_cmSigma, comb_cmSigma, hX.covariance_eq, zeroGFFTestCov_eq_inner hadm,
        MQ.zbRiesz_cmTestOn_mq hadm, MQ.zbRiesz_cmTestOn_mq hadm]
    simp only [e]
    rw [← prod_atTop_atTop_eq]
    exact (hfv.comp tendsto_fst).inner (hfv.comp tendsto_snd)
  have hm : ∀ φ : Test W, Tendsto (fun n => covShift X P (σ n) φ) atTop
      (𝓝 (∫ z, g z * φ z)) := by
    intro φ
    have e : ∀ n, covShift X P (σ n) φ = ∫ z, (f n).1 z * φ z := fun n =>
      MQ.covShift_cmSigma hadm hne hX (f n) φ
    simp only [e]
    exact hfg φ
  obtain ⟨h1, h2⟩ := GaussCM.map_shift_equiv hX.gaussian hX.measurable hX.centered σ _ _ hc hm
  have hadd := N25_2.measurable_add_fld (regular W g)
  have L1 : ((P.map h).map (· + regular W g)).map N25_2.ev =
      P.map (fun ω j => X j ω + ∫ x, g x * j x) := by
    rw [Measure.map_map N25_2.measurable_ev hadd, Measure.map_map
      (N25_2.measurable_ev.comp hadd) hh.measurable]
    congr 1
    funext ω j
    show (h ω + regular W g) j = h ω j + ∫ x, g x * j x
    rw [show (h ω + regular W g) j = h ω j + regular W g j from rfl, N25_2.regular_apply hg]
  have L2 : (P.map h).map N25_2.ev = P.map (fun ω j => X j ω) := by
    rw [Measure.map_map N25_2.measurable_ev hh.measurable]
    rfl
  refine ⟨N25_2.ac_of_map_ev ?_, N25_2.ac_of_map_ev ?_⟩
  · rw [L1, L2]; exact h1
  · rw [L1, L2]; exact h2

/-! ### The cut-off approximants of a shift vanishing on the real line -/

/-- The smooth lift from `0` below height `1/(n+1)` to `1` above height `2/(n+1)`. -/
def lift (n : ℕ) (z : ℂ) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)

/-- `G` cut off smoothly below height `2/(n+1)`. -/
def cutH (G : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ := G z * lift n z

theorem contDiff_lift (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lift n) := by
  unfold lift
  refine Real.smoothTransition.contDiff.comp ?_
  exact (contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const

theorem lift_eq_zero {n : ℕ} {z : ℂ} (h : ((n : ℝ) + 1) * z.im - 1 ≤ 0) : lift n z = 0 :=
  Real.smoothTransition.zero_of_nonpos h

theorem lift_eq_one {n : ℕ} {z : ℂ} (h : 1 ≤ ((n : ℝ) + 1) * z.im - 1) : lift n z = 1 :=
  Real.smoothTransition.one_of_one_le h

theorem abs_lift_le (n : ℕ) (z : ℂ) : |lift n z| ≤ 1 := by
  unfold lift
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem exists_deriv_bound : ∃ B : NNReal, ∀ x, ‖deriv Real.smoothTransition x‖₊ ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (K := Icc (0 : ℝ) 1) isCompact_Icc fun x hx => ?_
    rcases not_and_or.1 hx with h | h
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (lt_of_not_ge h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  refine ⟨C.toNNReal, fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC x).trans (Real.le_coe_toNNReal C)

theorem lipschitz_lift (n : ℕ) {B : NNReal} (hB : ∀ x, ‖deriv Real.smoothTransition x‖₊ ≤ B) :
    LipschitzWith (B * ((n : NNReal) + 1)) (lift n) := by
  have hθ : LipschitzWith B Real.smoothTransition :=
    lipschitzWith_of_nnnorm_deriv_le
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) hB
  have hℓ : LipschitzWith ((n : NNReal) + 1) fun z : ℂ => ((n : ℝ) + 1) * z.im - 1 := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [Real.dist_eq, show ((n : ℝ) + 1) * z.im - 1 - (((n : ℝ) + 1) * w.im - 1) =
      ((n : ℝ) + 1) * (z - w).im by simp; ring, abs_mul, abs_of_pos (by positivity),
      dist_eq_norm]
    push_cast
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
  exact hθ.comp hℓ

theorem mem_zeroSpace_cutH {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (n : ℕ) : cutH G n ∈ zeroSpace (points hWin) := by
  refine ⟨hG.mul (contDiff_lift n), hGc.mul_right, ?_⟩
  refine (tsupport_mul_subset_right (f := G) (g := lift n)).trans ?_
  have hcl : IsClosed {z : ℂ | 0 ≤ ((n : ℝ) + 1) * z.im - 1} :=
    isClosed_le continuous_const (by fun_prop)
  refine (closure_minimal (fun z hz => ?_) hcl).trans fun z hz => ?_
  · by_contra h
    exact hz (lift_eq_zero (le_of_lt (lt_of_not_ge h)))
  · show 0 < z.im
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : 1 ≤ ((n : ℝ) + 1) * z.im := by simpa [sub_nonneg] using hz
    by_contra h
    have : ((n : ℝ) + 1) * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 h)
    linarith

/-- On `ℍ`, the approximants eventually agree with `G` near each point. -/
theorem eventually_cutH_eq (G : ℂ → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ∃ N : ℕ, ∀ n, N ≤ n → cutH G n =ᶠ[𝓝 z] G := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / z.im)
  refine ⟨N, fun n hn => ?_⟩
  have hz' : 2 < ((n : ℝ) + 1) * z.im := by
    have h1 : 2 / z.im < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rwa [div_lt_iff₀ hz] at h1
  have hopen : IsOpen {w : ℂ | 2 < ((n : ℝ) + 1) * w.im} :=
    isOpen_lt continuous_const (by fun_prop)
  filter_upwards [hopen.mem_nhds hz'] with w hw
  have hw' : (2 : ℝ) < ((n : ℝ) + 1) * w.im := hw
  simp only [cutH, lift_eq_one (show 1 ≤ ((n : ℝ) + 1) * w.im - 1 by linarith), mul_one]

/-- A uniform bound on the gradients of the approximants: the gradient of the lift is
`O(n)` on the strip `1/(n+1) ≤ Im z ≤ 2/(n+1)`, where `|G z| = O(1/n)` since `G` vanishes on
`ℝ`. -/
theorem exists_fderiv_cutH_bound {G : ℂ → ℝ} (hG1 : ContDiff ℝ 1 G) (hGc : HasCompactSupport G)
    (hG0 : ∀ x : ℝ, G x = 0) : ∃ C : ℝ, ∀ n z, ‖fderiv ℝ (cutH G n) z‖ ≤ C := by
  obtain ⟨B, hB⟩ := exists_deriv_bound
  obtain ⟨M, hM⟩ := (hG1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hGc.fderiv (𝕜 := ℝ))
  have hLip : LipschitzWith M.toNNReal G :=
    lipschitzWith_of_nnnorm_fderiv_le (hG1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hM x).trans (Real.le_coe_toNNReal M)
  have hGim : ∀ z : ℂ, |G z| ≤ M.toNNReal * |z.im| := by
    intro z
    have h := hLip.dist_le_mul z (z.re : ℂ)
    rwa [hG0, Real.dist_eq, sub_zero, Complex.dist_of_re_eq (by simp), Complex.ofReal_im,
      Real.dist_eq, sub_zero] at h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨(M.toNNReal : ℝ) * 2 * B + M, fun n z => ?_⟩
  have hd1 : DifferentiableAt ℝ G z := hG1.differentiable one_ne_zero z
  have hd2 : DifferentiableAt ℝ (lift n) z :=
    (contDiff_lift n).differentiable (by simp) z
  have e : fderiv ℝ (cutH G n) z = G z • fderiv ℝ (lift n) z + lift n z • fderiv ℝ G z := by
    unfold cutH
    exact fderiv_mul hd1 hd2
  have key : |G z| * ‖fderiv ℝ (lift n) z‖ ≤ (M.toNNReal : ℝ) * 2 * B := by
    by_cases h0 : ((n : ℝ) + 1) * z.im - 1 < 0
    · have hev : lift n =ᶠ[𝓝 z] fun _ => 0 := by
        have ho : IsOpen {w : ℂ | ((n : ℝ) + 1) * w.im - 1 < 0} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [ho.mem_nhds h0] with w hw
        exact lift_eq_zero (le_of_lt hw)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, mul_zero]
      positivity
    by_cases h1 : 1 < ((n : ℝ) + 1) * z.im - 1
    · have hev : lift n =ᶠ[𝓝 z] fun _ => 1 := by
        have ho : IsOpen {w : ℂ | 1 < ((n : ℝ) + 1) * w.im - 1} :=
          isOpen_lt continuous_const (by fun_prop)
        filter_upwards [ho.mem_nhds h1] with w hw
        exact lift_eq_one (le_of_lt hw)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, mul_zero]
      positivity
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have him : 0 ≤ z.im := by
      by_contra h
      have : ((n : ℝ) + 1) * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le (le_of_lt
        (lt_of_not_ge h))
      exact h0 (by linarith)
    have hle : ((n : ℝ) + 1) * z.im ≤ 2 := by linarith [not_lt.1 h1]
    have hf := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lipschitz_lift n hB)
    push_cast at hf
    calc |G z| * ‖fderiv ℝ (lift n) z‖ ≤ (M.toNNReal * z.im) * (B * ((n : ℝ) + 1)) := by
          refine mul_le_mul ?_ hf (norm_nonneg _) (by positivity)
          simpa [abs_of_nonneg him] using hGim z
      _ = M.toNNReal * B * (((n : ℝ) + 1) * z.im) := by ring
      _ ≤ M.toNNReal * B * 2 := by gcongr
      _ = (M.toNNReal : ℝ) * 2 * B := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]; exact key
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_lift_le n z)).trans (hM z)

/-- **The approximants converge in Dirichlet energy.** -/
theorem exists_tendsto_gradFeat_cutH {G : ℂ → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hG0 : ∀ x : ℝ, G x = 0) :
    ∃ v : GradSpace (points hWin),
      Tendsto (fun n => gradFeat (points hWin) (cutH G n)) atTop (𝓝 v) := by
  set D : Set ℂ := points hWin with hD
  have hDm : MeasurableSet D := hWin.isOpen.measurableSet
  have hV := isDNSpace_zeroSpace D
  have hmem : ∀ n, cutH G n ∈ zeroSpace D := mem_zeroSpace_cutH hG hGc
  have hmemsub : ∀ n k, cutH G n - cutH G k ∈ zeroSpace D := fun n k =>
    (zsSub D).sub_mem (hmem n) (hmem k)
  have hsub : ∀ n k, gradFeat D (cutH G n) - gradFeat D (cutH G k) =
      gradFeat D (cutH G n - cutH G k) := by
    intro n k
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (gradFeat D (cutH G k)),
      ← gradFeat_smul hV (-1) (hmem k), ← gradFeat_add hV (hmem n) (hV.smul_mem _ _ (hmem k))]
    congr 1
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := exists_fderiv_cutH_bound hG1 hGc hG0
  have hdiff : ∀ n, Differentiable ℝ (cutH G n) := fun n =>
    (hV.smooth _ (hmem n)).differentiable one_ne_zero
  have hfd : ∀ n k z, fderiv ℝ (cutH G n - cutH G k) z =
      fderiv ℝ (cutH G n) z - fderiv ℝ (cutH G k) z := fun n k z =>
    fderiv_sub (hdiff n z) (hdiff k z)
  have hzero : ∀ n z, z ∉ tsupport G → fderiv ℝ (cutH G n) z = 0 := by
    intro n z hz
    by_contra h
    have h1 : z ∈ tsupport (cutH G n) := support_fderiv_subset ℝ h
    exact hz ((tsupport_mul_subset_left (f := G) (g := lift n)) h1)
  have henergy : Tendsto (fun p : ℕ × ℕ => dirichletEnergyOn D (cutH G p.1 - cutH G p.2))
      atTop (𝓝 0) := by
    unfold dirichletEnergyOn
    have hlim : Tendsto (fun p : ℕ × ℕ => ∫ z in D, ‖fderiv ℝ (cutH G p.1 - cutH G p.2) z‖ ^ 2)
        atTop (𝓝 (∫ z in D, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        ((tsupport G).indicator fun _ => (2 * C) ^ 2) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun p =>
          ((((hV.smooth _ (hmemsub p.1 p.2)).continuous_fderiv one_ne_zero).norm).pow
            2).aestronglyMeasurable
      · refine Eventually.of_forall fun p => Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hfd]
        by_cases hz : z ∈ tsupport G
        · rw [indicator_of_mem hz]
          have h2 : ‖fderiv ℝ (cutH G p.1) z - fderiv ℝ (cutH G p.2) z‖ ≤ 2 * C := by
            refine (norm_sub_le _ _).trans ?_
            linarith [hC p.1 z, hC p.2 z]
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        · rw [indicator_of_notMem hz, hzero _ _ hz, hzero _ _ hz, sub_zero, norm_zero]
          norm_num
      · exact ((integrableOn_const hGc.isCompact.measure_lt_top.ne).integrable_indicator
          (isClosed_tsupport G).measurableSet).restrict
      · refine ae_restrict_of_forall_mem hDm fun z hz => ?_
        obtain ⟨N, hN⟩ := eventually_cutH_eq G (z := z) hz
        refine tendsto_const_nhds.congr' ?_
        rw [EventuallyEq, eventually_atTop]
        refine ⟨(N, N), fun p hp => ?_⟩
        rw [hfd, (hN p.1 hp.1).fderiv_eq, (hN p.2 hp.2).fderiv_eq, sub_self, norm_zero]
        norm_num
    simpa using hlim.const_mul (2 * Real.pi)⁻¹
  have hcauchy : CauchySeq fun n => gradFeat D (cutH G n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h3 := (Real.continuous_sqrt.tendsto 0).comp henergy
    simp only [Real.sqrt_zero] at h3
    refine h3.congr fun p => ?_
    simp only [Function.comp_apply]
    rw [← norm_gradFeat_sq (hV.smooth _ (hmemsub p.1 p.2)) (hV.energy _ (hmemsub p.1 p.2)),
      ← hsub, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  exact cauchySeq_tendsto_of_complete hcauchy

/-- **The approximants converge as distributions on `ℍ`.** -/
theorem tendsto_integral_cutH {G : ℂ → ℝ} (hG : Continuous G) (φ : Test hWin) :
    Tendsto (fun n => ∫ z, cutH G n z * φ z) atTop (𝓝 (∫ z, G z * φ z)) := by
  have hφc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  refine tendsto_integral_of_dominated_convergence (fun z => ‖G z * φ z‖) (fun n => ?_)
    ((hG.mul φ.continuous).integrable_of_hasCompactSupport hφc.mul_left).norm
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · exact ((hG.mul (contDiff_lift n).continuous).mul φ.continuous).aestronglyMeasurable
  · rw [cutH, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (lift n z)]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_lift_le n z)
  · by_cases hz : 0 < z.im
    · obtain ⟨N, hN⟩ := eventually_cutH_eq G hz
      refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      exact ⟨N, fun n hn => by rw [(hN n hn).eq_of_nhds]⟩
    · have hφz : φ z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))
      simp [hφz]

/-! ### Cameron–Martin for the cut-off shift -/

theorem integrable_mul_test_of_loc {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points W))
    (φ : Test W) : Integrable fun z => g z * φ z := by
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  have h1 : IntegrableOn g (tsupport (φ : ℂ → ℝ)) :=
    hg.integrableOn_compact_subset φ.tsupport_subset hK
  have h2 : IntegrableOn (fun z => g z * φ z) (tsupport (φ : ℂ → ℝ)) :=
    h1.mul_continuousOn φ.continuous.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h2
  by_contra h
  exact hz (by simp [image_eq_zero_of_notMem_tsupport h])

theorem hWin_nonempty : (points hWin).Nonempty :=
  ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩

/-- **Cameron–Martin for a shift vanishing on `ℝ`.** For `G` smooth with compact support in `ℂ`
and `G = 0` on `ℝ` (so `G ∈ H¹₀(ℍ)`, not compactly supported in `ℍ`), the laws of `h + G` and `h`
are equivalent for a zero-boundary field `h` on `ℍ`. -/
theorem equivalent_shift_cut {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → HField} (hh : IsZeroBoundaryGFF hWin h P) {G : ℂ → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hG0 : ∀ x : ℝ, G x = 0) :
    Equivalent ((P.map h).map (· + regular hWin G)) (P.map h) := by
  obtain ⟨v, hv⟩ := exists_tendsto_gradFeat_cutH hG hGc hG0
  exact equivalent_shift_lim hWin_adm hWin_nonempty hh
    (hG.continuous.locallyIntegrable.locallyIntegrableOn _)
    (fun n => ⟨cutH G n, mem_zeroSpace_cutH hG hGc n⟩) v hv
    (tendsto_integral_cutH hG.continuous)

/-- **Cameron–Martin for the cut-off shift, law form:** `gffLaw hWin (m + G) ~ gffLaw hWin m`. -/
theorem equivalent_gffLaw_add {m G : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hG0 : ∀ x : ℝ, G x = 0) :
    Equivalent (gffLaw hWin (m + G)) (gffLaw hWin m) := by
  set ν := gffLaw hWin fun _ => (0 : ℝ) with hν
  haveI : IsProbabilityMeasure ν :=
    N25_2.isProbabilityMeasure_gffLaw hWin_adm locallyIntegrableOn_zero
  have hGl : LocallyIntegrableOn G (points hWin) :=
    hG.continuous.locallyIntegrable.locallyIntegrableOn _
  have hreg : regular hWin (m + G) = regular hWin m + regular hWin G :=
    N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply (hm.add hGl), ContinuousLinearMap.add_apply,
        N25_2.regular_apply hm, N25_2.regular_apply hGl, ← integral_add]
      · congr 1; funext z; simp only [Pi.add_apply]; ring
      · exact integrable_mul_test_of_loc hm φ
      · exact integrable_mul_test_of_loc hGl φ
  have hν0 := N25_2.isZeroBoundaryGFF_gffLaw_zero hWin_adm
  have hcm := equivalent_shift_cut hν0 hG hGc hG0
  rw [Measure.map_id] at hcm
  have hmG := hm.add hGl
  rw [gffLaw_eq_map_add hmG, gffLaw_eq_map_add hm, hreg]
  have e : (fun T : HField => T + (regular hWin m + regular hWin G)) =
      (fun T => T + regular hWin m) ∘ (fun T => T + regular hWin G) := by
    funext T
    simp only [Function.comp_apply]
    abel
  rw [e, ← Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _)]
  exact N25_2.equivalent_map (N25_2.measurable_add_fld _) hcm

end IGBlueprint.Lib.N37_3
