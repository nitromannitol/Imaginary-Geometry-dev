import IGBlueprint.Lib.GaussCM
import IGBlueprint.Lib.N25_2CM

/-! # Node 4.1, the corridor clause: Cameron–Martin in a window of the half-plane

The noise comparison of IG.tex 1449-1479 cuts the mean difference and the harmonic correction off
between the middle cap and the artificial boundary; the cut function vanishes linearly on the
common flat base and so belongs to `H¹₀` of the common domain. Here the common domain is a window
`W ⊆ ℍ`.

* `HalfCut W G`: `G` is smooth on `ℍ`, `O(Im z)` with bounded gradient there, and vanishes on `ℍ`
  off a compact set whose part in `ℍ` lies in `W`.
* `mem_zeroSpace_cutH_half`, `exists_fderiv_cutH_half`, `exists_tendsto_gradFeat_cutH_half`,
  `tendsto_integral_cutH_half`: the cut-off approximants `cutC G n` of `N37_3CM`, now in `W`.
* **`equivalent_shift_half`**: for a zero-boundary field `h` on `W`, the laws of `h + G` and `h`
  are equivalent.
* **`equivalent_add_indep`**: an independent random shift with equivalent fibers gives an
  equivalent law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N4_1

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin
  MarkovZB MarkovHarm

variable {W : Window}

/-! ### Cameron–Martin for a limit of compactly supported shifts and the cut-off approximants
(copied from `N37_3CM`, whose import closure contains node 4.1) -/

theorem comb_cmSigmaW {Ω : Type*} {X : Test W → Ω → ℝ} (f : zsSub (W : Set ℂ)) :
    CameronMartin.comb X (MQ.cmSigma f) = X (cmTestOn f) := by
  funext ω
  simp [CameronMartin.comb, MQ.cmSigma, Finsupp.support_single_ne_zero]

/-- **Cameron–Martin for a limit of compactly supported shifts** on `Fld W`. -/
theorem equivalent_shift_limW (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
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
      rw [hσ, comb_cmSigmaW, comb_cmSigmaW, hX.covariance_eq, zeroGFFTestCov_eq_inner hadm,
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


/-- The smooth liftC from `0` below height `1/(n+1)` to `1` above height `2/(n+1)`. -/
def liftC (n : ℕ) (z : ℂ) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)

/-- `G` cut off smoothly below height `2/(n+1)`. -/
def cutC (G : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ := G z * liftC n z

theorem contDiff_liftC (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (liftC n) := by
  unfold liftC
  refine Real.smoothTransition.contDiff.comp ?_
  exact (contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const

theorem liftC_eq_zero {n : ℕ} {z : ℂ} (h : ((n : ℝ) + 1) * z.im - 1 ≤ 0) : liftC n z = 0 :=
  Real.smoothTransition.zero_of_nonpos h

theorem liftC_eq_one {n : ℕ} {z : ℂ} (h : 1 ≤ ((n : ℝ) + 1) * z.im - 1) : liftC n z = 1 :=
  Real.smoothTransition.one_of_one_le h

theorem abs_liftC_le (n : ℕ) (z : ℂ) : |liftC n z| ≤ 1 := by
  unfold liftC
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem exists_deriv_bound_st : ∃ B : NNReal, ∀ x, ‖deriv Real.smoothTransition x‖₊ ≤ B := by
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

theorem lipschitz_liftC (n : ℕ) {B : NNReal} (hB : ∀ x, ‖deriv Real.smoothTransition x‖₊ ≤ B) :
    LipschitzWith (B * ((n : NNReal) + 1)) (liftC n) := by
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


/-- On `ℍ`, the approximants eventually agree with `G` near each point. -/
theorem eventually_cutC_eq (G : ℂ → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ∃ N : ℕ, ∀ n, N ≤ n → cutC G n =ᶠ[𝓝 z] G := by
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
  simp only [cutC, liftC_eq_one (show 1 ≤ ((n : ℝ) + 1) * w.im - 1 by linarith), mul_one]


theorem integrable_mul_test_locW {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points W))
    (φ : Test W) : Integrable fun z => g z * φ z := by
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  have h1 : IntegrableOn g (tsupport (φ : ℂ → ℝ)) :=
    hg.integrableOn_compact_subset φ.tsupport_subset hK
  have h2 : IntegrableOn (fun z => g z * φ z) (tsupport (φ : ℂ → ℝ)) :=
    h1.mul_continuousOn φ.continuous.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h2
  by_contra h
  exact hz (by simp [image_eq_zero_of_notMem_tsupport h])



/-- **A shift controlled on the half-plane and cut for the window `W`**: smooth on `ℍ`, of size
`O(Im z)` with bounded gradient there, and vanishing on `ℍ` off a compact set whose part in `ℍ`
lies in `W`. -/
structure HalfCut (W : Window) (G : ℂ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G H
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ H, |G z| ≤ M * z.im ∧ ‖fderiv ℝ G z‖ ≤ M
  supp : ∃ K : Set ℂ, IsCompact K ∧ K ∩ H ⊆ points W ∧ ∀ z ∈ H, G z ≠ 0 → z ∈ K

theorem eventually_cutH_zero (G : ℂ → ℝ) {n : ℕ} {z : ℂ} (hz : ((n : ℝ) + 1) * z.im - 1 < 0) :
    cutC G n =ᶠ[𝓝 z] fun _ => 0 := by
  have ho : IsOpen {w : ℂ | ((n : ℝ) + 1) * w.im - 1 < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [ho.mem_nhds hz] with w hw
  simp only [cutC, liftC_eq_zero (le_of_lt hw), mul_zero]

theorem mem_H_of_not {n : ℕ} {z : ℂ} (hz : ¬ ((n : ℝ) + 1) * z.im - 1 < 0) : z ∈ H := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  show 0 < z.im
  by_contra h
  have : ((n : ℝ) + 1) * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 h)
  exact hz (by linarith)

theorem contDiff_cutH_half {G : ℂ → ℝ} (hG : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G H)
    (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutC G n) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : ((n : ℝ) + 1) * z.im - 1 < 0
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_cutH_zero G hz)
  · exact (hG.contDiffAt (QuantumZipper.isOpen_H.mem_nhds (mem_H_of_not hz))).mul
      (contDiff_liftC n).contDiffAt

/-- The compact set carrying the `n`-th approximant. -/
def cutSet (K : Set ℂ) (n : ℕ) : Set ℂ := K ∩ {z | 1 ≤ ((n : ℝ) + 1) * z.im}

theorem tsupport_cutH_subset {G : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hGK : ∀ z ∈ H, G z ≠ 0 → z ∈ K) (n : ℕ) : tsupport (cutC G n) ⊆ cutSet K n := by
  refine closure_minimal (fun z hz => ?_) (hK.isClosed.inter (isClosed_le continuous_const
    (by fun_prop)))
  have hz' : G z * liftC n z ≠ 0 := hz
  have hl : liftC n z ≠ 0 := right_ne_zero_of_mul hz'
  have h1 : ¬ ((n : ℝ) + 1) * z.im - 1 ≤ 0 := fun h => hl (liftC_eq_zero h)
  have h2 : ¬ ((n : ℝ) + 1) * z.im - 1 < 0 := fun h => h1 h.le
  exact ⟨hGK z (mem_H_of_not h2) (left_ne_zero_of_mul hz'), by
    show 1 ≤ ((n : ℝ) + 1) * z.im; linarith [not_le.1 h1]⟩

theorem cutSet_subset {K : Set ℂ} (hKW : K ∩ H ⊆ points W) (n : ℕ) : cutSet K n ⊆ points W := by
  intro z hz
  refine hKW ⟨hz.1, ?_⟩
  have h2 : ¬ ((n : ℝ) + 1) * z.im - 1 < 0 := by
    have := hz.2
    simp only [Set.mem_ofPred_eq] at this
    linarith
  exact mem_H_of_not h2

theorem mem_zeroSpace_cutH_half {G : ℂ → ℝ} (hG : HalfCut W G) (n : ℕ) :
    cutC G n ∈ zeroSpace (points W) := by
  obtain ⟨K, hK, hKW, hGK⟩ := hG.supp
  have hsub := tsupport_cutH_subset hK hGK n
  refine ⟨contDiff_cutH_half hG.smooth n, ?_, hsub.trans (cutSet_subset hKW n)⟩
  exact (hK.inter_right (isClosed_le continuous_const (by fun_prop))).of_isClosed_subset
    (isClosed_tsupport _) hsub

/-- **A uniform bound on the gradients of the approximants.** -/
theorem exists_fderiv_cutH_half {G : ℂ → ℝ} (hG : HalfCut W G) :
    ∃ C : ℝ, ∀ n z, ‖fderiv ℝ (cutC G n) z‖ ≤ C := by
  obtain ⟨B, hB⟩ := exists_deriv_bound_st
  obtain ⟨M, hM0, hM⟩ := hG.bound
  refine ⟨M * 2 * B + M, fun n z => ?_⟩
  by_cases h0 : ((n : ℝ) + 1) * z.im - 1 < 0
  · rw [(eventually_cutH_zero G h0).fderiv_eq, fderiv_const_apply, norm_zero]
    positivity
  have hzH := mem_H_of_not h0
  have hd1 : DifferentiableAt ℝ G z :=
    (hG.smooth.contDiffAt (QuantumZipper.isOpen_H.mem_nhds hzH)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (liftC n) z := (contDiff_liftC n).differentiable (by simp) z
  have e : fderiv ℝ (cutC G n) z = G z • fderiv ℝ (liftC n) z + liftC n z • fderiv ℝ G z := by
    unfold cutC
    exact fderiv_mul hd1 hd2
  obtain ⟨hGz, hdG⟩ := hM z hzH
  have key : |G z| * ‖fderiv ℝ (liftC n) z‖ ≤ M * 2 * B := by
    by_cases h1 : 1 < ((n : ℝ) + 1) * z.im - 1
    · have hev : liftC n =ᶠ[𝓝 z] fun _ => 1 := by
        have ho : IsOpen {w : ℂ | 1 < ((n : ℝ) + 1) * w.im - 1} :=
          isOpen_lt continuous_const (by fun_prop)
        filter_upwards [ho.mem_nhds h1] with w hw
        exact liftC_eq_one (le_of_lt hw)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, mul_zero]
      positivity
    have him : 0 ≤ z.im := le_of_lt hzH
    have hle : ((n : ℝ) + 1) * z.im ≤ 2 := by linarith [not_lt.1 h1]
    have hf := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lipschitz_liftC n hB)
    push_cast at hf
    calc |G z| * ‖fderiv ℝ (liftC n) z‖ ≤ (M * z.im) * (B * ((n : ℝ) + 1)) :=
          mul_le_mul hGz hf (norm_nonneg _) (by positivity)
      _ = M * B * (((n : ℝ) + 1) * z.im) := by ring
      _ ≤ M * B * 2 := by gcongr
      _ = M * 2 * B := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]; exact key
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_liftC_le n z)).trans hdG

/-- **The approximants converge in Dirichlet energy on `W`.** -/
theorem exists_tendsto_gradFeat_cutH_half {G : ℂ → ℝ} (hG : HalfCut W G)
    (hWH : points W ⊆ H) :
    ∃ v : GradSpace (points W),
      Tendsto (fun n => gradFeat (points W) (cutC G n)) atTop (𝓝 v) := by
  set D : Set ℂ := points W with hD
  obtain ⟨K, hK, hKW, hGK⟩ := hG.supp
  have hDm : MeasurableSet D := W.isOpen.measurableSet
  have hV := isDNSpace_zeroSpace D
  have hmem : ∀ n, cutC G n ∈ zeroSpace D := mem_zeroSpace_cutH_half hG
  have hmemsub : ∀ n k, cutC G n - cutC G k ∈ zeroSpace D := fun n k =>
    (zsSub D).sub_mem (hmem n) (hmem k)
  have hsub : ∀ n k, gradFeat D (cutC G n) - gradFeat D (cutC G k) =
      gradFeat D (cutC G n - cutC G k) := by
    intro n k
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (gradFeat D (cutC G k)),
      ← gradFeat_smul hV (-1) (hmem k), ← gradFeat_add hV (hmem n) (hV.smul_mem _ _ (hmem k))]
    congr 1
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  obtain ⟨C, hC⟩ := exists_fderiv_cutH_half hG
  have hdiff : ∀ n, Differentiable ℝ (cutC G n) := fun n =>
    (hV.smooth _ (hmem n)).differentiable one_ne_zero
  have hfd : ∀ n k z, fderiv ℝ (cutC G n - cutC G k) z =
      fderiv ℝ (cutC G n) z - fderiv ℝ (cutC G k) z := fun n k z =>
    fderiv_sub (hdiff n z) (hdiff k z)
  have hzero : ∀ n z, z ∉ K → fderiv ℝ (cutC G n) z = 0 := by
    intro n z hz
    by_contra h
    exact hz (tsupport_cutH_subset hK hGK n (support_fderiv_subset ℝ h)).1
  have henergy : Tendsto (fun p : ℕ × ℕ => dirichletEnergyOn D (cutC G p.1 - cutC G p.2))
      atTop (𝓝 0) := by
    unfold dirichletEnergyOn
    have hlim : Tendsto (fun p : ℕ × ℕ => ∫ z in D, ‖fderiv ℝ (cutC G p.1 - cutC G p.2) z‖ ^ 2)
        atTop (𝓝 (∫ z in D, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (K.indicator fun _ => (2 * C) ^ 2) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun p =>
          ((((hV.smooth _ (hmemsub p.1 p.2)).continuous_fderiv one_ne_zero).norm).pow
            2).aestronglyMeasurable
      · refine Eventually.of_forall fun p => Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hfd]
        by_cases hz : z ∈ K
        · rw [indicator_of_mem hz]
          have h2 : ‖fderiv ℝ (cutC G p.1) z - fderiv ℝ (cutC G p.2) z‖ ≤ 2 * C := by
            refine (norm_sub_le _ _).trans ?_
            linarith [hC p.1 z, hC p.2 z]
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        · rw [indicator_of_notMem hz, hzero _ _ hz, hzero _ _ hz, sub_zero, norm_zero]
          norm_num
      · exact ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator
          hK.isClosed.measurableSet).restrict
      · refine ae_restrict_of_forall_mem hDm fun z hz => ?_
        obtain ⟨N, hN⟩ := eventually_cutC_eq G (z := z) (hWH hz)
        refine tendsto_const_nhds.congr' ?_
        rw [EventuallyEq, eventually_atTop]
        refine ⟨(N, N), fun p hp => ?_⟩
        rw [hfd, (hN p.1 hp.1).fderiv_eq, (hN p.2 hp.2).fderiv_eq, sub_self, norm_zero]
        norm_num
    simpa using hlim.const_mul (2 * Real.pi)⁻¹
  have hcauchy : CauchySeq fun n => gradFeat D (cutC G n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h3 := (Real.continuous_sqrt.tendsto 0).comp henergy
    simp only [Real.sqrt_zero] at h3
    refine h3.congr fun p => ?_
    simp only [Function.comp_apply]
    rw [← norm_gradFeat_sq (hV.smooth _ (hmemsub p.1 p.2)) (hV.energy _ (hmemsub p.1 p.2)),
      ← hsub, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  exact cauchySeq_tendsto_of_complete hcauchy

theorem locallyIntegrableOn_half {G : ℂ → ℝ} (hG : HalfCut W G) (hWH : points W ⊆ H) :
    LocallyIntegrableOn G (points W) :=
  (hG.smooth.continuousOn.mono hWH).locallyIntegrableOn W.isOpen.measurableSet

/-- **The approximants converge as distributions on `W`.** -/
theorem tendsto_integral_cutH_half {G : ℂ → ℝ} (hG : HalfCut W G) (hWH : points W ⊆ H)
    (φ : Test W) :
    Tendsto (fun n => ∫ z, cutC G n z * φ z) atTop (𝓝 (∫ z, G z * φ z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖G z * φ z‖) (fun n => ?_)
    (integrable_mul_test_locW (locallyIntegrableOn_half hG hWH) φ).norm
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · exact ((contDiff_cutH_half hG.smooth n).continuous.mul φ.continuous).aestronglyMeasurable
  · rw [cutC, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (liftC n z)]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_liftC_le n z)
  · by_cases hz : z ∈ points W
    · obtain ⟨N, hN⟩ := eventually_cutC_eq G (hWH hz)
      refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      exact ⟨N, fun n hn => by rw [(hN n hn).eq_of_nhds]⟩
    · have hφz : φ z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))
      simp [hφz]

/-- **Cameron–Martin in a window of the half-plane** for a shift cut on `ℍ`. -/
theorem equivalent_shift_half (hWH : points W ⊆ H) (hne : (points W).Nonempty)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld W} (hh : IsZeroBoundaryGFF W h P) {G : ℂ → ℝ}
    (hG : HalfCut W G) :
    Equivalent ((P.map h).map (· + regular W G)) (P.map h) := by
  obtain ⟨v, hv⟩ := exists_tendsto_gradFeat_cutH_half hG hWH
  exact equivalent_shift_limW (zbAdmissible_of_subset_H hWH) hne hh
    (locallyIntegrableOn_half hG hWH)
    (fun n => ⟨cutC G n, mem_zeroSpace_cutH_half hG n⟩) v hv
    (tendsto_integral_cutH_half hG hWH)

end IGBlueprint.Lib.N4_1

namespace IGBlueprint.Lib.N4_1

open IGBlueprint LQGMetric

variable {W : Window}

theorem measurable_add_pair : Measurable fun p : Fld W × Fld W => p.1 + p.2 :=
  measurable_distOn_iff.2 fun φ =>
    ((measurable_distOn_apply φ).comp measurable_fst).add
      ((measurable_distOn_apply φ).comp measurable_snd)

/-- **A random independent shift with equivalent fibers gives an equivalent law.** -/
theorem equivalent_add_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X T : Ω → Fld W} (hX : Measurable X) (hT : Measurable T)
    (hind : IndepFun X T P)
    (hfib : ∀ᵐ ω ∂P, Equivalent ((P.map X).map (· + T ω)) (P.map X)) :
    Equivalent (P.map fun ω => X ω + T ω) (P.map X) := by
  set ν := P.map X with hν
  set μ := P.map T with hμ
  have hprod : P.map (fun ω => (X ω, T ω)) = ν.prod μ :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hT.aemeasurable).1 hind
  -- the law of the sum, fiber by fiber
  have key : ∀ A : Set (Fld W), MeasurableSet A →
      (P.map fun ω => X ω + T ω) A = ∫⁻ ω, ν ((· + T ω) ⁻¹' A) ∂P := by
    intro A hA
    have hS : MeasurableSet {p : Fld W × Fld W | p.1 + p.2 ∈ A} := measurable_add_pair hA
    have e1 : (P.map fun ω => X ω + T ω) = (P.map fun ω => (X ω, T ω)).map
        (fun p : Fld W × Fld W => p.1 + p.2) := by
      rw [Measure.map_map measurable_add_pair (hX.prodMk hT)]
      rfl
    rw [e1, Measure.map_apply measurable_add_pair hA, hprod]
    rw [show (fun p : Fld W × Fld W => p.1 + p.2) ⁻¹' A = {p | p.1 + p.2 ∈ A} from rfl,
      Measure.prod_apply_symm hS]
    have hg : Measurable fun t : Fld W => ν ((fun x => (x, t)) ⁻¹'
        {p : Fld W × Fld W | p.1 + p.2 ∈ A}) :=
      measurable_measure_prodMk_right hS
    rw [hμ, lintegral_map hg hT]
    rfl
  have hfibA : ∀ A : Set (Fld W), MeasurableSet A → ∀ᵐ ω ∂P,
      (ν ((· + T ω) ⁻¹' A) = 0 ↔ ν A = 0) := by
    intro A hA
    filter_upwards [hfib] with ω hω
    rw [← Measure.map_apply (N25_2.measurable_add_fld (T ω)) hA]
    exact ⟨fun h => hω.2 h, fun h => hω.1 h⟩
  have hmeas : ∀ A : Set (Fld W), MeasurableSet A →
      Measurable fun ω => ν ((· + T ω) ⁻¹' A) := by
    intro A hA
    have hS : MeasurableSet {p : Fld W × Fld W | p.1 + p.2 ∈ A} := measurable_add_pair hA
    exact (measurable_measure_prodMk_right hS).comp hT
  refine ⟨Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_,
    Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
  · rw [key A hA]
    refine (lintegral_eq_zero_iff (hmeas A hA)).2 ?_
    filter_upwards [hfibA A hA] with ω hω
    exact hω.2 h0
  · rw [key A hA, lintegral_eq_zero_iff (hmeas A hA)] at h0
    obtain ⟨ω, hω1, hω2⟩ := (h0.and (hfibA A hA)).exists
    exact hω2.1 hω1

end IGBlueprint.Lib.N4_1
