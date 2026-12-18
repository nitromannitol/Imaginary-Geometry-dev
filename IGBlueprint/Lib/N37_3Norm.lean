import IGBlueprint.Lib.N37_3Gm
import IGBlueprint.Lib.N37_3CM
import InteractingSLE.GFF.LocalSets.MarkovNesting

/-!
# Node 37.3: the normalization of the observation function

* `eLpNorm_pullT_le`: pulling a test supported in the chart domain back to `H` does not increase
  the `L²` norm of its pairing under the zero-boundary law (conformal invariance of the covariance
  and monotonicity in the domain);
* `pullT_sub`: `pullT` is additive on tests supported in the chart domain;
* `fast_coordinate`: for tests whose pairings have summable `L²` steps, the pairings converge almost
  surely to their upper limit `Yl`, and `exp (Yl − c/2)` is a Cameron–Martin density.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N37_3Nm

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.CameronMartin
open InteractingSLE (Chart)
open IGBlueprint.Lib.N37_3Gm

/-- The zero-boundary law on `H`. -/
abbrev nu0 : Measure HField := gffLaw hWin fun _ => 0

theorem isProb_nu0 : IsProbabilityMeasure nu0 :=
  N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm locallyIntegrableOn_zero

attribute [local instance] isProb_nu0

theorem zb_nu0 : IsZBGFFProcess hWin (fun φ (T : HField) => T φ) nu0 :=
  (N25_2.isZeroBoundaryGFF_gffLaw_zero N37_3.hWin_adm).process

theorem memLp_eval (φ : HTest) : MemLp (fun T : HField => T φ) 2 nu0 :=
  (zb_nu0.gaussian.hasGaussianLaw_eval φ).memLp_two

/-! ### The `L²` transfer through the chart -/

theorem sq_norm_zbRiesz (φ : HTest) :
    ‖zbRiesz hWin φ‖ ^ 2 = zeroGFFTestCov (hWin : Set ℂ) φ φ := by
  rw [zeroGFFTestCov_eq_inner N37_3.hWin_adm, real_inner_self_eq_norm_sq]

/-- **Pulling back through the chart does not increase the `L²` norm.** -/
theorem eLpNorm_pullT_le (a : Stage) (φ : HTest) (hφ : tsupport φ ⊆ (chartS a).dom) :
    eLpNorm (fun T : HField => T (pullT a φ)) 2 nu0 ≤ eLpNorm (fun T : HField => T φ) 2 nu0 := by
  rw [N37_3Ob.eLpNorm_eval, N37_3Ob.eLpNorm_eval]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := isConformal_chartS a
  have hcov : zeroGFFTestCov (hWin : Set ℂ) (pullT a φ) (pullT a φ) ≤
      zeroGFFTestCov (hWin : Set ℂ) φ φ := by
    rw [pullT_eq a φ hφ]
    have e := Chart.zeroGFFTestCov_pushTest hc (N37_3.pullTest hc φ hφ) (N37_3.pullTest hc φ hφ)
    rw [← N37_3.pushTest_pullTest hc φ hφ] at e
    exact (le_of_eq e.symm).trans (InteractingSLE.LocalSets.zeroGFFTestCov_mono
      (chartS a).dom.isOpen isOpen_H hc.dom_subset subset_rfl φ)
  rw [← sq_norm_zbRiesz, ← sq_norm_zbRiesz] at hcov
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hcov

theorem tsupport_sub_testH (φ₁ φ₂ : HTest) :
    tsupport (φ₁ - φ₂ : HTest) ⊆ tsupport φ₁ ∪ tsupport φ₂ := by
  have e : ((φ₁ - φ₂ : HTest) : ℂ → ℝ) = (φ₁ : ℂ → ℝ) - φ₂ := rfl
  rw [e, tsupport, tsupport, tsupport, ← closure_union]
  exact closure_mono (Function.support_sub _ _)

/-- **`pullT` is additive on the chart domain.** -/
theorem pullT_sub (a : Stage) (φ₁ φ₂ : HTest) (h₁ : tsupport φ₁ ⊆ (chartS a).dom)
    (h₂ : tsupport φ₂ ⊆ (chartS a).dom) : pullT a (φ₁ - φ₂) = pullT a φ₁ - pullT a φ₂ := by
  have h : tsupport (φ₁ - φ₂ : HTest) ⊆ (chartS a).dom :=
    (tsupport_sub_testH φ₁ φ₂).trans (union_subset h₁ h₂)
  have hc := isConformal_chartS a
  ext w
  show pullT a (φ₁ - φ₂) w = pullT a φ₁ w - pullT a φ₂ w
  by_cases hw : w ∈ H
  · rw [pullT_eq a _ h, pullT_eq a _ h₁, pullT_eq a _ h₂, N37_3.pullTest_apply hc _ h hw,
      N37_3.pullTest_apply hc _ h₁ hw, N37_3.pullTest_apply hc _ h₂ hw]
    show _ * (φ₁ _ - φ₂ _) = _
    ring
  · have hw' : w ∉ (hWin : Set ℂ) := hw
    rw [(pullT a (φ₁ - φ₂)).zero_on_compl hw', (pullT a φ₁).zero_on_compl hw',
      (pullT a φ₂).zero_on_compl hw']
    simp

/-! ### Pairings with summable `L²` steps -/

theorem half_pow_succ (n : ℕ) : 2 * (1 / 2 : ℝ≥0∞) ^ (n + 1) = (1 / 2 : ℝ≥0∞) ^ n := by
  rw [pow_succ, mul_comm, mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero
    ENNReal.ofNat_ne_top, mul_one]

theorem telescope {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfast : ∀ k, eLpNorm (f (k + 1) - f k) 2 μ ≤ (1 / 2 : ℝ≥0∞) ^ k) {N n : ℕ} (h : N ≤ n) :
    eLpNorm (f n - f N) 2 μ + 2 * (1 / 2 : ℝ≥0∞) ^ n ≤ 2 * (1 / 2 : ℝ≥0∞) ^ N := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [← sub_add_sub_cancel (f (n + 1)) (f n) (f N), half_pow_succ]
    calc eLpNorm (f (n + 1) - f n + (f n - f N)) 2 μ + (1 / 2 : ℝ≥0∞) ^ n
        ≤ eLpNorm (f (n + 1) - f n) 2 μ + eLpNorm (f n - f N) 2 μ + (1 / 2 : ℝ≥0∞) ^ n := by
          gcongr
          exact eLpNorm_add_le ((hf _).sub (hf _)) ((hf _).sub (hf _)) one_le_two
      _ ≤ (1 / 2 : ℝ≥0∞) ^ n + eLpNorm (f n - f N) 2 μ + (1 / 2 : ℝ≥0∞) ^ n := by
          gcongr
          exact hfast n
      _ = eLpNorm (f n - f N) 2 μ + 2 * (1 / 2 : ℝ≥0∞) ^ n := by ring
      _ ≤ _ := ih

theorem cauchy_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfast : ∀ k, eLpNorm (f (k + 1) - f k) 2 μ ≤ (1 / 2 : ℝ≥0∞) ^ k) {N n m : ℕ} (hn : N ≤ n)
    (hm : N ≤ m) : eLpNorm (f n - f m) 2 μ ≤ 4 * (1 / 2 : ℝ≥0∞) ^ N := by
  rw [← sub_sub_sub_cancel_right (f n) (f m) (f N)]
  refine (eLpNorm_sub_le ((hf _).sub (hf _)) ((hf _).sub (hf _)) one_le_two).trans ?_
  have h1 := (le_self_add).trans (telescope hf hfast hn)
  have h2 := (le_self_add).trans (telescope hf hfast hm)
  calc _ ≤ 2 * (1 / 2 : ℝ≥0∞) ^ N + 2 * (1 / 2 : ℝ≥0∞) ^ N := add_le_add h1 h2
    _ = 4 * (1 / 2 : ℝ≥0∞) ^ N := by ring

/-- The upper limit of the pairings. -/
def Yl (φ : ℕ → HTest) (T : HField) : ℝ := limsup (fun k => T (φ k)) atTop

theorem measurable_Yl (φ : ℕ → HTest) : Measurable (Yl φ) :=
  Measurable.limsup fun _ => N25_2.measurable_eval _

theorem comb_single {Ω : Type*} {X : HTest → Ω → ℝ} (φ : HTest) :
    CameronMartin.comb X (Finsupp.single φ 1) = X φ := by
  funext ω
  simp [CameronMartin.comb]

theorem covShift_single {Ω : Type*} [MeasurableSpace Ω] {X : HTest → Ω → ℝ} {P : Measure Ω}
    (φ j : HTest) : covShift X P (Finsupp.single φ 1) j = cov[X j, X φ; P] := by
  simp [covShift, covK]

theorem inner_toLp (φ ψ : HTest) :
    ⟪(memLp_eval φ).toLp _, (memLp_eval ψ).toLp _⟫ =
      cov[fun T : HField => T φ, fun T : HField => T ψ; nu0] := by
  rw [covariance_eq_sub (memLp_eval φ) (memLp_eval ψ), zb_nu0.centered, zb_nu0.centered,
    zero_mul, sub_zero, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_eval φ).coeFn_toLp, (memLp_eval ψ).coeFn_toLp] with T h1 h2
  simp only [h1, h2, Pi.mul_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real]
  ring

/-- **Cameron–Martin for pairings with summable `L²` steps.** -/
theorem fast_coordinate (φ : ℕ → HTest)
    (hfast : ∀ k, eLpNorm (fun T : HField => T (φ (k + 1)) - T (φ k)) 2 nu0 ≤
      (1 / 2 : ℝ≥0∞) ^ k) :
    ∃ (c : ℝ) (m : HTest → ℝ),
      (∀ᵐ T ∂nu0, Tendsto (fun k => T (φ k)) atTop (𝓝 (Yl φ T))) ∧
      (nu0.withDensity fun T => ENNReal.ofReal (Real.exp (Yl φ T - c / 2))).map N25_2.ev =
        nu0.map (fun T j => T j + m j) ∧
      ∀ j : HTest, Tendsto (fun n => cov[fun T : HField => T j, fun T : HField => T (φ n); nu0])
        atTop (𝓝 (m j)) := by
  set f : ℕ → HField → ℝ := fun n T => T (φ n) with hfdef
  have hf : ∀ n, AEStronglyMeasurable (f n) nu0 := fun n =>
    (N25_2.measurable_eval _).aestronglyMeasurable
  have hfast' : ∀ k, eLpNorm (f (k + 1) - f k) 2 nu0 ≤ (1 / 2 : ℝ≥0∞) ^ k := hfast
  -- almost sure convergence
  have hB : ∑' i, 8 * (1 / 2 : ℝ≥0∞) ^ i ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 ?_)
    exact (tsub_pos_of_lt (by norm_num : (1 / 2 : ℝ≥0∞) < 1)).ne'
  have hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m → eLpNorm (f n - f m) 2 nu0 <
      8 * (1 / 2 : ℝ≥0∞) ^ N := fun N n m hn hm => by
    refine (cauchy_bound hf hfast' hn hm).trans_lt ?_
    have hp : (1 / 2 : ℝ≥0∞) ^ N ≠ 0 := (ENNReal.pow_pos (by norm_num) _).ne'
    have hp' : (1 / 2 : ℝ≥0∞) ^ N ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
    rw [mul_comm 4, mul_comm 8]
    exact ENNReal.mul_lt_mul_right hp hp' (by norm_num)
  have hae := Lp.ae_tendsto_of_cauchy_eLpNorm hf one_le_two hB hcau
  have hae' : ∀ᵐ T ∂nu0, Tendsto (fun k => T (φ k)) atTop (𝓝 (Yl φ T)) := by
    filter_upwards [hae] with T ⟨l, hl⟩
    rw [Yl, hl.limsup_eq]
    exact hl
  -- the `L²` limit
  set G : ℕ → Lp ℝ 2 nu0 := fun n => (memLp_eval (φ n)).toLp _ with hG
  have hcs : CauchySeq G := by
    refine cauchySeq_of_edist_le_of_tsum_ne_top (fun n => (1 / 2 : ℝ≥0∞) ^ n) (fun n => ?_) ?_
    · rw [hG, Lp.edist_toLp_toLp, eLpNorm_sub_comm]
      exact hfast n
    · rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by norm_num : (1 / 2 : ℝ≥0∞) < 1)).ne'
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  set X : HTest → HField → ℝ := fun ψ T => T ψ with hX
  set σ : ℕ → HTest →₀ ℝ := fun n => Finsupp.single (φ n) 1 with hσ
  have hc : Tendsto (fun p : ℕ × ℕ =>
      cov[CameronMartin.comb X (σ p.1), CameronMartin.comb X (σ p.2); nu0]) atTop (𝓝 ⟪L, L⟫) := by
    have e : ∀ p : ℕ × ℕ, cov[CameronMartin.comb X (σ p.1), CameronMartin.comb X (σ p.2); nu0] =
        ⟪G p.1, G p.2⟫ := fun p => by
      rw [hσ, comb_single, comb_single, hG, inner_toLp]
    simp only [e]
    rw [← prod_atTop_atTop_eq]
    exact (hL.comp tendsto_fst).inner (hL.comp tendsto_snd)
  have hm : ∀ j : HTest, Tendsto (fun n => covShift X nu0 (σ n) j) atTop
      (𝓝 ⟪(memLp_eval j).toLp _, L⟫) := fun j => by
    have e : ∀ n, covShift X nu0 (σ n) j = ⟪(memLp_eval j).toLp _, G n⟫ := fun n => by
      rw [hσ, covShift_single, hG, inner_toLp]
    simp only [e]
    exact tendsto_const_nhds.inner hL
  obtain ⟨Y, hYm, -, hYL, hY⟩ :=
    GaussCM.exists_coordinate zb_nu0.gaussian zb_nu0.measurable zb_nu0.centered σ _ _ hc hm
  refine ⟨⟪L, L⟫, fun j => ⟪(memLp_eval j).toLp _, L⟫, hae', ?_,
    fun j => (hm j).congr fun n => by rw [hσ, covShift_single]⟩
  -- the `L²` limit is the upper limit
  have hcomb : ∀ n, CameronMartin.comb X (σ n) = f n := fun n => comb_single _
  have hYL' : Tendsto (fun n => eLpNorm (f n - Y) 2 nu0) atTop (𝓝 0) := by
    refine hYL.congr fun n => ?_
    rw [hcomb]
  obtain ⟨ns, hns, hYae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hf
    hYm.aestronglyMeasurable hYL').exists_seq_tendsto_ae
  have hYeq : ∀ᵐ T ∂nu0, Y T = Yl φ T := by
    filter_upwards [hYae, hae'] with T h1 h2
    exact tendsto_nhds_unique h1 (h2.comp hns.tendsto_atTop)
  have hden : (fun T => ENNReal.ofReal (Real.exp (Yl φ T - ⟪L, L⟫ / 2))) =ᵐ[nu0]
      fun T => ENNReal.ofReal (Real.exp (Y T - ⟪L, L⟫ / 2)) := by
    filter_upwards [hYeq] with T hT
    rw [hT]
  rw [withDensity_congr_ae hden]
  exact hY

/-! ### The normalization under a Gaussian law -/

/-- **The normalization of `gObs`** at a stage whose chart domain contains every collar test and
along which the deterministic part of the observation converges: under the law of mean `m`,
`∫⁻ gObs = exp (dl − c'/2 + c/2)`, and the normalized tilt is the law of the coordinates moved by
`m` and by a Cameron–Martin shift `μs`. -/
theorem norm_tilt (a : Stage) (q : ℝ) (ψ : ℕ → HTest) (b : ℕ → ℝ) (c' : ℝ)
    (hfastψ : ∀ k, eLpNorm (fun T : HField => T (ψ (k + 1)) - T (ψ k)) 2 nu0 ≤
      (1 / 2 : ℝ≥0∞) ^ k)
    (hdom : ∀ k, tsupport (ψ k) ⊆ (chartS a).dom) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points hWin)) {dl : ℝ}
    (hconv : Tendsto (fun k => regular hWin m (pullT a (ψ k)) -
      (N37_3Hc.cleanStage a).active q 0 (N37_3K0.lifeT a) (pullT a (ψ k)) - b k) atTop (𝓝 dl)) :
    ∃ (c : ℝ) (μs : HTest → ℝ),
      ∫⁻ F, gObs q ψ b c' a F ∂gffLaw hWin m = ENNReal.ofReal (Real.exp (dl - c' / 2 + c / 2)) ∧
      ((gffLaw hWin m).withDensity fun F =>
          gObs q ψ b c' a F / ∫⁻ F', gObs q ψ b c' a F' ∂gffLaw hWin m).map N25_2.ev =
        nu0.map (fun T j => T j + μs j + regular hWin m j) ∧
      ∀ j : HTest, Tendsto (fun k => cov[fun T : HField => T j,
        fun T : HField => T (pullT a (ψ k)); nu0]) atTop (𝓝 (μs j)) := by
  set φ : ℕ → HTest := fun k => pullT a (ψ k) with hφ
  have hfast : ∀ k, eLpNorm (fun T : HField => T (φ (k + 1)) - T (φ k)) 2 nu0 ≤
      (1 / 2 : ℝ≥0∞) ^ k := fun k => by
    have e : (fun T : HField => T (φ (k + 1)) - T (φ k)) =
        fun T : HField => T (pullT a (ψ (k + 1) - ψ k)) := by
      funext T
      rw [pullT_sub a _ _ (hdom _) (hdom _), map_sub]
    rw [e]
    refine (eLpNorm_pullT_le a _
      ((tsupport_sub_testH _ _).trans (union_subset (hdom _) (hdom _)))).trans ?_
    have e2 : (fun T : HField => T (ψ (k + 1) - ψ k)) =
        fun T : HField => T (ψ (k + 1)) - T (ψ k) := by
      funext T
      rw [map_sub]
    rw [e2]
    exact hfastψ k
  obtain ⟨c, μs, hae, hmap, hcov⟩ := fast_coordinate φ hfast
  have hgm : Measurable (gObs q ψ b c' a) := (measurable_gObs q ψ b c').of_uncurry_left
  have hadd := N25_2.measurable_add_fld (regular hWin m)
  have hgT : ∀ᵐ T ∂nu0, gObs q ψ b c' a (T + regular hWin m) =
      ENNReal.ofReal (Real.exp (Yl φ T - c / 2)) *
        ENNReal.ofReal (Real.exp (dl - c' / 2 + c / 2)) := by
    filter_upwards [hae] with T hT
    have hlim : Tendsto (fun k => (T + regular hWin m) (φ k) -
        (N37_3Hc.cleanStage a).active q 0 (N37_3K0.lifeT a) (φ k) - b k) atTop
        (𝓝 (Yl φ T + dl)) := by
      refine (hT.add hconv).congr fun k => ?_
      show T (φ k) + (regular hWin m (φ k) - _ - b k) = (T + regular hWin m) (φ k) - _ - b k
      rw [show (T + regular hWin m) (φ k) = T (φ k) + regular hWin m (φ k) from rfl]
      ring
    have hl2 : obsV q ψ b a (T + regular hWin m) = Yl φ T + dl := by
      unfold obsV
      exact hlim.limsup_eq
    unfold gObs
    rw [hl2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hsh : Measurable fun T : HField => fun j : HTest => T j + μs j :=
    measurable_pi_iff.2 fun j => (N25_2.measurable_eval j).add_const _
  have hDm : Measurable fun T => ENNReal.ofReal (Real.exp (Yl φ T - c / 2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_Yl φ).sub_const _))
  have hD1 : ∫⁻ T, ENNReal.ofReal (Real.exp (Yl φ T - c / 2)) ∂nu0 = 1 := by
    calc ∫⁻ T, ENNReal.ofReal (Real.exp (Yl φ T - c / 2)) ∂nu0
        = nu0.withDensity (fun T => ENNReal.ofReal (Real.exp (Yl φ T - c / 2))) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      _ = (nu0.withDensity fun T => ENNReal.ofReal (Real.exp (Yl φ T - c / 2))).map
          N25_2.ev univ := by
          rw [Measure.map_apply N25_2.measurable_ev MeasurableSet.univ, preimage_univ]
      _ = nu0.map (fun T j => T j + μs j) univ := by rw [hmap]
      _ = 1 := by rw [Measure.map_apply hsh MeasurableSet.univ, preimage_univ, measure_univ]
  have hint : ∫⁻ F, gObs q ψ b c' a F ∂gffLaw hWin m =
      ENNReal.ofReal (Real.exp (dl - c' / 2 + c / 2)) := by
    rw [N37_3.gffLaw_eq_map_add hm, lintegral_map hgm hadd, lintegral_congr_ae hgT,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hD1, one_mul]
  refine ⟨c, μs, hint, ?_, hcov⟩
  have hZ0 : ENNReal.ofReal (Real.exp (dl - c' / 2 + c / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hW : (gffLaw hWin m).withDensity
      (fun F => gObs q ψ b c' a F / ∫⁻ F', gObs q ψ b c' a F' ∂gffLaw hWin m) =
      (nu0.withDensity fun T => ENNReal.ofReal (Real.exp (Yl φ T - c / 2))).map
        (· + regular hWin m) := by
    rw [hint, N37_3.gffLaw_eq_map_add hm]
    ext s hs
    rw [withDensity_apply _ hs, setLIntegral_map hs (hgm.div_const _) hadd,
      Measure.map_apply hadd hs, withDensity_apply _ (hadd hs)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hgT] with T hT
    rw [hT, ENNReal.mul_div_cancel_right hZ0 ENNReal.ofReal_ne_top]
  have hsh2 : Measurable fun v : HTest → ℝ => fun j : HTest => v j + regular hWin m j :=
    measurable_pi_iff.2 fun j => (measurable_pi_apply j).add_const _
  have e : N25_2.ev ∘ (· + regular hWin m) =
      (fun v : HTest → ℝ => fun j : HTest => v j + regular hWin m j) ∘ N25_2.ev := by
    funext T
    rfl
  rw [hW, Measure.map_map N25_2.measurable_ev hadd, e, ← Measure.map_map hsh2 N25_2.measurable_ev,
    hmap, Measure.map_map hsh2 hsh]
  rfl

/-! ### The collar subsequence, chosen before the density -/

/-- **A fast collar subsequence that reads every density.** The subsequence `ns` and the constant
`c'` depend only on the cut-off `G`: for every density `exp (Y (· − m) − c/2)` of the law of mean
`m + G`, almost surely the collar pairings converge along `ns` and read it. -/
theorem exists_collar_seq {m G : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hG0 : ∀ x : ℝ, G x = 0) :
    ∃ (ns : ℕ → ℕ) (c' : ℝ), StrictMono ns ∧
      (∀ k, eLpNorm (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (k + 1))) -
          T (N37_3Ob.collarT hG hGc (ns k))) 2 nu0 ≤ (1 / 2 : ℝ≥0∞) ^ k) ∧
      ∀ (Y : HField → ℝ) (c : ℝ), Measurable Y →
        gffLaw hWin (m + G) = (gffLaw hWin m).withDensity
          (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin m) - c / 2))) →
        ∀ᵐ h ∂gffLaw hWin m, ∃ y : ℝ,
          Tendsto (fun k => h (N37_3Ob.collarT hG hGc (ns k)) -
            ∫ z, m z * N37_3Ob.collarT hG hGc (ns k) z) atTop (𝓝 y) ∧
          ENNReal.ofReal (Real.exp (Y (h - regular hWin m) - c / 2)) =
            ENNReal.ofReal (Real.exp (y - c' / 2)) := by
  obtain ⟨Y', c', hY'm, hD', hL2⟩ := N37_3Ob.exists_density_shift_L2 hG hGc hG0
  have hpsi := N37_3Ob.tendsto_collarT hG hGc hG0 hY'm hL2
  have hN : ∀ k : ℕ, ∃ N, ∀ n ≥ N, eLpNorm (fun T : HField =>
      T (N37_3Ob.collarT hG hGc n) - Y' T) 2 nu0 ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) := fun k =>
    (ENNReal.tendsto_atTop_zero.1 hpsi) _ (ENNReal.pow_pos (by norm_num) _)
  choose N hN using hN
  have hmeas : ∀ n, AEStronglyMeasurable
      (fun T : HField => T (N37_3Ob.collarT hG hGc n) - Y' T) nu0 := fun n =>
    ((N25_2.measurable_eval _).sub hY'm).aestronglyMeasurable
  -- a.e. convergence along a subsequence of the fast one
  have hpsi1 := hpsi.comp (strictMono_domIdx N).tendsto_atTop
  have hTm := tendstoInMeasure_of_tendsto_eLpNorm
    (f := fun k (T : HField) => T (N37_3Ob.collarT hG hGc (domIdx N k))) two_ne_zero
    (fun k => (N25_2.measurable_eval _).aestronglyMeasurable) hY'm.aestronglyMeasurable hpsi1
  obtain ⟨φ, hφ, hae⟩ := hTm.exists_seq_tendsto_ae
  set ns := fun k => domIdx N (φ k) with hns
  have hnsm : StrictMono ns := (strictMono_domIdx N).comp hφ
  have hge : ∀ k, N k ≤ ns k := fun k =>
    (le_domIdx N k).trans ((strictMono_domIdx N).monotone (hφ.id_le k))
  refine ⟨ns, c', hnsm, fun k => ?_, fun Y c hYm hD => ?_⟩
  · have e : (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (k + 1))) -
        T (N37_3Ob.collarT hG hGc (ns k))) =
        (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (k + 1))) - Y' T) -
          (fun T : HField => T (N37_3Ob.collarT hG hGc (ns k)) - Y' T) := by
      funext T
      simp only [Pi.sub_apply]
      ring
    rw [e]
    refine (eLpNorm_sub_le (hmeas _) (hmeas _) one_le_two).trans ?_
    have h1 := hN (k + 1) _ (hge (k + 1))
    have h2 := hN k _ (hge k)
    calc _ ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1 + 1) + (1 / 2 : ℝ≥0∞) ^ (k + 1) := add_le_add h1 h2
      _ ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) + (1 / 2 : ℝ≥0∞) ^ (k + 1) :=
          add_le_add_left (pow_le_pow_of_le_one bot_le
            (by rw [one_div]; exact ENNReal.inv_le_one.2 one_le_two) (by omega)) _
      _ = (1 / 2 : ℝ≥0∞) ^ k := by rw [← two_mul, half_pow_succ]
  -- uniqueness of the density under `gffLaw m`
  have hGl : LocallyIntegrableOn G (points hWin) :=
    hG.continuous.locallyIntegrable.locallyIntegrableOn _
  haveI : IsProbabilityMeasure (gffLaw hWin (m + G)) :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (hm.add hGl)
  have hsub : Measurable fun T : HField => T - regular hWin m := by
    simp_rw [sub_eq_add_neg]; exact N25_2.measurable_add_fld _
  have hD2 := N37_3Ob.gffLaw_add_eq_withDensity_of hm hG hY'm hD'
  have hDm : ∀ {Z : HField → ℝ} (z : ℝ), Measurable Z → Measurable fun T : HField =>
      ENNReal.ofReal (Real.exp (Z (T - regular hWin m) - z / 2)) := fun z hZ =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hZ.comp hsub).sub_const _))
  have hfin : ∫⁻ T, ENNReal.ofReal (Real.exp (Y (T - regular hWin m) - c / 2)) ∂gffLaw hWin m ≠
      ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hD, measure_univ]
    exact ENNReal.one_ne_top
  have huniq := (withDensity_eq_iff (hDm c hYm).aemeasurable (hDm c' hY'm).aemeasurable hfin).1
    (hD.symm.trans hD2)
  -- transport the a.e. convergence to `gffLaw m`
  have hae' : ∀ᵐ h ∂gffLaw hWin m, Tendsto (fun k => (h - regular hWin m)
      (N37_3Ob.collarT hG hGc (ns k))) atTop (𝓝 (Y' (h - regular hWin m))) := by
    rw [N37_3.gffLaw_eq_map_add hm]
    refine ((N37_3Ob.addEquiv (regular hWin m)).measurableEmbedding.ae_map_iff).2 ?_
    filter_upwards [hae] with T hT
    have e : T + regular hWin m - regular hWin m = T := add_sub_cancel_right _ _
    show Tendsto (fun k => (T + regular hWin m - regular hWin m)
      (N37_3Ob.collarT hG hGc (ns k))) atTop (𝓝 (Y' (T + regular hWin m - regular hWin m)))
    rw [e]
    exact hT
  filter_upwards [huniq, hae'] with h h1 h2
  refine ⟨Y' (h - regular hWin m), h2.congr fun k => ?_, h1⟩
  show h (N37_3Ob.collarT hG hGc (ns k)) - regular hWin m (N37_3Ob.collarT hG hGc (ns k)) = _
  rw [N25_2.regular_apply hm]

/-! ### The patched observation function and its kernel -/

section Patch

variable (Mn : Stage → ℂ → ℝ) (q : ℝ) (ψ : ℕ → HTest) (b : ℕ → ℝ) (c' : ℝ)

/-- The deterministic part of the observation under the law of mean `Mn a`. -/
def dk (a : Stage) (k : ℕ) : ℝ :=
  regular hWin (Mn a) (pullT a (ψ k)) -
    (N37_3Hc.cleanStage a).active q 0 (N37_3K0.lifeT a) (pullT a (ψ k)) - b k

/-- The good stages: the chart domain holds every test and the deterministic part converges. -/
def goodS : Set Stage :=
  {a | (∀ k, tsupport (ψ k) ⊆ (chartS a).dom) ∧ ∃ l, Tendsto (dk Mn q ψ b a) atTop (𝓝 l)}

open Classical in
/-- `gObs` on the good stages, `1` elsewhere. -/
def gP (a : Stage) (F : HField) : ℝ≥0∞ := if a ∈ goodS Mn q ψ b then gObs q ψ b c' a F else 1

/-- The normalized tilt of the law of mean `Mn a` by `gP`. -/
def NP (a : Stage) : Measure HField :=
  (gffLaw hWin (Mn a)).withDensity fun F => gP Mn q ψ b c' a F / ∫⁻ F', gP Mn q ψ b c' a F'
    ∂gffLaw hWin (Mn a)

variable {Mn} (hloc : ∀ a, LocallyIntegrableOn (Mn a) (points hWin))
  (hmeas : ∀ φ : HTest, Measurable fun a => ∫ z, Mn a z * φ z)
include hloc hmeas

theorem measurable_regular_Mn : Measurable fun a => regular hWin (Mn a) := by
  rw [N25_2.measurable_fld_iff]
  intro φ
  have e : (fun a => regular hWin (Mn a) φ) = fun a => ∫ z, Mn a z * φ z := by
    funext a
    rw [N25_2.regular_apply (hloc a)]
  rw [e]
  exact hmeas φ

theorem measurable_dk (k : ℕ) : Measurable fun a => dk Mn q ψ b a k := by
  have h1 : Measurable fun a => regular hWin (Mn a) (pullT a (ψ k)) :=
    InteractingSLE.RandomTest.measurable_apply_of_forall_measurable
      (measurable_regular_Mn hloc hmeas) (T := fun a => pullT a (ψ k))
      (fun z => measurable_pullT (ψ k) z)
  have hA : Measurable fun a : Stage => (N37_3Hc.cleanStage a).active q 0 (N37_3K0.lifeT a) :=
    N37_3Hc.measurable_active' N37_3Hc.measurable_clean
      (fun a => (N37_3Hc.clean_good a).1) (fun a => (N37_3Hc.clean_good a).2)
      N37_3K0.measurable_lifeT measurable_const q
  have h2 : Measurable fun a : Stage =>
      (N37_3Hc.cleanStage a).active q 0 (N37_3K0.lifeT a) (pullT a (ψ k)) :=
    InteractingSLE.RandomTest.measurable_apply_of_forall_measurable hA
      (T := fun a => pullT a (ψ k)) (fun z => measurable_pullT (ψ k) z)
  exact (h1.sub h2).sub_const _

theorem measurableSet_goodS : MeasurableSet (goodS Mn q ψ b) := by
  have h1 : MeasurableSet {a : Stage | ∀ k, tsupport (ψ k) ⊆ (chartS a).dom} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun k => measurableSet_dom (ψ k)
  have h2 : MeasurableSet {a : Stage | ∃ l, Tendsto (dk Mn q ψ b a) atTop (𝓝 l)} :=
    measurableSet_exists_tendsto fun k => measurable_dk q ψ b hloc hmeas k
  exact h1.inter h2

theorem measurable_gP : Measurable (Function.uncurry (gP Mn q ψ b c')) := by
  classical
  have hs : MeasurableSet {p : Stage × HField | p.1 ∈ goodS Mn q ψ b} :=
    measurable_fst (measurableSet_goodS q ψ b hloc hmeas)
  exact Measurable.ite hs (measurable_gObs q ψ b c') measurable_const

variable {q ψ b c'}
variable (hfastψ : ∀ k, eLpNorm (fun T : HField => T (ψ (k + 1)) - T (ψ k)) 2 nu0 ≤
  (1 / 2 : ℝ≥0∞) ^ k)
include hfastψ

/-- **The normalizing integral is positive and finite at every stage.** -/
theorem lintegral_gP (a : Stage) :
    ∫⁻ F, gP Mn q ψ b c' a F ∂gffLaw hWin (Mn a) ≠ 0 ∧
      ∫⁻ F, gP Mn q ψ b c' a F ∂gffLaw hWin (Mn a) ≠ ∞ := by
  classical
  have : IsProbabilityMeasure (gffLaw hWin (Mn a)) :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (hloc a)
  by_cases ha : a ∈ goodS Mn q ψ b
  · obtain ⟨hdom, l, hl⟩ := ha
    obtain ⟨c, μs, hint, -⟩ := norm_tilt a q ψ b c' hfastψ hdom (hloc a) hl
    have e : (fun F => gP Mn q ψ b c' a F) = fun F => gObs q ψ b c' a F := by
      funext F
      unfold gP
      rw [if_pos ⟨hdom, l, hl⟩]
    rw [e, hint]
    exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  · have e : (fun F => gP Mn q ψ b c' a F) = fun _ => 1 := by
      funext F
      unfold gP
      rw [if_neg ha]
    rw [e, lintegral_const, measure_univ, mul_one]
    exact ⟨one_ne_zero, ENNReal.one_ne_top⟩

theorem isProb_NP (a : Stage) : IsProbabilityMeasure (NP Mn q ψ b c' a) := by
  obtain ⟨h0, ht⟩ := lintegral_gP hloc hmeas hfastψ a
  constructor
  rw [NP, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h0), ENNReal.mul_inv_cancel h0 ht]

theorem measurable_NP : Measurable (NP Mn q ψ b c') := by
  have hK : Measurable fun a => gffLaw hWin (Mn a) := N37_3.measurable_gffLaw_comp hloc hmeas
  let κ : ProbabilityTheory.Kernel Stage HField := ⟨fun a => gffLaw hWin (Mn a), hK⟩
  haveI : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun a => N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (hloc a)⟩
  have hg := measurable_gP q ψ b c' hloc hmeas
  have hf : Measurable (Function.uncurry fun a F =>
      gP Mn q ψ b c' a F / ∫⁻ F', gP Mn q ψ b c' a F' ∂κ a) :=
    hg.div ((Measurable.lintegral_kernel_prod_right' (κ := κ) hg).comp measurable_fst)
  have e : NP Mn q ψ b c' = ProbabilityTheory.Kernel.withDensity κ
      (fun a F => gP Mn q ψ b c' a F / ∫⁻ F', gP Mn q ψ b c' a F' ∂κ a) := by
    funext a
    rw [ProbabilityTheory.Kernel.withDensity_apply _ hf]
    rfl
  rw [e]
  exact (ProbabilityTheory.Kernel.withDensity κ _).measurable

/-- **The kernel at a good stage**: the law of the coordinates moved by the mean and by a
Cameron–Martin shift. -/
theorem NP_good {a : Stage} (ha : a ∈ goodS Mn q ψ b) :
    ∃ μs : HTest → ℝ, (NP Mn q ψ b c' a).map N25_2.ev =
      nu0.map (fun T j => T j + μs j + regular hWin (Mn a) j) ∧
      ∀ j : HTest, Tendsto (fun k => cov[fun T : HField => T j,
        fun T : HField => T (pullT a (ψ k)); nu0]) atTop (𝓝 (μs j)) := by
  classical
  obtain ⟨hdom, l, hl⟩ := ha
  obtain ⟨c, μs, -, hmap, hcov⟩ := norm_tilt a q ψ b c' hfastψ hdom (hloc a) hl
  refine ⟨μs, ?_, hcov⟩
  have e : gP Mn q ψ b c' a = gObs q ψ b c' a := by
    funext F
    unfold gP
    rw [if_pos ⟨hdom, l, hl⟩]
  rw [NP, e]
  exact hmap

end Patch

/-- **The density read through `gP`** (hobs's first clause at good stages), with the collar
subsequence chosen before the density. -/
theorem density_eq_gP {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j))
    (hG0 : ∀ x : ℝ, w j x = 0) (hm : LocallyIntegrableOn (d.word.mean d.k) (points hWin))
    (Mn : Stage → ℂ → ℝ) (G : HField → Stage) :
    ∃ (ψ : ℕ → HTest) (b : ℕ → ℝ) (c' : ℝ),
      (∀ k, eLpNorm (fun T : HField => T (ψ (k + 1)) - T (ψ k)) 2 nu0 ≤ (1 / 2 : ℝ≥0∞) ^ k) ∧
      ∀ (Y : HField → ℝ) (c : ℝ), Measurable Y →
        gffLaw hWin (d.word.mean d.k + w j) = (gffLaw hWin (d.word.mean d.k)).withDensity
          (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin (d.word.mean d.k)) - c / 2))) →
        ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k),
        ∀ t t' : ℝ≥0, t < t' → (t' : ℝ≥0∞) < (G h).life →
          (RootData.stopped (G h) t').generated → N37_3Kl.AllCont (G h) → (G h).W 0 = 0 →
          RootData.stopped (G h) t ∈ N37_3Rs.capA (E.N j).inner.edge.trace →
          RootData.stopped (G h) t ∈ goodS Mn d.k ψ b →
          ENNReal.ofReal (Real.exp (Y (h - regular hWin (d.word.mean d.k)) - c / 2)) =
            gP Mn d.k ψ b c' (RootData.stopped (G h) t) ((G h).active d.k h t) := by
  classical
  obtain ⟨ns, c', -, hfast, hall⟩ := exists_collar_seq hm hG hGc hG0
  refine ⟨fun k => N37_3Ob.collarT hG hGc (ns k),
    fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT hG hGc (ns k) z, c', hfast,
    fun Y c hYm hD => ?_⟩
  filter_upwards [hall Y c hYm hD] with h ⟨y, hy, hdy⟩ t t' htt' ht' hgen hac ha0 hcap hgood
  rw [hdy]
  unfold gP
  rw [if_pos hgood]
  unfold gObs
  congr 3
  exact obsV_eq_of hd E hwK j hG hGc ns G h hy htt' ht' hgen hac ha0 hcap

end IGBlueprint.Lib.N37_3Nm
