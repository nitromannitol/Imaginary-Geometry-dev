import IGBlueprint.Lib.N4_5Q
import IGBlueprint.Lib.N4_5R

/-!
# Node 14.3 strict route: Green-covariance convergence along growing first curve

For a continuous transient curve `η₁ : ℝ≥0 → ℂ` (`pt ∘ η₁ → pole`) and a fixed compact set
`K ⊆ ℂ` (in our application `K = η₂ '' Icc 0 r`), let
`V n := ℍ \ (η₁ '' Icc 0 (n + 1) ∪ K)` and `W := ℍ \ (range η₁ ∪ K)`.
Replaying the infinite-lifetime branch of `IGBlueprint.Lib.N4_5Q.synth` + `N4_5Q.traceCov` +
`N4_5R.cov_clopen`, we prove:

* `tendsto_zeroGFFTestCov_diff_range`: `zeroGFFTestCov (V n) φ φ → zeroGFFTestCov W φ φ` for
  every test function `φ : HTest`.
* `tendsto_zeroGFFTestCov_clopen`: if `U` is open and clopen in `W`, `D n` is open and clopen in
  `V n` with `U ⊆ D n`, and `tsupport φ ⊆ U`, then
  `zeroGFFTestCov (D n) φ φ → zeroGFFTestCov U φ φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N14_3Strict

open IGBlueprint QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N4_5O IGBlueprint.Lib.N4_5P IGBlueprint.Lib.N4_5Q IGBlueprint.Lib.N4_5R

local notation "QH" => QuantumZipper.H

private theorem isOpen_diff_prefix_union {η₁ : ℝ≥0 → ℂ} (hc₁ : Continuous η₁)
    {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    IsOpen (QH \ (η₁ '' Set.Icc 0 (n + 1 : ℝ≥0) ∪ K)) := by
  have h1 : IsCompact (η₁ '' Set.Icc 0 (n + 1 : ℝ≥0)) :=
    isCompact_Icc.image hc₁
  exact QuantumZipper.isOpen_H.sdiff (h1.union hK).isClosed

private theorem isClosed_range_of_tendsto_pole {η₁ : ℝ≥0 → ℂ} (hc₁ : Continuous η₁)
    (htr : Tendsto (pt ∘ η₁) atTop (𝓝 pole)) : IsClosed (Set.range η₁) := by
  have hinf : Tendsto (fun s => ‖η₁ s‖) atTop atTop := by
    have h2 : Tendsto η₁ atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
      tendsto_comap_iff.2 htr
    rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
    exact tendsto_norm_cocompact_atTop.comp h2
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hlim
  choose s hs using hu
  have hbd : ∃ M : ℝ, ∀ k, ‖η₁ (s k)‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hlim.norm.isBoundedUnder_le)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hM
    refine ⟨max M (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
      fun i => ‖u i‖), fun k => ?_⟩
    rw [hs k]
    by_cases hk : N ≤ k
    · exact (hN k hk).trans (le_max_left _ _)
    · have hk' : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
      exact (Finset.le_sup' (fun i => ‖u i‖) hk').trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop M)
  have hsle : ∀ k, s k ≤ T := fun k => by
    by_contra hgt
    have h1 := hT (s k) (le_of_not_ge hgt)
    linarith [hM k]
  obtain ⟨t₀, -, φ, hφ, hts⟩ := isCompact_Icc.tendsto_subseq (x := s) (fun k => ⟨zero_le, hsle k⟩)
  have htlim : Tendsto (fun k => u (φ k)) atTop (𝓝 (η₁ t₀)) := by
    have h1 := (hc₁.tendsto t₀).comp hts
    exact h1.congr fun k => hs (φ k)
  exact ⟨t₀, tendsto_nhds_unique htlim (hlim.comp hφ.tendsto_atTop)⟩

private theorem isOpen_diff_range_union {η₁ : ℝ≥0 → ℂ} (hc₁ : Continuous η₁)
    (htr : Tendsto (pt ∘ η₁) atTop (𝓝 pole)) {K : Set ℂ} (hK : IsCompact K) :
    IsOpen (QH \ (Set.range η₁ ∪ K)) :=
  QuantumZipper.isOpen_H.sdiff ((isClosed_range_of_tendsto_pole hc₁ htr).union hK.isClosed)

private theorem synth_range_union {η₁ : ℝ≥0 → ℂ} (htr : Tendsto (pt ∘ η₁) atTop (𝓝 pole))
    {K : Set ℂ} (d : GradSpace QH)
    (hd : ∀ n : ℕ, d ∈ KV (QH \ (η₁ '' Set.Icc 0 (n + 1 : ℝ≥0) ∪ K)))
    (hdW : d ∈ (KV (QH \ (Set.range η₁ ∪ K)))ᗮ) : d = 0 := by
  set V : ℕ → Set ℂ := fun n => QH \ (η₁ '' Set.Icc 0 (n + 1 : ℝ≥0) ∪ K)
  set W : Set ℂ := QH \ (Set.range η₁ ∪ K)
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_cut
  set C := √(2 + 32 * π ^ 2 * M ^ 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine eq_zero_of_approx fun ε hε => ?_
  set δ := min ε (min 1 (ε / (2 * C + 1)))
  have hδ : 0 < δ := lt_min hε (lt_min one_pos (by positivity))
  have happrox : ∀ m : ℕ, ∃ f ∈ zeroSpace (V m), ‖d - gradFeat QH f‖ ≤ δ := fun m => by
    obtain ⟨y, ⟨f, hf, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (mem_closure_of_KV (hd m)) δ hδ
    exact ⟨f, hf, by rw [← dist_eq_norm]; exact hy.le⟩
  have hT : ∀ k : ℕ, MeasurableSet {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} := fun k =>
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hanti : Antitone fun k : ℕ => {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} := fun i j hij z hz => by
    simp only [mem_ofPred_eq] at hz ⊢
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hnull : volume (⋂ k : ℕ, {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖}) = 0 := by
    have : (⋂ k : ℕ, {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖}) = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      simp only [mem_iInter, mem_ofPred_eq] at hz
      obtain ⟨k, hk⟩ := exists_nat_gt (4 * ‖z‖)
      have := hz k
      linarith
    rw [this, measure_empty]
  obtain ⟨k, hk⟩ := small_restr hT hanti hnull d hδ
  set R : ℝ := (k : ℝ) + 1
  have hR : 0 < R := by positivity
  have hinf : Tendsto (fun s => ‖η₁ s‖) atTop atTop := by
    have h2 : Tendsto η₁ atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
      tendsto_comap_iff.2 htr
    rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
    exact tendsto_norm_cocompact_atTop.comp h2
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop R)
  obtain ⟨m, hm⟩ := exists_nat_gt (T0 : ℝ)
  have hTm : T0 < (m + 1 : ℝ≥0) := by
    have h1 : (T0 : ℝ) < (m : ℝ) + 1 := by linarith
    exact_mod_cast h1
  obtain ⟨f, hf, hfd⟩ := happrox m
  have hfH : f ∈ zeroSpace QH := ⟨hf.1, hf.2.1, hf.2.2.trans sdiff_subset⟩
  set w : ℂ → ℝ := fun z => 1 - bump 0 R z
  have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := contDiff_const.sub (contDiff_bump 0 R)
  have hdw' : ∀ z, fderiv ℝ w z = -fderiv ℝ (bump 0 R) z := fun z => by rw [fderiv_const_sub]
  have hfg : f * (fun z => 1 - w z) ∈ zeroSpace W := by
    refine ⟨hf.1.mul (contDiff_const.sub hw), hf.2.1.mul_right, fun z hz => ?_⟩
    have h1 : z ∈ V m := hf.2.2 (tsupport_mul_subset_left hz)
    have h2 : z ∈ tsupport fun z => 1 - w z := tsupport_mul_subset_right hz
    refine ⟨h1.1, ?_⟩
    rintro (⟨s, rfl⟩ | hzK)
    · rcases le_or_gt s (m + 1 : ℝ≥0) with hsm | hsm
      · exact h1.2 (Or.inl ⟨s, ⟨zero_le, hsm⟩, rfl⟩)
      · refine (notMem_tsupport_iff_eventuallyEq.2 ?_) h2
        have hop : IsOpen {y : ℂ | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hop.mem_nhds (hT0 s (hTm.trans hsm).le)] with y hy
        simp only [w, Pi.zero_apply, sub_sub_cancel,
          bump_of_ge hR (show R ≤ ‖y - 0‖ by rw [sub_zero]; exact hy.le)]
    · exact h1.2 (Or.inr hzK)
  have hst := step d (hT k) hfH hw (p := 0) (a := R / 2) (b := R) (K := 2 * M / R) (by positivity)
    (fun z => by
      have h0 := bump_nonneg 0 R z; have h1 := bump_le_one 0 R z
      rw [abs_le]; constructor <;> simp only [w] <;> linarith)
    (fun z hz => by
      simp only [mem_ofPred_eq]
      by_contra hc
      rw [not_lt] at hc
      refine hz ?_
      simp only [w, bump_of_le hR (show ‖z - 0‖ ≤ R / 2 by rw [sub_zero]; linarith), sub_self])
    (fun z => by rw [hdw', norm_neg]; exact norm_fderiv_bump_le hR hM z)
    (fun z hz => by
      rw [hdw', neg_ne_zero] at hz
      by_contra hc
      simp only [ann, mem_ofPred_eq, not_and_or, not_le] at hc
      exact hz (fderiv_bump_eq_zero hR hc))
    (fun z hz => by
      simp only [ann, mem_ofPred_eq, sub_zero] at hz
      simp only [mem_ofPred_eq]
      linarith [hz.1])
    (fun r hr => ⟨-(r * Complex.I), by
        rw [sub_zero, norm_neg, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_of_nonneg (by linarith [hr.1])],
      image_eq_zero_of_notMem_tsupport fun h => by
        have hmem : (-(r * Complex.I)).im > 0 := (hf.2.2 h).1
        simp only [Complex.neg_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
          add_zero] at hmem
        linarith [hr.1]⟩)
    (fun z hz => by
      simp only [mem_ofPred_eq, not_lt] at hz
      refine fderiv_mul_eq_zero ?_
      have hop : IsOpen {y : ℂ | ‖y‖ < R / 2} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hop.mem_nhds (show ‖z‖ < R / 2 by linarith)] with y hy
      simp only [w, Pi.zero_apply,
        bump_of_le hR (show ‖y - 0‖ ≤ R / 2 by rw [sub_zero]; exact hy.le), sub_self])
    hfg hdW
  rw [const_eq hR] at hst
  exact ⟨_, _, hfd.trans (min_le_left _ _), hst.1, hst.2.trans (bound_arith hC (norm_nonneg _)
    (norm_nonneg _) hk hfd le_rfl hε)⟩

/-- **Green-covariance convergence along `V n = ℍ \ (η₁([0, n+1]) ∪ K) ↓ W = ℍ \ (range η₁ ∪ K)`.** -/
theorem tendsto_zeroGFFTestCov_diff_range {η₁ : ℝ≥0 → ℂ} (hc₁ : Continuous η₁)
    (htr : Tendsto (pt ∘ η₁) atTop (𝓝 pole)) {K : Set ℂ} (hK : IsCompact K) (φ : HTest) :
    Tendsto (fun n : ℕ => QuantumZipper.zeroGFFTestCov
        (QH \ (η₁ '' Set.Icc 0 (n + 1 : ℝ≥0) ∪ K)) φ φ)
      atTop (𝓝 (QuantumZipper.zeroGFFTestCov (QH \ (Set.range η₁ ∪ K)) φ φ)) := by
  set V : ℕ → Set ℂ := fun n => QH \ (η₁ '' Set.Icc 0 (n + 1 : ℝ≥0) ∪ K)
  set W : Set ℂ := QH \ (Set.range η₁ ∪ K)
  have hVo : ∀ n, IsOpen (V n) := fun n => isOpen_diff_prefix_union hc₁ hK n
  have hWo : IsOpen W := isOpen_diff_range_union hc₁ htr hK
  have hanti : Antitone V := fun i j hij z hz => by
    refine ⟨hz.1, fun h => hz.2 ?_⟩
    rcases h with ⟨s, hs, rfl⟩ | hK'
    · refine Or.inl ⟨s, ⟨hs.1, hs.2.trans ?_⟩, rfl⟩
      exact_mod_cast Nat.add_le_add_right hij 1
    · exact Or.inr hK'
  have hWV : ∀ n, W ⊆ V n := fun n z hz => by
    refine ⟨hz.1, fun h => hz.2 ?_⟩
    rcases h with ⟨s, -, rfl⟩ | hK'
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr hK'
  set c := QuantumZipper.Thm11Asm.covVec QH φ
  have hproj := tendsto_starProjection_anti (fun n => KV (V n)) (fun i j hij => KV_mono (hanti hij))
    (fun n => isClosed_KV _) (KV W) (fun n => KV_mono (hWV n))
    (fun d hd hdW => synth_range_union htr d hd hdW) c
  have hn := ((continuous_norm.tendsto _).comp hproj).pow 2
  have e1 : ∀ n, QuantumZipper.zeroGFFTestCov (V n) φ φ = ‖(KV (V n)).starProjection c‖ ^ 2 :=
    fun n => cov_eq_norm_proj (hVo n) sdiff_subset φ
  have e2 : QuantumZipper.zeroGFFTestCov W φ φ = ‖(KV W).starProjection c‖ ^ 2 :=
    cov_eq_norm_proj hWo sdiff_subset φ
  rw [e2]
  exact hn.congr fun n => (e1 n).symm

/-- **Green-covariance convergence on clopen components `D n ⊇ U` of `V n ↓ W`.** -/
theorem tendsto_zeroGFFTestCov_clopen {η₁ : ℝ≥0 → ℂ} (hc₁ : Continuous η₁)
    (htr : Tendsto (pt ∘ η₁) atTop (𝓝 pole)) {K : Set ℂ} (hK : IsCompact K)
    {D : ℕ → Set ℂ} {U : Set ℂ}
    (hDo : ∀ n, IsOpen (D n)) (hDV : ∀ n, D n ⊆ QH \ (η₁ '' Set.Icc 0 (n + 1 : ℝ≥0) ∪ K))
    (hDcl : ∀ n, closure (D n) ∩ (QH \ (η₁ '' Set.Icc 0 (n + 1 : ℝ≥0) ∪ K)) ⊆ D n)
    (hUo : IsOpen U) (hUW : U ⊆ QH \ (Set.range η₁ ∪ K))
    (hUcl : closure U ∩ (QH \ (Set.range η₁ ∪ K)) ⊆ U)
    (hUD : ∀ n, U ⊆ D n)
    {φ : HTest} (hφ : tsupport φ ⊆ U) :
    Tendsto (fun n : ℕ => QuantumZipper.zeroGFFTestCov (D n) φ φ)
      atTop (𝓝 (QuantumZipper.zeroGFFTestCov U φ φ)) := by
  have hbase := tendsto_zeroGFFTestCov_diff_range hc₁ htr hK φ
  have h1 : ∀ n : ℕ, QuantumZipper.zeroGFFTestCov (QH \ (η₁ '' Set.Icc 0 (n + 1 : ℝ≥0) ∪ K)) φ φ =
      QuantumZipper.zeroGFFTestCov (D n) φ φ := fun n =>
    cov_clopen (isOpen_diff_prefix_union hc₁ hK n) sdiff_subset (hDo n) (hDV n) (hDcl n) φ
      (hφ.trans (hUD n))
  have h2 : QuantumZipper.zeroGFFTestCov (QH \ (Set.range η₁ ∪ K)) φ φ =
      QuantumZipper.zeroGFFTestCov U φ φ :=
    cov_clopen (isOpen_diff_range_union hc₁ htr hK) sdiff_subset hUo hUW hUcl φ hφ
  rw [← h2]
  exact hbase.congr h1

end IGBlueprint.Lib.N14_3Strict
