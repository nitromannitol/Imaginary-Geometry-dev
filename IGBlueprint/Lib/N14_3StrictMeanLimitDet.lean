import IGBlueprint.Lib.N14_3StrictBdryExt
import IGBlueprint.Lib.N14_3StrictChartLimit
import IGBlueprint.Lib.N14_3StrictGreenLimit
import InteractingSLE.Spec.Sec7.R6CorReflect
import InteractingSLE.Spec.Sec7.PocketCouplingMean
import InteractingSLE.Spec.Sec7.Aux57
import InteractingSLE.Spec.Sec7.LocalExtA2Cond
import InteractingSLE.Spec.Supplement.OrdFstSided
import InteractingSLE.Spec.Supplement.RLCERestart
import InteractingSLE.Spec.Sec5.CrossRestartKernelSlitBase
import InteractingSLE.Spec.Sec7.SideHeightLift
import InteractingSLE.Spec.Sec7.PocketSideInInstCharts
import InteractingSLE.Spec.Supplement.RelTransHull
import InteractingSLE.Spec.Restart.FCAux79MeanFlow
import InteractingSLE.Spec.Restart.ClockCap
import InteractingSLE.Impl.PiecewiseConstant
import InteractingSLE.Spec.Restart.FCK2BdryWord

/-!
# Node 14.3 strict route: deterministic `n → ∞` mean, lift, and covariance convergence on `U_r`

Given a single good sample path `(η₁, η₂)`, a positive time `r > 0`, a left-normalized uniformizer
`ψ_L` with pocket chart `c` (whose continuous lift vanishes at `-1`), and retained charts `d_n`
and sided boundary words `β_n` at cutoffs `(n + 1, r)`:

* `bheAt_eq_poissonIntegralH`: `bheAt κ ρL ρR vL vR z = ∫ t, poissonKernelH z t * forceBoundaryData κ ρL ρR vL vR t`
  on `ℍ`.
* `det_lift_uniform_limit`: via Schwarz reflection of `c n • gExt n → id` around `φ₀(-1)`, Aux.
  lemma 57 (`IsCanonicalDerivLog.tendsto_im_nhdsWithin_zero`) at `-1`, and IVT on connected compact
  subsets of `U_r`, proves `d_n.lift → c.2.2 + (logDerivFwd W s ∘ c.1).im` uniformly on every
  compact `K ⊆ U_r`.
* `det_word_bounded_ae`: uniform bound `|(β_n).fn y| ≤ M` off `(β_n).jumps` from `IsRetainedWord`,
  `IsUntouchedWord`, and `Car.not_forall_eq_const_Ioo`.
* `det_mean_lift_cov_limit`: combines `R6Cor.exists_inverse_reflection`, `R6Cor.phi_zero_eq_zero`,
  `N14_3StrictChartLimit.tendsto_scaled_charts`, `det_lift_uniform_limit`, `det_word_bounded_ae`,
  `N14_3StrictChartLimit.tendsto_poissonIntegralH_of_ae`, and
  `N14_3StrictGreenLimit.tendsto_zeroGFFTestCov_clopen` to prove:
  1. `∫ ((β_n).mean ∘ d_n.fwd - χ(2) d_n.lift) φ → ∫ v_∞ φ` for `tsupport φ ⊆ U_r`;
  2. `zeroGFFTestCov (activeDomain η₁ (n+1) η₂ r) φ φ → zeroGFFTestCov U_r φ φ`;
  3. pointwise chart-transport identity `v_∞ (c.2.1 w) + θ₂ χ(2) + χ(2) c.2.2 (c.2.1 w) = couplingMean 2 W s (bheAt ...) w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex Function
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N14_3Strict

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA
open QuantumZipper.CA.Kernel QuantumZipper.CA.Uniformizer
open SupercriticalConformalCovariance (IsConformalBijection)
open LQGMetric (DistOn TestOn)
open InteractingSLE.Sec7 InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.PocketCoupling

/-! ### Section 1: Poisson integral representation of `bheAt` and harmonic helpers -/

theorem isPiecewiseConstant_forceBoundaryData {nL nR : ℕ} (κ : ℝ)
    (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (vL : Fin nL → ℝ) (vR : Fin nR → ℝ) :
    IsPiecewiseConstantBoundaryData (forceBoundaryData κ ρL ρR vL vR)
      (Finset.image vL Finset.univ ∪ Finset.image vR Finset.univ ∪ {0}) := by
  intro x hx
  set S : Finset ℝ := Finset.image vL Finset.univ ∪ Finset.image vR Finset.univ ∪ {0}
  have hS : x ∉ S := hx
  have hopen : IsOpen ((S : Set ℝ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen x hS
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hsign : ∀ a ∈ S, (y < a ↔ x < a) ∧ (a ≤ y ↔ a ≤ x) := fun a ha => by
    have hax : a ≠ x := fun h => hS (h ▸ ha)
    have hdist : |y - x| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at hy
    have hda : δ ≤ |a - x| := by
      by_contra hlt
      push Not at hlt
      exact hball (show a ∈ Metric.ball x δ by rwa [Metric.mem_ball, Real.dist_eq]) ha
    rcases lt_or_gt_of_ne hax with hlt | hgt
    · rw [abs_of_neg (sub_neg.2 hlt)] at hda
      have h1 : a < y := by linarith [(abs_lt.1 hdist).1]
      exact ⟨⟨fun h => absurd h (not_lt.2 h1.le), fun h => absurd h (not_lt.2 hlt.le)⟩,
        ⟨fun _ => hlt.le, fun _ => h1.le⟩⟩
    · rw [abs_of_pos (sub_pos.2 hgt)] at hda
      have h1 : y < a := by linarith [(abs_lt.1 hdist).2]
      exact ⟨⟨fun _ => hgt, fun _ => h1⟩,
        ⟨fun h => absurd h (not_le.2 h1), fun h => absurd h (not_le.2 hgt)⟩⟩
  have h0S : (0 : ℝ) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self 0)
  have hL_eq : Finset.univ.filter (fun i => y < vL i) = Finset.univ.filter (fun i => x < vL i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hsign (vL i) (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))).1
  have hR_eq : Finset.univ.filter (fun j => vR j ≤ y) = Finset.univ.filter (fun j => vR j ≤ x) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hsign (vR j) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))).2
  simp only [forceBoundaryData, (hsign 0 h0S).1, hL_eq, hR_eq]

/-- `bheAt` equals the half-plane Poisson integral of `forceBoundaryData` on `ℍ`. -/
theorem bheAt_eq_poissonIntegralH {nL nR : ℕ} (κ : ℝ)
    (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (vL : Fin nL → ℝ) (vR : Fin nR → ℝ)
    {z : ℂ} (hz : z ∈ H) :
    LocalExt.bheAt κ ρL ρR vL vR z =
      ∫ t, poissonKernelH z t * forceBoundaryData κ ρL ρR vL vR t := by
  set J : Finset ℝ := Finset.image vL Finset.univ ∪ Finset.image vR Finset.univ ∪ {0}
  have hpc := isPiecewiseConstant_forceBoundaryData κ ρL ρR vL vR
  obtain ⟨bw, hsort, -, hfn⟩ := Restart.BoundaryWord.exists_fn_eq_strictMonoOn hpc
  have hsort' : bw.IsSorted := fun i j hij hj => hsort.monotoneOn (lt_of_le_of_lt hij hj) hj hij
  have hbw_bhe := bw.isBoundedHarmonicExtension_mean hsort'
  have hbhe := LocalExt.isBoundedHarmonicExtension_bheAt κ ρL ρR vL vR
  set S : Set ℝ := (J : Set ℝ) ∪ (bw.jumps : Set ℝ) ∪ forceJumpSet vL vR
  have hSfin : S.Finite :=
    (J.finite_toSet.union bw.jumps.finite_toSet).union (((finite_range vL).union (finite_range vR)).insert 0)
  have h1 : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR vL vR) S
      (LocalExt.bheAt κ ρL ρR vL vR) :=
    ⟨hbhe.1, hbhe.2.1, fun x hx => hbhe.2.2 x (fun h => hx (Or.inr h))⟩
  have h2 : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR vL vR) S bw.mean := by
    refine ⟨hbw_bhe.1, hbw_bhe.2.1, fun x hx => ?_⟩
    have hxJ : x ∉ J := fun h => hx (Or.inl (Or.inl h))
    have hxB : x ∉ bw.jumps := fun h => hx (Or.inl (Or.inr h))
    rw [← hfn x hxJ]
    exact hbw_bhe.2.2 x hxB
  have heq := PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension hSfin h1 h2 hz
  rw [← heq, boundaryWord_mean_eq_scaled_poisson bw hsort' one_pos hz]
  simp only [Complex.ofReal_one, one_mul, div_one]
  refine MeasureTheory.integral_congr_ae ?_
  have hnull : volume (J : Set ℝ) = 0 := J.countable_toSet.measure_zero volume
  have hae : ∀ᵐ t ∂volume, t ∉ J := by
    rw [ae_iff]; simp only [not_not]; exact hnull
  filter_upwards [hae] with t ht
  rw [hfn t ht]

theorem measurable_boundaryWord_fn (bw : Restart.BoundaryWord) : Measurable bw.fn := by
  have hidx : Measurable bw.index := by
    have heq : bw.index = fun y => ∑ i ∈ Finset.range bw.1, if bw.2.1 i < y then 1 else 0 := by
      funext y
      simp only [Restart.BoundaryWord.index, Finset.sum_boole, Nat.cast_id]
    rw [heq]
    refine Finset.measurable_sum _ fun i _ =>
      measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  exact (measurable_of_countable bw.2.2).comp hidx

theorem continuous_poissonKernelH {z : ℂ} (hz : z ∈ H) : Continuous (poissonKernelH z) := by
  unfold poissonKernelH
  refine continuous_const.div
    (continuous_const.mul ((continuous_const.sub Complex.continuous_ofReal).norm.pow 2)) fun t => ?_
  have hne : z - (t : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith [show 0 < z.im from hz]
  positivity

/-- `∫ t, poissonKernelH z t * (f t - C) = (∫ t, poissonKernelH z t * f t) - C`. -/
theorem integral_poissonKernelH_sub_const {z : ℂ} (hz : z ∈ H) {f : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable f volume) (hbd : ∀ᵐ t ∂volume, |f t| ≤ M) (C : ℝ) :
    ∫ t, poissonKernelH z t * (f t - C) = (∫ t, poissonKernelH z t * f t) - C := by
  have hint1 : Integrable (fun t => poissonKernelH z t) volume :=
    integrable_poissonKernelH hz
  have hintf : Integrable (fun t => poissonKernelH z t * f t) volume := by
    refine (hint1.const_mul (max M 0)).mono'
      ((continuous_poissonKernelH hz).measurable.aestronglyMeasurable.mul hm) ?_
    filter_upwards [hbd] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelH_nonneg hz t)]
    calc poissonKernelH z t * |f t|
        ≤ poissonKernelH z t * max M 0 :=
          mul_le_mul_of_nonneg_left (ht.trans (le_max_left _ _)) (poissonKernelH_nonneg hz t)
      _ = max M 0 * poissonKernelH z t := mul_comm _ _
  have hintC : Integrable (fun t => poissonKernelH z t * C) volume := hint1.mul_const C
  have hsub : (fun t => poissonKernelH z t * (f t - C)) =
      fun t => poissonKernelH z t * f t - poissonKernelH z t * C := by
    funext t; ring
  rw [hsub, MeasureTheory.integral_sub hintf hintC, MeasureTheory.integral_mul_const,
    integral_poissonKernelH hz, one_mul]

/-- A piecewise constant function `b` with finite `jumps` is uniformly bounded away from `jumps`. -/
private theorem exists_bound_of_isPiecewiseConstant {b : ℝ → ℝ} {jumps : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b jumps) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, x ∉ jumps → |b x| ≤ M := by
  obtain ⟨bw, -, -, hfn⟩ := Restart.BoundaryWord.exists_fn_eq_strictMonoOn hb
  have hvals : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |bw.fn y| ≤ M := by
    refine ⟨(Finset.range (bw.1 + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ (fun i => |bw.2.2 i|),
      le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i => |bw.2.2 i|) (Finset.mem_range.2 (Nat.succ_pos _))),
      fun y => Finset.le_sup' (fun i => |bw.2.2 i|) (Finset.mem_range.2 (Nat.lt_succ_of_le ?_))⟩
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range bw.1)
  obtain ⟨M, hM0, hM⟩ := hvals
  exact ⟨M, hM0, fun x hx => by rw [← hfn x hx]; exact hM x⟩

/-! ### Section 2: Uniform lift convergence (pinning `k_n = 0` via Schwarz reflection at `-1`) -/

private theorem tendstoUniformlyOn_of_compact {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ℕ → α → β} {f : α → β} {S K : Set α}
    (h : TendstoLocallyUniformlyOn F f atTop S) (hK : IsCompact K) (hKS : K ⊆ S) :
    TendstoUniformlyOn F f atTop K := by
  intro u hu
  have hcov : ∀ x ∈ K, ∃ t ∈ 𝓝[S] x, ∀ᶠ n in atTop, ∀ y ∈ t, (f y, F n y) ∈ u :=
    fun x hx => h u hu x (hKS hx)
  choose t ht_nhds ht_ev using hcov
  have hsub : ∀ x : K, ∃ o : Set α, IsOpen o ∧ x.1 ∈ o ∧ o ∩ S ⊆ t x.1 x.2 := fun x => by
    have hx := ht_nhds x.1 x.2
    rwa [mem_nhdsWithin] at hx
  choose o ho_open hx_o ho_sub using hsub
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => o x) (fun x => ho_open x)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hx_o ⟨y, hy⟩⟩)
  have hall : ∀ᶠ n in atTop, ∀ x ∈ s, ∀ y ∈ t x.1 x.2, (f y, F n y) ∈ u :=
    (Filter.eventually_all_finset s).2 fun x _ => ht_ev x.1 x.2
  filter_upwards [hall] with n hn y hyK
  obtain ⟨x, hxs, hyo⟩ := mem_iUnion₂.1 (hs hyK)
  exact hn x hxs y (ho_sub x ⟨hyo, hKS hyK⟩)

private theorem ofReal_mem_closure_H (y : ℝ) : (y : ℂ) ∈ closure H := by
  change (y : ℂ) ∈ closure QuantumZipper.H
  rw [Car.closure_H_eq_Hbar]
  exact ofReal_mem_Hbar' y

private theorem Hbar_subset_closure_H : Hbar ⊆ closure H := by
  change Hbar ⊆ closure QuantumZipper.H
  rw [Car.closure_H_eq_Hbar]

private theorem abs_lt_pi_div_two_of_cos_pos {S : Set ℂ} (hS : IsPreconnected S) {δ : ℂ → ℝ}
    (hδc : ContinuousOn δ S) (hcos : ∀ z ∈ S, 0 < Real.cos (δ z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ S) (h0 : |δ z₀| < Real.pi / 2) :
    ∀ z ∈ S, |δ z| < Real.pi / 2 := by
  intro z hz
  have hconn : IsPreconnected (δ '' S) := hS.image δ hδc
  by_contra hge
  rw [not_lt] at hge
  rcases le_or_gt (Real.pi / 2) (δ z) with hpos | hneg
  · rcases hpos.lt_or_eq with hlt | heq
    · obtain ⟨w, hwS, hweq⟩ :=
        hconn.ordConnected.out ⟨z₀, hz₀, rfl⟩ ⟨z, hz, rfl⟩ ⟨(abs_lt.1 h0).2.le, hlt.le⟩
      have := hcos w hwS; rw [hweq, Real.cos_pi_div_two] at this; exact lt_irrefl 0 this
    · have := hcos z hz; rw [← heq, Real.cos_pi_div_two] at this; exact lt_irrefl 0 this
  · have hle : δ z ≤ -(Real.pi / 2) := by
      rcases le_or_gt 0 (δ z) with h | h
      · rw [abs_of_nonneg h] at hge; linarith
      · rw [abs_of_neg h] at hge; linarith
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨w, hwS, hweq⟩ :=
        hconn.ordConnected.out ⟨z, hz, rfl⟩ ⟨z₀, hz₀, rfl⟩ ⟨hlt.le, (abs_lt.1 h0).1.le⟩
      have := hcos w hwS; rw [hweq, Real.cos_neg, Real.cos_pi_div_two] at this; exact lt_irrefl 0 this
    · have := hcos z hz; rw [heq, Real.cos_neg, Real.cos_pi_div_two] at this; exact lt_irrefl 0 this

private theorem eq_arg_of_exp_I_mul_eq {u : ℂ} (hu : u ≠ 0) {δ : ℝ} (hδ : |δ| < Real.pi / 2)
    (he : Complex.exp (I * (δ : ℂ)) = u / (‖u‖ : ℂ)) : δ = Complex.arg u := by
  have h2 : Complex.exp ((δ : ℂ) * I) = u / (‖u‖ : ℂ) := by rw [mul_comm]; exact he
  have harg : Complex.arg (Complex.exp ((δ : ℂ) * I)) = δ := by
    rw [Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [(abs_lt.1 hδ).1, Real.pi_pos],
      by linarith [(abs_lt.1 hδ).2, Real.pi_pos]⟩
  rw [← harg, h2, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.arg_mul_real (inv_pos.2 (norm_pos_iff.2 hu)) u]

/-- **Uniform convergence of the lifts `L n → L₀`** on every compact `K ⊆ U` from
scaled derivative convergence `c n • deriv φ n → deriv φ₀` locally uniformly on `U`, Schwarz
reflection convergence `c n • gExt n → id` on a ball around `w₀' ∈ ℝ`, and vanishing of
`L n (ψ₀ w) - L₀ (ψ₀ w) → 0` as `w → w₀'` in `ℍ`. -/
theorem det_lift_uniform_limit
    {U : Set ℂ} (hUo : IsOpen U)
    {φ : ℕ → ℂ → ℂ} {φ₀ ψ₀ : ℂ → ℂ}
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) U)
    (hφ₀ : IsConformalBijection φ₀ U H)
    (hψ₀ : BijOn ψ₀ H U ∧ ∀ w ∈ H, φ₀ (ψ₀ w) = w)
    {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hderiv_lim : TendstoLocallyUniformlyOn (fun n z => ((c n : ℝ) : ℂ) * deriv (φ n) z)
      (deriv φ₀) atTop U)
    {L : ℕ → ℂ → ℝ} {L₀ : ℂ → ℝ}
    (hLc : ∀ n, ContinuousOn (L n) U) (hL₀c : ContinuousOn L₀ U)
    (hL_eq : ∀ n, ∀ z ∈ U, deriv (φ n) z = (‖deriv (φ n) z‖ : ℂ) * Complex.exp (I * (L n z : ℂ)))
    (hL₀_eq : ∀ z ∈ U, deriv φ₀ z = (‖deriv φ₀ z‖ : ℂ) * Complex.exp (I * (L₀ z : ℂ)))
    {R : ℝ} (hR : 0 < R)
    {gExt : ℕ → ℂ → ℂ}
    (hgExt_ev : ∀ᶠ n in atTop,
      ContinuousOn (gExt n) (Hbar ∩ ball (0 : ℂ) R) ∧
      EqOn (gExt n) (φ n ∘ ψ₀) (H ∩ ball (0 : ℂ) R) ∧
      (∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (gExt n z).im = 0))
    (hgExt_lim : TendstoLocallyUniformlyOn (fun n z => ((c n : ℝ) : ℂ) * gExt n z)
      id atTop (Hbar ∩ ball (0 : ℂ) R))
    {w₀' : ℝ} (hw₀' : |w₀'| < R)
    (hL_zero : ∀ n, Tendsto (fun w => L n (ψ₀ w) - L₀ (ψ₀ w)) (𝓝[H] (w₀' : ℂ)) (𝓝 0)) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ U → TendstoUniformlyOn L L₀ atTop K := by
  have hψ₀_conf : IsConformalBijection ψ₀ H U := by
    have hinv := isConformalBijection_invFunOn hUo hφ₀
    have heq : EqOn ψ₀ (invFunOn φ₀ U) H := fun w hw =>
      hφ₀.2.injOn (hψ₀.1.mapsTo hw) (hinv.2.mapsTo hw)
        ((hψ₀.2 w hw).trans (hφ₀.2.invOn_invFunOn.2 hw).symm)
    exact ⟨hinv.1.congr heq, hψ₀.1⟩
  have hψ₀_left : ∀ z ∈ U, ψ₀ (φ₀ z) = z := fun z hz => by
    obtain ⟨w, hw, hwe⟩ := hψ₀.1.surjOn hz
    rw [← hwe, hψ₀.2 w hw]
  have hdφ₀_ne : ∀ z ∈ U, deriv φ₀ z ≠ 0 := fun z hz =>
    Koebe.deriv_ne_zero_of_injOn hUo hφ₀.1 hφ₀.2.injOn hz
  set Hn : ℕ → ℂ → ℂ := fun n => schwarzReflect (fun z => ((c n : ℝ) : ℂ) * gExt n z) with hHn_def
  have hHn_ev : ∀ᶠ n in atTop, DifferentiableOn ℂ (Hn n) (ball (0 : ℂ) R) ∧
      EqOn (Hn n) (fun w => ((c n : ℝ) : ℂ) * φ n (ψ₀ w)) (H ∩ ball (0 : ℂ) R) := by
    filter_upwards [hgExt_ev] with n ⟨hgc, hgeq, hgr⟩
    have hdiff_H : DifferentiableOn ℂ (fun z => ((c n : ℝ) : ℂ) * gExt n z) (H ∩ ball (0 : ℂ) R) := by
      have h1 : DifferentiableOn ℂ (fun w => ((c n : ℝ) : ℂ) * φ n (ψ₀ w)) (H ∩ ball (0 : ℂ) R) := by
        intro w hw
        have hd_φ : DifferentiableAt ℂ (φ n) (ψ₀ w) :=
          (hφd n).differentiableAt (hUo.mem_nhds (hψ₀.1.mapsTo hw.1))
        exact ((differentiableAt_const _).mul (hd_φ.comp w
          (hψ₀_conf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw.1)))).differentiableWithinAt
      exact h1.congr fun w hw => by simp only [hgeq hw, Function.comp_apply]
    have hcont_Hbar : ContinuousOn (fun z => ((c n : ℝ) : ℂ) * gExt n z) (Hbar ∩ ball (0 : ℂ) R) :=
      continuousOn_const.mul hgc
    have hreal : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (((c n : ℝ) : ℂ) * gExt n z).im = 0 := fun z hz h0 => by
      simp [hgr z hz h0]
    obtain ⟨G, hGd, hGeq, hGconj⟩ := exists_reflection_extension (x := 0) (r := R)
      (show DifferentiableOn ℂ _ (QuantumZipper.H ∩ ball ((0 : ℝ) : ℂ) R) by
        rw [Complex.ofReal_zero]; exact hdiff_H)
      (show ContinuousOn _ (Hbar ∩ ball ((0 : ℝ) : ℂ) R) by
        rw [Complex.ofReal_zero]; exact hcont_Hbar)
      (show ∀ z ∈ ball ((0 : ℝ) : ℂ) R, z.im = 0 → _ by
        rw [Complex.ofReal_zero]; exact hreal)
    have hGHn : EqOn G (Hn n) (ball (0 : ℂ) R) := fun z hz => by
      by_cases him : 0 ≤ z.im
      · have h1 := hGeq ⟨him, by simpa [Complex.ofReal_zero] using hz⟩
        simpa [Hn, schwarzReflect, him] using h1
      · have hconj_mem : conj z ∈ ball (0 : ℂ) R := by
          simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hz
        have hconj_im : 0 ≤ (conj z).im := by rw [conj_im]; linarith
        have h1 := hGeq ⟨hconj_im, by simpa [Complex.ofReal_zero] using hconj_mem⟩
        have h2 := congrArg conj (hGconj z (by simpa [Complex.ofReal_zero] using hz))
        rw [Complex.conj_conj] at h2
        rw [← h2, h1]
        simp [Hn, schwarzReflect, him]
    refine ⟨(by simpa [Complex.ofReal_zero] using hGd : DifferentiableOn ℂ G (ball (0 : ℂ) R)).congr
      fun z hz => (hGHn hz).symm, fun w hw => ?_⟩
    simp only [Hn, schwarzReflect, le_of_lt (show (0 : ℝ) < w.im from hw.1), ↓reduceIte, hgeq hw,
      Function.comp_apply]
  have hHn_lim : TendstoLocallyUniformlyOn Hn id atTop (ball (0 : ℂ) R) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKB hKc
    have hKpos : IsCompact (K ∩ Hbar) := hKc.inter_right QuantumZipper.isClosed_Hbar
    have hKneg : IsCompact ((starRingEnd ℂ) '' (K ∩ {z : ℂ | z.im ≤ 0})) :=
      (hKc.inter_right (isClosed_le Complex.continuous_im continuous_const)).image continuous_conj
    have hKpos_sub : K ∩ Hbar ⊆ Hbar ∩ ball (0 : ℂ) R := fun z hz => ⟨hz.2, hKB hz.1⟩
    have hKneg_sub : (starRingEnd ℂ) '' (K ∩ {z : ℂ | z.im ≤ 0}) ⊆ Hbar ∩ ball (0 : ℂ) R := by
      rintro _ ⟨z, ⟨hzK, hzim⟩, rfl⟩
      refine ⟨show (0 : ℝ) ≤ (conj z).im by rw [Complex.conj_im]; linarith [show z.im ≤ 0 from hzim], ?_⟩
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hKB hzK
    have hu1 := tendstoUniformlyOn_of_compact hgExt_lim hKpos hKpos_sub
    have hu2 := tendstoUniformlyOn_of_compact hgExt_lim hKneg hKneg_sub
    rw [Metric.tendstoUniformlyOn_iff] at hu1 hu2 ⊢
    intro ε hε
    filter_upwards [hu1 ε hε, hu2 ε hε] with n h1 h2 z hzK
    by_cases him : 0 ≤ z.im
    · have := h1 z ⟨hzK, him⟩
      simpa [Hn, schwarzReflect, him] using this
    · have hle : z.im ≤ 0 := le_of_not_ge him
      have := h2 (conj z) ⟨z, ⟨hzK, hle⟩, rfl⟩
      have heq : dist (id z) (Hn n z) = dist (id (conj z)) (((c n : ℝ) : ℂ) * gExt n (conj z)) := by
        simp only [Hn, schwarzReflect, him, ↓reduceIte, id_eq, dist_eq_norm]
        have : z - conj (((c n : ℝ) : ℂ) * gExt n (conj z)) =
            conj (conj z - ((c n : ℝ) : ℂ) * gExt n (conj z)) := by simp [map_sub]
        rw [this, Complex.norm_conj]
      rw [heq]; exact this
  have hHn_deriv_lim : TendstoLocallyUniformlyOn (fun n => deriv (Hn n)) (fun _ => (1 : ℂ)) atTop
      (ball (0 : ℂ) R) := by
    have h1 := hHn_lim.deriv (hHn_ev.mono fun n hn => hn.1) isOpen_ball
    exact h1.congr_right fun z _ => by simp
  set δ : ℝ := (R - |w₀'|) / 2 with hδ_def
  have hδ : 0 < δ := by linarith [hδ_def]
  have hcb_sub : closedBall (w₀' : ℂ) δ ⊆ ball (0 : ℂ) R := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 : ‖z‖ ≤ ‖z - (w₀' : ℂ)‖ + ‖(w₀' : ℂ)‖ := by
      calc ‖z‖ = ‖(z - (w₀' : ℂ)) + (w₀' : ℂ)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [hδ_def]
  have hHn_unif := tendstoUniformlyOn_of_compact hHn_deriv_lim (isCompact_closedBall _ _) hcb_sub
  have hexp_Hn : ∀ᶠ n in atTop, ∀ w ∈ H ∩ ball (w₀' : ℂ) δ,
      deriv (Hn n) w = (‖deriv (Hn n) w‖ : ℂ) * Complex.exp (I * ((L n (ψ₀ w) - L₀ (ψ₀ w) : ℝ) : ℂ)) ∧
      deriv (Hn n) w ≠ 0 ∧ 0 < (deriv (Hn n) w).re := by
    filter_upwards [hHn_ev, (Metric.tendstoUniformlyOn_iff.1 hHn_unif) (1 / 2) (by norm_num)] with n ⟨_, hHeq⟩ h12
    intro w hw
    have hwB : w ∈ ball (0 : ℂ) R := hcb_sub (ball_subset_closedBall hw.2)
    have hnear : ‖deriv (Hn n) w - 1‖ < 1 / 2 := by
      have := h12 w (ball_subset_closedBall hw.2)
      rwa [dist_eq_norm, norm_sub_rev] at this
    have hre_pos : 0 < (deriv (Hn n) w).re := by
      have := Complex.abs_re_le_norm (deriv (Hn n) w - 1)
      simp only [sub_re, one_re] at this
      linarith [(abs_lt.1 (lt_of_le_of_lt this hnear)).1]
    have hne : deriv (Hn n) w ≠ 0 := fun h => by rw [h, zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    have hopen : IsOpen (H ∩ ball (0 : ℂ) R) := QuantumZipper.isOpen_H.inter isOpen_ball
    have hev : Hn n =ᶠ[𝓝 w] fun y => ((c n : ℝ) : ℂ) * φ n (ψ₀ y) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hw.1, hwB⟩) fun y hy => hHeq hy
    have hch1 : deriv (Hn n) w = ((c n : ℝ) : ℂ) * (deriv (φ n) (ψ₀ w) * deriv ψ₀ w) := by
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt ψ₀ (deriv ψ₀ w) w :=
        (hψ₀_conf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw.1)).hasDerivAt
      have hd2 : HasDerivAt (φ n) (deriv (φ n) (ψ₀ w)) (ψ₀ w) :=
        ((hφd n).differentiableAt (hUo.mem_nhds (hψ₀.1.mapsTo hw.1))).hasDerivAt
      exact ((hd2.comp w hd1).const_mul ((c n : ℝ) : ℂ)).deriv
    have hinv_ch : deriv φ₀ (ψ₀ w) * deriv ψ₀ w = 1 := by
      have hd1 : HasDerivAt ψ₀ (deriv ψ₀ w) w :=
        (hψ₀_conf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw.1)).hasDerivAt
      have hd2 : HasDerivAt φ₀ (deriv φ₀ (ψ₀ w)) (ψ₀ w) :=
        (hφ₀.1.differentiableAt (hUo.mem_nhds (hψ₀.1.mapsTo hw.1))).hasDerivAt
      have hcomp : HasDerivAt (fun y => φ₀ (ψ₀ y)) (deriv φ₀ (ψ₀ w) * deriv ψ₀ w) w := hd2.comp w hd1
      have hid : HasDerivAt (fun y => φ₀ (ψ₀ y)) 1 w :=
        (hasDerivAt_id w).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
          (QuantumZipper.isOpen_H.mem_nhds hw.1) fun y hy => hψ₀.2 y hy)
      exact hcomp.unique hid
    have hψwU : ψ₀ w ∈ U := hψ₀.1.mapsTo hw.1
    have hdψ₀_eq : deriv ψ₀ w = (‖deriv ψ₀ w‖ : ℂ) * Complex.exp (-(I * (L₀ (ψ₀ w) : ℂ))) := by
      have h1 := hL₀_eq (ψ₀ w) hψwU
      have hnorm : ‖deriv φ₀ (ψ₀ w)‖ * ‖deriv ψ₀ w‖ = 1 := by
        rw [← norm_mul, hinv_ch, norm_one]
      have hinv : deriv ψ₀ w = (deriv φ₀ (ψ₀ w))⁻¹ := eq_inv_of_mul_eq_one_right hinv_ch
      have hnorm_inv : ‖deriv ψ₀ w‖ = ‖deriv φ₀ (ψ₀ w)‖⁻¹ := eq_inv_of_mul_eq_one_right hnorm
      calc deriv ψ₀ w = (deriv φ₀ (ψ₀ w))⁻¹ := hinv
        _ = ((‖deriv φ₀ (ψ₀ w)‖ : ℂ) * Complex.exp (I * (L₀ (ψ₀ w) : ℂ)))⁻¹ := congrArg Inv.inv h1
        _ = ((‖deriv φ₀ (ψ₀ w)‖⁻¹ : ℝ) : ℂ) * Complex.exp (-(I * (L₀ (ψ₀ w) : ℂ))) := by
              rw [mul_inv, Complex.exp_neg, Complex.ofReal_inv]
        _ = (‖deriv ψ₀ w‖ : ℂ) * Complex.exp (-(I * (L₀ (ψ₀ w) : ℂ))) := by rw [← hnorm_inv]
    have hmul : deriv (Hn n) w =
        (((c n : ℝ) * ‖deriv (φ n) (ψ₀ w)‖ * ‖deriv ψ₀ w‖ : ℝ) : ℂ) *
          Complex.exp (I * ((L n (ψ₀ w) - L₀ (ψ₀ w) : ℝ) : ℂ)) := by
      calc deriv (Hn n) w = ((c n : ℝ) : ℂ) * (deriv (φ n) (ψ₀ w) * deriv ψ₀ w) := hch1
        _ = ((c n : ℝ) : ℂ) * (((‖deriv (φ n) (ψ₀ w)‖ : ℂ) * Complex.exp (I * (L n (ψ₀ w) : ℂ))) *
              ((‖deriv ψ₀ w‖ : ℂ) * Complex.exp (-(I * (L₀ (ψ₀ w) : ℂ))))) := by
              congr 1; exact congrArg₂ (· * ·) (hL_eq n (ψ₀ w) hψwU) hdψ₀_eq
        _ = (((c n : ℝ) * ‖deriv (φ n) (ψ₀ w)‖ * ‖deriv ψ₀ w‖ : ℝ) : ℂ) *
              Complex.exp (I * ((L n (ψ₀ w) - L₀ (ψ₀ w) : ℝ) : ℂ)) := by
              push_cast; rw [mul_sub, Complex.exp_sub, Complex.exp_neg, div_eq_mul_inv]; ring
    have hnorm_eq : ‖deriv (Hn n) w‖ = c n * ‖deriv (φ n) (ψ₀ w)‖ * ‖deriv ψ₀ w‖ := by
      rw [hmul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hc_pos n).le (norm_nonneg _)) (norm_nonneg _)),
        show I * ((L n (ψ₀ w) - L₀ (ψ₀ w) : ℝ) : ℂ) = ((L n (ψ₀ w) - L₀ (ψ₀ w) : ℝ) : ℂ) * I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨by rw [hnorm_eq]; exact hmul, hne, hre_pos⟩
  set w₁ : ℂ := (w₀' : ℂ) + ((δ / 2 : ℝ) : ℂ) * I
  have hw₁_mem : w₁ ∈ H ∩ ball (w₀' : ℂ) δ :=
    ⟨by show 0 < w₁.im; simp [w₁, half_pos hδ], by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [w₁, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ⟩
  have hS_conn : IsPreconnected (H ∩ ball (w₀' : ℂ) δ) :=
    ((convex_halfSpace_gt Complex.imLm.isLinear 0 : Convex ℝ H).inter (convex_ball _ _)).isPreconnected
  have h_w₁_lim : Tendsto (fun n => L n (ψ₀ w₁) - L₀ (ψ₀ w₁)) atTop (𝓝 0) := by
    have harg_lim : Tendsto (fun n => Complex.arg (deriv (Hn n) w₁)) atTop (𝓝 0) := by
      have hlim1 : Tendsto (fun n => deriv (Hn n) w₁) atTop (𝓝 (1 : ℂ)) :=
        hHn_unif.tendsto_at (ball_subset_closedBall hw₁_mem.2)
      have harg1 : Complex.arg (1 : ℂ) = 0 := Complex.arg_one
      rw [← harg1]
      exact (Complex.continuousAt_arg (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))).tendsto.comp hlim1
    refine harg_lim.congr' ?_
    filter_upwards [hexp_Hn] with n hn
    have hcos : ∀ w ∈ H ∩ ball (w₀' : ℂ) δ, 0 < Real.cos (L n (ψ₀ w) - L₀ (ψ₀ w)) := fun w hw => by
      obtain ⟨heq, hne, hre⟩ := hn w hw
      have hre2 := congrArg Complex.re heq
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        show I * ((L n (ψ₀ w) - L₀ (ψ₀ w) : ℝ) : ℂ) = ((L n (ψ₀ w) - L₀ (ψ₀ w) : ℝ) : ℂ) * I by ring,
        Complex.exp_ofReal_mul_I_re] at hre2
      have hnp : 0 < ‖deriv (Hn n) w‖ := norm_pos_iff.2 hne
      nlinarith
    have hcl : (w₀' : ℂ) ∈ closure H := ofReal_mem_closure_H w₀'
    have : (𝓝[H] (w₀' : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hev_near : ∀ᶠ w in 𝓝[H] (w₀' : ℂ),
        w ∈ H ∩ ball (w₀' : ℂ) δ ∧ |L n (ψ₀ w) - L₀ (ψ₀ w)| < Real.pi / 2 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (w₀' : ℂ) hδ),
        (Metric.tendsto_nhds.1 (hL_zero n)) (Real.pi / 2) (half_pos Real.pi_pos)] with w hwH hwB hlt
      exact ⟨⟨hwH, hwB⟩, by simpa [Real.dist_eq] using hlt⟩
    obtain ⟨w_near, hw_near_mem, hw_near_lt⟩ := hev_near.exists
    have hδc : ContinuousOn (fun w => L n (ψ₀ w) - L₀ (ψ₀ w)) (H ∩ ball (w₀' : ℂ) δ) :=
      ((hLc n).sub hL₀c).comp (hψ₀_conf.1.continuousOn.mono inter_subset_left) fun w hw => hψ₀.1.mapsTo hw.1
    have hlt_w₁ := abs_lt_pi_div_two_of_cos_pos hS_conn hδc hcos hw_near_mem hw_near_lt w₁ hw₁_mem
    obtain ⟨heq1, hne1, -⟩ := hn w₁ hw₁_mem
    have hdiv1 : Complex.exp (I * ((L n (ψ₀ w₁) - L₀ (ψ₀ w₁) : ℝ) : ℂ)) =
        deriv (Hn n) w₁ / (‖deriv (Hn n) w₁‖ : ℂ) := by
      conv_rhs => lhs; rw [heq1]
      exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne1))).symm
    exact (eq_arg_of_exp_I_mul_eq hne1 hlt_w₁ hdiv1).symm
  intro K hKc hKU
  set z₁ : ℂ := ψ₀ w₁
  have hz₁U : z₁ ∈ U := hψ₀.1.mapsTo hw₁_mem.1
  have hφK_comp : IsCompact (φ₀ '' (insert z₁ K)) :=
    (hKc.insert z₁).image_of_continuousOn (hφ₀.1.continuousOn.mono (insert_subset hz₁U hKU))
  have hφK_ne : (φ₀ '' (insert z₁ K)).Nonempty := ⟨φ₀ z₁, mem_image_of_mem _ (mem_insert _ _)⟩
  have him_cont : ContinuousOn Complex.im (φ₀ '' (insert z₁ K)) := Complex.continuous_im.continuousOn
  have hre_cont : ContinuousOn Complex.re (φ₀ '' (insert z₁ K)) := Complex.continuous_re.continuousOn
  obtain ⟨pmin, hpmin, hmin⟩ := hφK_comp.exists_isMinOn hφK_ne him_cont
  obtain ⟨pmax, hpmax, hmax⟩ := hφK_comp.exists_isMaxOn hφK_ne him_cont
  obtain ⟨rmin, hrmin, hrmin_le⟩ := hφK_comp.exists_isMinOn hφK_ne hre_cont
  obtain ⟨rmax, hrmax, hrmax_ge⟩ := hφK_comp.exists_isMaxOn hφK_ne hre_cont
  have hpmin_pos : 0 < pmin.im := by
    obtain ⟨z, hz, rfl⟩ := hpmin
    exact hφ₀.2.mapsTo (insert_subset hz₁U hKU hz)
  set B : Set ℂ := ({w : ℂ | rmin.re ≤ w.re} ∩ {w : ℂ | w.re ≤ rmax.re}) ∩
    ({w : ℂ | pmin.im ≤ w.im} ∩ {w : ℂ | w.im ≤ pmax.im})
  have hB_sub_H : B ⊆ H := fun w hw => lt_of_lt_of_le hpmin_pos hw.2.1
  have hB_conv : Convex ℝ B :=
    ((convex_halfSpace_ge Complex.reLm.isLinear _).inter
      (convex_halfSpace_le Complex.reLm.isLinear _)).inter
      ((convex_halfSpace_ge Complex.imLm.isLinear _).inter
        (convex_halfSpace_le Complex.imLm.isLinear _))
  have hB_comp : IsCompact B := by
    have hclosed : IsClosed B :=
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const)).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
    have hbdd : Bornology.IsBounded B := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨max |rmin.re| |rmax.re| + max |pmin.im| |pmax.im|, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      have hre_bd : |w.re| ≤ max |rmin.re| |rmax.re| :=
        abs_le.2 ⟨by linarith [neg_abs_le rmin.re, le_max_left |rmin.re| |rmax.re|, show rmin.re ≤ w.re from hw.1.1],
                  by linarith [le_abs_self rmax.re, le_max_right |rmin.re| |rmax.re|, show w.re ≤ rmax.re from hw.1.2]⟩
      have him_bd : |w.im| ≤ max |pmin.im| |pmax.im| :=
        abs_le.2 ⟨by linarith [neg_abs_le pmin.im, le_max_left |pmin.im| |pmax.im|, show pmin.im ≤ w.im from hw.2.1],
                  by linarith [le_abs_self pmax.im, le_max_right |pmin.im| |pmax.im|, show w.im ≤ pmax.im from hw.2.2]⟩
      linarith
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  set K' : Set ℂ := ψ₀ '' B
  have hK'_comp : IsCompact K' := hB_comp.image_of_continuousOn (hψ₀_conf.1.continuousOn.mono hB_sub_H)
  have hK'_conn : IsPreconnected K' :=
    hB_conv.isPreconnected.image ψ₀ (hψ₀_conf.1.continuousOn.mono hB_sub_H)
  have hK'_sub_U : K' ⊆ U := by rintro _ ⟨w, hw, rfl⟩; exact hψ₀.1.mapsTo (hB_sub_H hw)
  have hsub_K' : insert z₁ K ⊆ K' := fun z hz => by
    have hφz : φ₀ z ∈ φ₀ '' (insert z₁ K) := mem_image_of_mem _ hz
    exact ⟨φ₀ z, ⟨⟨hrmin_le hφz, hrmax_ge hφz⟩, ⟨hmin hφz, hmax hφz⟩⟩,
      hψ₀_left z (insert_subset hz₁U hKU hz)⟩
  have hz₁K' : z₁ ∈ K' := hsub_K' (mem_insert _ _)
  have hKK' : K ⊆ K' := (subset_insert z₁ K).trans hsub_K'
  have hdu := tendstoUniformlyOn_of_compact hderiv_lim hK'_comp hK'_sub_U
  have hdφ₀_cont : ContinuousOn (fun z => ‖deriv φ₀ z‖) K' :=
    continuous_norm.comp_continuousOn ((hφ₀.1.deriv hUo).continuousOn.mono hK'_sub_U)
  obtain ⟨zmin, hzmin, hzm⟩ := hK'_comp.exists_isMinOn ⟨z₁, hz₁K'⟩ hdφ₀_cont
  have hm_pos : 0 < ‖deriv φ₀ zmin‖ := norm_pos_iff.2 (hdφ₀_ne zmin (hK'_sub_U hzmin))
  set m : ℝ := ‖deriv φ₀ zmin‖
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη_pos, hη_arg⟩ := Metric.continuousAt_iff.1
    (Complex.continuousAt_arg (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))) ε hε
  set ρ : ℝ := min (1 / 2) η
  have hρ_pos : 0 < ρ := lt_min (by norm_num) hη_pos
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hdu) (m * ρ) (mul_pos hm_pos hρ_pos),
    (Metric.tendsto_nhds.1 h_w₁_lim) (Real.pi / 2) (half_pos Real.pi_pos)] with n hdu_n hw₁_n
  have hq_near : ∀ z ∈ K', ‖((c n : ℝ) : ℂ) * deriv (φ n) z / deriv φ₀ z - 1‖ < ρ := fun z hz => by
    have hnz : m ≤ ‖deriv φ₀ z‖ := hzm hz
    have hne : deriv φ₀ z ≠ 0 := hdφ₀_ne z (hK'_sub_U hz)
    have hsub : ((c n : ℝ) : ℂ) * deriv (φ n) z / deriv φ₀ z - 1 =
        (((c n : ℝ) : ℂ) * deriv (φ n) z - deriv φ₀ z) / deriv φ₀ z := by
      field_simp [hne]
    rw [hsub, norm_div]
    have hd1 : ‖((c n : ℝ) : ℂ) * deriv (φ n) z - deriv φ₀ z‖ < m * ρ := by
      have := hdu_n z hz; rwa [dist_eq_norm, norm_sub_rev] at this
    calc ‖((c n : ℝ) : ℂ) * deriv (φ n) z - deriv φ₀ z‖ / ‖deriv φ₀ z‖
        < (m * ρ) / ‖deriv φ₀ z‖ := div_lt_div_of_pos_right hd1 (norm_pos_iff.2 hne)
      _ ≤ (m * ρ) / m := div_le_div_of_nonneg_left (mul_pos hm_pos hρ_pos).le hm_pos hnz
      _ = ρ := mul_div_cancel_left₀ ρ hm_pos.ne'
  have hq_exp : ∀ z ∈ K',
      let q := ((c n : ℝ) : ℂ) * deriv (φ n) z / deriv φ₀ z
      q = (‖q‖ : ℂ) * Complex.exp (I * ((L n z - L₀ z : ℝ) : ℂ)) ∧ q ≠ 0 ∧ 0 < q.re := fun z hz => by
    intro q
    have hnear := (hq_near z hz).trans_le (min_le_left _ _)
    have hre : 0 < q.re := by
      have := Complex.abs_re_le_norm (q - 1)
      simp only [sub_re, one_re] at this
      linarith [(abs_lt.1 (lt_of_le_of_lt this hnear)).1]
    have hne : q ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hzU := hK'_sub_U hz
    have hne0 := hdφ₀_ne z hzU
    have hmul : q = (((c n * ‖deriv (φ n) z‖ / ‖deriv φ₀ z‖ : ℝ) : ℂ)) *
        Complex.exp (I * ((L n z - L₀ z : ℝ) : ℂ)) := by
      have h1 : (‖deriv φ₀ z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne0)
      have h2 : Complex.exp (I * (L₀ z : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      calc q = ((c n : ℝ) : ℂ) * ((‖deriv (φ n) z‖ : ℂ) * Complex.exp (I * (L n z : ℂ))) /
            ((‖deriv φ₀ z‖ : ℂ) * Complex.exp (I * (L₀ z : ℂ))) := by
            simp only [q]
            congr 1
            · congr 1; exact hL_eq n z hzU
            · exact hL₀_eq z hzU
        _ = (((c n * ‖deriv (φ n) z‖ / ‖deriv φ₀ z‖ : ℝ) : ℂ)) *
            Complex.exp (I * ((L n z - L₀ z : ℝ) : ℂ)) := by
            push_cast; rw [mul_sub, Complex.exp_sub]; field_simp [h1, h2]
    have hnorm : ‖q‖ = c n * ‖deriv (φ n) z‖ / ‖deriv φ₀ z‖ := by
      rw [hmul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (mul_nonneg (hc_pos n).le (norm_nonneg _)) (norm_nonneg _)),
        show I * ((L n z - L₀ z : ℝ) : ℂ) = ((L n z - L₀ z : ℝ) : ℂ) * I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨by rw [hnorm]; exact hmul, hne, hre⟩
  have hcos : ∀ z ∈ K', 0 < Real.cos (L n z - L₀ z) := fun z hz => by
    obtain ⟨heq, hne, hre⟩ := hq_exp z hz
    have hre2 := congrArg Complex.re heq
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      show I * ((L n z - L₀ z : ℝ) : ℂ) = ((L n z - L₀ z : ℝ) : ℂ) * I by ring,
      Complex.exp_ofReal_mul_I_re] at hre2
    have hnp : 0 < ‖((c n : ℝ) : ℂ) * deriv (φ n) z / deriv φ₀ z‖ := norm_pos_iff.2 hne
    nlinarith
  have hlt_K' := abs_lt_pi_div_two_of_cos_pos hK'_conn (((hLc n).sub hL₀c).mono hK'_sub_U)
    hcos hz₁K' (by simpa [Real.dist_eq, z₁] using hw₁_n)
  intro z hzK
  have hz := hKK' hzK
  obtain ⟨heq, hne, -⟩ := hq_exp z hz
  have hdiv : Complex.exp (I * ((L n z - L₀ z : ℝ) : ℂ)) =
      (((c n : ℝ) : ℂ) * deriv (φ n) z / deriv φ₀ z) /
        (‖((c n : ℝ) : ℂ) * deriv (φ n) z / deriv φ₀ z‖ : ℂ) := by
    conv_rhs => lhs; rw [heq]
    exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne))).symm
  have harg := eq_arg_of_exp_I_mul_eq hne (hlt_K' z hz) hdiv
  have hdist : dist (((c n : ℝ) : ℂ) * deriv (φ n) z / deriv φ₀ z) 1 < η := by
    rw [dist_eq_norm]; exact (hq_near z hz).trans_le (min_le_right _ _)
  have ha := hη_arg hdist
  rw [Complex.arg_one, Real.dist_eq, sub_zero, ← harg] at ha
  rwa [Real.dist_eq, abs_sub_comm]

/-! ### Section 3: Uniform bound on the retained boundary word -/

/-- A sorted `BoundaryWord` satisfying `IsRetainedWord` and `IsUntouchedWord` relative to a
retained-chart inverse map `ψ` (`IsRetChart`) is uniformly bounded away from its jumps. -/
theorem det_word_bounded_ae
    {b : ℝ → ℝ} {jumps : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b jumps)
    {θ₁ θ₂ : ℝ} {η₁ η₂ : ℝ≥0 → ℂ} {u r : ℝ≥0} {φ ψ : ℂ → ℂ} {lift : ℂ → ℝ} {bw : Restart.BoundaryWord}
    (hsort : bw.IsSorted)
    (hc₁ : Continuous η₁) (hc₂ : Continuous η₂)
    (hC : Supp7.IsRetChart η₁ u η₂ r φ ψ lift)
    (hret : Supp7.IsRetainedWord 2 θ₁ θ₂ η₁ u η₂ r ψ bw)
    (hunt : RLC.IsUntouchedWord b jumps (η₁ '' Icc 0 u ∪ η₂ '' Icc 0 r) ψ bw)
    (hη_H : (∀ t : ℝ≥0, 0 < t → η₁ t ∈ H) ∧ (∀ t : ℝ≥0, 0 < t → η₂ t ∈ H))
    (hη_0 : η₁ 0 = 0 ∧ η₂ 0 = 0)
    (hdisj : ∀ s t : ℝ≥0, 0 < s → 0 < t → η₁ s ≠ η₂ t) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ y : ℝ, y ∉ bw.jumps → |bw.fn y| ≤ M) ∧
      M = (let Mb := (exists_bound_of_isPiecewiseConstant hb).choose;
        max Mb (max (|-sleLambda 2 - θ₁ * chiC 2|)
          (max (|sleLambda 2 - θ₁ * chiC 2|)
            (max (|-sleLambda 2 - θ₂ * chiC 2|) (|sleLambda 2 - θ₂ * chiC 2|))))) := by
  have h0₂ : (η₂ 0).im = 0 := by rw [hη_0.2]; simp
  have hψd : DifferentiableOn ℂ ψ H := hC.differentiableOn_inv
  have hψi : InjOn ψ H := (hC.bijOn h0₂).injOn
  have hψc : ContinuousOn ψ Hbar := hC.continuousOn_inv
  have hψ_cl : ∀ y : ℝ, ψ (y : ℂ) ∈ closure (activeDomain η₁ u η₂ r) := fun y => by
    have hcl : (y : ℂ) ∈ closure H := ofReal_mem_closure_H y
    have : (𝓝[H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hlim : Tendsto ψ (𝓝[H] (y : ℂ)) (𝓝 (ψ (y : ℂ))) :=
      ((hψc (y : ℂ) (ofReal_mem_Hbar' y)).mono QuantumZipper.H_subset_Hbar).tendsto
    exact isClosed_closure.mem_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun w hw => subset_closure ((hC.bijOn h0₂).mapsTo hw))
  have hψHbar : ∀ y : ℝ, 0 ≤ (ψ (y : ℂ)).im := fun y =>
    closure_subset_Hbar (fun _ hw => hw.1.1) (hψ_cl y)
  have hψ_mem_union : ∀ y : ℝ, ψ (y : ℂ) ∈ H → ψ (y : ℂ) ∈ η₁ '' Icc 0 u ∪ η₂ '' Icc 0 r := by
    intro y hyH
    by_contra hnot
    have hK_comp : IsCompact (Restart.prefixSet η₁ u η₂ r) :=
      (isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)
    obtain ⟨R0, -, -, hEq⟩ := HalfPlaneSep.exists_H_diff_fillH_eq hK_comp.isClosed hK_comp.isBounded
    have hD_clopen : closure (activeDomain η₁ u η₂ r) ∩ (H \ Restart.prefixSet η₁ u η₂ r) ⊆
        activeDomain η₁ u η₂ r := by
      rw [Restart.activeDomain_eq hK_comp.isClosed, hEq]
      intro w ⟨hwcl, hwV⟩
      have hVo : IsOpen (H \ Restart.prefixSet η₁ u η₂ r) := QuantumZipper.isOpen_H.sdiff hK_comp.isClosed
      exact mem_connectedComponentIn_of_mem_closure hVo hwcl hwV
    have hin : ψ (y : ℂ) ∈ activeDomain η₁ u η₂ r := hD_clopen ⟨hψ_cl y, hyH, hnot⟩
    exact hC.inv_notMem h0₂ (y : ℂ) (show ¬ (0 < ((y : ℝ) : ℂ).im) by simp) hin
  set Mb := (exists_bound_of_isPiecewiseConstant hb).choose
  have hMb_spec := (exists_bound_of_isPiecewiseConstant hb).choose_spec
  set M := max Mb (max (|-sleLambda 2 - θ₁ * chiC 2|)
    (max (|sleLambda 2 - θ₁ * chiC 2|)
      (max (|-sleLambda 2 - θ₂ * chiC 2|) (|sleLambda 2 - θ₂ * chiC 2|))))
  refine ⟨M, le_trans hMb_spec.1 (le_max_left _ _), ?_, rfl⟩
  intro y hyJ
  have hpc := bw.isPiecewiseConstantBoundaryData
  obtain ⟨δ, hδ, hconst⟩ := Metric.eventually_nhds_iff.1 (hpc y hyJ)
  set F : Set ℂ := {0, η₁ u, η₂ r} ∪ ((↑) : ℝ → ℂ) '' (jumps : Set ℝ)
  have hFfin : F.Finite :=
    (Set.toFinite {0, η₁ u, η₂ r}).union (jumps.finite_toSet.image _)
  have hex : ∃ z ∈ Ioo (y - δ) (y + δ), ψ (z : ℂ) ∉ F := by
    by_contra hall
    push Not at hall
    have hcont : ContinuousOn (fun z : ℝ => ψ (z : ℂ)) (Ioo (y - δ) (y + δ)) :=
      hψc.comp Complex.continuous_ofReal.continuousOn fun z _ => ofReal_mem_Hbar' z
    have hconn : IsPreconnected ((fun z : ℝ => ψ (z : ℂ)) '' Ioo (y - δ) (y + δ)) :=
      isPreconnected_Ioo.image _ hcont
    have hsub : (fun z : ℝ => ψ (z : ℂ)) '' Ioo (y - δ) (y + δ) ⊆ F := by
      rintro _ ⟨z, hz, rfl⟩; exact hall z hz
    have hsubsing : ((fun z : ℝ => ψ (z : ℂ)) '' Ioo (y - δ) (y + δ)).Subsingleton := by
      intro a ha b hb
      by_contra hne
      have hclA : IsClosed ({a} : Set ℂ) := isClosed_singleton
      have hclB : IsClosed (F \ {a}) := (hFfin.diff).isClosed
      have hdis : (fun z : ℝ => ψ (z : ℂ)) '' Ioo (y - δ) (y + δ) ∩ ({a} ∩ (F \ {a})) = ∅ := by
        ext w; simp only [mem_inter_iff, mem_singleton_iff, mem_diff, mem_empty_iff_false, iff_false]
        rintro ⟨_, hwa, -, hna⟩; exact hna hwa
      have hcov : (fun z : ℝ => ψ (z : ℂ)) '' Ioo (y - δ) (y + δ) ⊆ {a} ∪ (F \ {a}) := fun w hw => by
        by_cases hwa : w = a
        · exact Or.inl hwa
        · exact Or.inr ⟨hsub hw, hwa⟩
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn {a} (F \ {a}) hclA hclB hcov hdis
        with h1 | h2
      · exact hne (h1 hb).symm
      · exact (h2 ha).2 rfl
    have hyI : y ∈ Ioo (y - δ) (y + δ) := ⟨by linarith, by linarith⟩
    have hconst_ψ : ∀ z ∈ Ioo (y - δ) (y + δ), ψ (z : ℂ) = ψ (y : ℂ) := fun z hz =>
      hsubsing ⟨z, hz, rfl⟩ ⟨y, hyI, rfl⟩
    exact Car.not_forall_eq_const_Ioo hψd hψi (fun _ _ => rfl) hψc (by linarith : y - δ < y + δ)
      (ψ (y : ℂ)) hconst_ψ
  obtain ⟨z, hzI, hzF⟩ := hex
  have hfn_eq : bw.fn z = bw.fn y := hconst (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hzI.1], by linarith [hzI.2]⟩)
  rw [← hfn_eq]
  have hz0 : ψ (z : ℂ) ≠ 0 := fun h => hzF (Or.inl (Or.inl h))
  have hz1 : ψ (z : ℂ) ≠ η₁ u := fun h => hzF (Or.inl (Or.inr (Or.inl h)))
  have hz2 : ψ (z : ℂ) ≠ η₂ r := fun h => hzF (Or.inl (Or.inr (Or.inr h)))
  have hzJ : ∀ x ∈ jumps, ψ (z : ℂ) ≠ (x : ℂ) := fun x hx h => hzF (Or.inr ⟨x, hx, h.symm⟩)
  rcases (hψHbar z).lt_or_eq with hpos | him0
  · have hnot_inter : ψ (z : ℂ) ∉ η₁ '' Icc 0 u ∩ η₂ '' Icc 0 r := by
      rintro ⟨⟨s₁, _, hs₁⟩, ⟨s₂, _, hs₂⟩⟩
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s₁) with rfl | hs₁0
      · exact hz0 (hs₁.symm.trans hη_0.1)
      · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s₂) with rfl | hs₂0
        · exact hz0 (hs₂.symm.trans hη_0.2)
        · exact hdisj s₁ s₂ hs₁0 hs₂0 (hs₁.trans hs₂.symm)
    obtain ⟨hz_ne0, -, hβ_case, hα_case⟩ := hret z hpos hz2 hz1 hnot_inter
    rcases hψ_mem_union z hpos with hα | hβ
    · obtain ⟨-, hval | hval⟩ := hα_case hα
      · rw [hval]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [hval]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    · rcases lt_or_gt_of_ne hz_ne0 with hlt | hgt
      · rw [(hβ_case hβ).1 hlt]
        exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
      · rw [(hβ_case hβ).2 hgt]
        exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  · have hzr : ψ (z : ℂ) = ((ψ (z : ℂ)).re : ℂ) := Complex.ext rfl (by simp [him0.symm])
    have hnotA : ψ (z : ℂ) ∉ η₁ '' Icc 0 u ∪ η₂ '' Icc 0 r := by
      rintro (⟨t, _, ht⟩ | ⟨t, _, ht⟩)
      · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
        · exact hz0 (ht.symm.trans hη_0.1)
        · have := hη_H.1 t ht0; rw [ht] at this; linarith [show 0 < (ψ (z : ℂ)).im from this]
      · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
        · exact hz0 (ht.symm.trans hη_0.2)
        · have := hη_H.2 t ht0; rw [ht] at this; linarith [show 0 < (ψ (z : ℂ)).im from this]
    have hnotJ : (ψ (z : ℂ)).re ∉ jumps := fun h => hzJ _ h hzr
    rw [(hunt z him0.symm hnotA hnotJ).2]
    exact (hMb_spec.2 _ hnotJ).trans (le_max_left _ _)

/-! ### Section 4: Main deterministic `n → ∞` mean, lift, and covariance convergence theorem -/

set_option maxHeartbeats 600000 in
/-- **Main deterministic `n → ∞` convergence theorem on `U_r = leftComponent η₁ \ η₂([0, r])`.** -/
theorem det_mean_lift_cov_limit
    {b : ℝ → ℝ} {jumps : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b jumps)
    {θ₁ θ₂ : ℝ} (hθ_diff : θ₂ - θ₁ = 2 * Real.pi)
    {η₁ η₂ : ℝ≥0 → ℂ}
    (hc₁ : Continuous η₁) (hc₂ : Continuous η₂)
    (htr₁ : Tendsto (pt ∘ η₁) atTop (𝓝 pole)) (htr₂ : Tendsto (pt ∘ η₂) atTop (𝓝 pole))
    (hinj₁ : Function.Injective η₁) (hinj₂ : Function.Injective η₂)
    (h0₁ : η₁ 0 = 0) (h0₂ : η₂ 0 = 0)
    (hH₁ : ∀ t : ℝ≥0, 0 < t → η₁ t ∈ H) (hH₂ : ∀ t : ℝ≥0, 0 < t → η₂ t ∈ H)
    (hdisj : ∀ s t : ℝ≥0, 0 < s → 0 < t → η₁ s ≠ η₂ t)
    (hin : ∀ t : ℝ≥0, 0 < t → η₂ t ∈ leftComponent (fun s : ℝ => η₁ s.toNNReal))
    {ψ_L : ℂ → ℂ} (hψ : IsLeftUniformizer (fun s : ℝ => η₁ s.toNNReal) ψ_L)
    {c : Chart} (hc : c.IsConformal)
    (hcdom : (c.dom : Set ℂ) = leftComponent (fun s : ℝ => η₁ s.toNNReal))
    (hcfwd : EqOn c.1 ψ_L (leftComponent (fun s : ℝ => η₁ s.toNNReal)))
    (hcliftc : ContinuousOn c.2.2 c.dom)
    (hclift_eq : ∀ z ∈ c.dom, deriv c.1 z = (‖deriv c.1 z‖ : ℂ) * Complex.exp (I * (c.2.2 z : ℂ)))
    (hclift_m1 : Tendsto c.2.2 (𝓝[leftComponent (fun s : ℝ => η₁ s.toNNReal)] (-1)) (𝓝 0))
    {r : ℝ≥0} (hr : 0 < r)
    {dn : ℕ → Chart} {shift : ℕ → ℂ}
    (hdn_conf : ∀ n : ℕ, (dn n).IsConformal)
    (hdn_dom : ∀ n : ℕ, ((dn n).dom : Set ℂ) = activeDomain η₁ (n + 1) η₂ r)
    (hdn_ret : ∀ n : ℕ, Supp7.IsRetChart η₁ (n + 1) η₂ r (dn n).1 (dn n).2.1 (dn n).2.2)
    (hdn_fwd : ∀ n : ℕ, ∀ z ∈ activeDomain η₁ (n + 1) η₂ r,
      (dn n).1 z = ConformalImage.mapOut (fillH (Restart.prefixSet η₁ (n + 1) η₂ r)) z - shift n)
    (hdn_lift : ∀ n : ℕ, ∀ z ∈ activeDomain η₁ (n + 1) η₂ r,
      (dn n).2.2 z = (Restart.canonDerivLog (fillH (Restart.prefixSet η₁ (n + 1) η₂ r)) z).im)
    {βn : ℕ → Restart.BoundaryWord} {τn : ℕ → ℝ}
    (hβ_sort : ∀ n : ℕ, (βn n).IsSorted)
    (hτ_pos : ∀ n : ℕ, 0 < τn n)
    (hτ_inv : ∀ n : ℕ, (dn n).2.1 (τn n : ℂ) = η₁ (n + 1))
    (hβ_ret : ∀ n : ℕ, Supp7.IsRetainedWord 2 θ₁ θ₂ η₁ (n + 1) η₂ r (dn n).2.1 (βn n))
    (hβ_unt : ∀ n : ℕ, RLC.IsUntouchedWord b jumps (η₁ '' Icc 0 (n + 1) ∪ η₂ '' Icc 0 r) (dn n).2.1 (βn n))
    (hβ_fst : ∀ n : ℕ, RLC.IsRetainedWordFst 2 θ₁ η₁ (n + 1) η₂ r (dn n).2.1 (τn n) (βn n))
    {nL : ℕ} (ρL : Fin nL → ℝ) (vL : Fin nL → ℝ)
    (hvL_gap : ∀ (U_dr : ℝ → ℝ),
      (∀ u ∈ Icc (0 : ℝ) ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) (r : ℝ)).toNNReal),
        U_dr u = segDriver (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) u.toNNReal) →
      Continuous U_dr → U_dr 0 = 0 →
      ∀ i : Fin nL, ρL i ≠ 0 →
        vL i ≤ WangWu.chartAL U_dr ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) (r : ℝ)).toNNReal))
    (hbdry_left : ∀ (U_dr : ℝ → ℝ) (E_c : ℂ → ℂ),
      (∀ u ∈ Icc (0 : ℝ) ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) (r : ℝ)).toNNReal),
        U_dr u = segDriver (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) u.toNNReal) →
      Continuous U_dr → U_dr 0 = 0 →
      ContinuousOn E_c Hbar → EqOn E_c c.2.1 H →
      ∃ bad : Set ℝ, bad.Finite ∧
        ∀ t : ℝ, t < WangWu.chartAL U_dr ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) (r : ℝ)).toNNReal) →
          t ∉ bad →
          (E_c (extendFrom H (fwdMapInv U_dr ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) (r : ℝ)).toNNReal)) (t : ℂ))).re ∉ jumps ∧
          b (E_c (extendFrom H (fwdMapInv U_dr ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) (r : ℝ)).toNNReal)) (t : ℂ))).re +
            θ₂ * chiC 2 = forceBoundaryData 2 ρL ![0] vL ![0] t) :
    let η₁R : ℝ → ℂ := fun t => η₁ t.toNNReal
    let γ : ℝ → ℂ := fun t => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)
    let W : ℝ → ℝ := fun u => segDriver γ u.toNNReal
    let s : ℝ≥0 := (capClock γ (r : ℝ)).toNNReal
    let U : Set ℂ := c.2.1 '' (H \ fwdHull W s)
    let uInf : ℂ → ℝ := LocalExt.bheAt 2 ρL ![0] vL ![0]
    let vInf : ℂ → ℝ := fun z =>
      uInf (fwdMap W s (c.1 z)) - θ₂ * chiC 2 - chiC 2 * (c.2.2 z + (logDerivFwd W s (c.1 z)).im)
    ContinuousOn vInf U ∧
    (∀ w ∈ H \ fwdHull W s,
      vInf (c.2.1 w) + θ₂ * chiC 2 + chiC 2 * c.2.2 (c.2.1 w) = couplingMean 2 W s uInf w) ∧
    (∀ z ∈ U, Tendsto (fun n => (βn n).mean ((dn n).1 z) - chiC 2 * (dn n).2.2 z) atTop (𝓝 (vInf z))) ∧
    (∀ φ : HTest, tsupport φ ⊆ U →
      Tendsto (fun n => ∫ z, ((βn n).mean ((dn n).1 z) - chiC 2 * (dn n).2.2 z) * φ z)
        atTop (𝓝 (∫ z, vInf z * φ z)) ∧
      Tendsto (fun n : ℕ => zeroGFFTestCov (activeDomain η₁ (n + 1) η₂ r) φ φ)
        atTop (𝓝 (zeroGFFTestCov U φ φ))) := by
  intro η₁R γ W s U uInf vInf
  -- Step 1: Inner domain, kernel convergence, and composite boundary extension
  obtain ⟨hγ, hs_pos, hs_life, hfwd_hull, hU_eq, hUo, hUconn, hUW, hUcl, hUD, hker⟩ :=
    innerDomain_kernel hc₁ hc₂ htr₁ htr₂ hinj₁ hinj₂ h0₁ h0₂ hH₁ hH₂ hdisj hin hψ hc hcdom hcfwd hr
  obtain ⟨U_dr, αr, E_c, b_L, hUdr_cont, hUdr_0, hUdr_eq, hαr_tr, hαr_eq, hEc_cont, hEc_c,
    hbL_mono, hbL_neg, hEI_cont, hEI_eq, haL_neg, haR_pos, hEI_0, hreg_mid, hreg_R, hreg_L, hcutoff⟩ :=
    exists_inner_loewner_ext hc₁ hc₂ htr₁ htr₂ hinj₁ hinj₂ h0₁ h0₂ hH₁ hH₂ hin hψ hc hcdom hcfwd
      hr hγ hs_pos hs_life hfwd_hull
  set E_loew : ℂ → ℂ := extendFrom H (fwdMapInv U_dr s) with hEl_def
  set EI : ℂ → ℂ := E_c ∘ E_loew with hEI_def
  obtain ⟨s', hs_lt, hs'_life⟩ : ∃ s' : ℝ≥0, s < s' ∧ (s' : ℝ≥0∞) < capLife γ := by
    by_cases htop : capLife γ = ⊤
    · exact ⟨s + 1, lt_add_one s, by rw [htop]; exact ENNReal.coe_lt_top⟩
    · set L := (capLife γ).toNNReal
      have hL : (L : ℝ≥0∞) = capLife γ := ENNReal.coe_toNNReal htop
      have hsL : s < L := by rw [← ENNReal.coe_lt_coe, hL]; exact hs_life
      refine ⟨(s + L) / 2, ?_, ?_⟩
      · exact_mod_cast (by linarith [show (s : ℝ) < L from hsL] : (s : ℝ) < ((s : ℝ) + L) / 2)
      · rw [← hL, ENNReal.coe_lt_coe]
        exact_mod_cast (by linarith [show (s : ℝ) < L from hsL] : ((s : ℝ) + L) / 2 < L)
  obtain ⟨w', hw'c, hw'eq⟩ := R6Safe.exists_continuous_eqOn_segDriver hγ hs'_life
  have hfwdMap_eq : ∀ w, fwdMap U_dr s w = fwdMap W s w := fun w =>
    congrFun (QuantumZipper.CharFunRhs.fwdMap_eq_of_eqOn hUdr_eq) w
  have hfwdMapInv_eq : ∀ w, fwdMapInv U_dr s w = fwdMapInv W s w := fun w => by
    have hfi1 : fwdMapInv U_dr s = fwdMapInv w' s :=
      InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc hUdr_cont hw'c s.coe_nonneg fun u hu =>
        (hUdr_eq u hu).trans (hw'eq u ⟨hu.1, hu.2.trans (show (s : ℝ) ≤ s' from hs_lt.le)⟩)
    have hfi2 : fwdMapInv W s = fwdMapInv w' s :=
      fwdMapInv_eq_of_eqOn s.coe_nonneg (show (s : ℝ) < s' from hs_lt) (fun u hu => hw'eq u hu)
    rw [hfi1, ← hfi2]
  have hfwdHull_eq : fwdHull U_dr s = fwdHull W s := by
    have h1 : fwdHull U_dr s = fwdHull w' s :=
      YuanCorollary13.fwdHull_eq_of_eqOn_Icc hUdr_cont hw'c s.coe_nonneg fun u hu =>
        (hUdr_eq u hu).trans (hw'eq u ⟨hu.1, hu.2.trans (show (s : ℝ) ≤ s' from hs_lt.le)⟩)
    have h2 : fwdHull W s = fwdHull w' s :=
      fwdHull_eq_of_eqOn s.coe_nonneg (show (s : ℝ) < s' from hs_lt) (fun u hu => hw'eq u hu)
    rw [h1, ← h2]
  have hlogDeriv_eq : ∀ w ∈ H \ fwdHull W s, logDerivFwd U_dr s w = logDerivFwd W s w := fun w _ =>
    congrFun (QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn s.coe_nonneg hUdr_eq) w
  set φ₀ : ℂ → ℂ := fun z => fwdMap U_dr s (c.1 z) with hφ₀_def
  set ψ₀ : ℂ → ℂ := fun w => c.2.1 (fwdMapInv U_dr s w) with hψ₀_def
  have hU_eq' : leftComponent η₁R \ η₂ '' Icc 0 r = U := hU_eq
  have hUD' : ∀ n : ℕ, U ⊆ activeDomain η₁ (n + 1) η₂ r := fun n z hz => hUD n (hU_eq'.symm ▸ hz)
  have hU_sub_cdom : U ⊆ (c.dom : Set ℂ) := by rintro _ ⟨w, hw, rfl⟩; exact hc.inv_mem_dom hw.1
  have hLoew_conf : IsConformalBijection (fwdMap U_dr s) (H \ fwdHull U_dr s) H := by
    have hlo := Chart.isConformal_id.loewner hUdr_cont hUdr_0 s.coe_nonneg
    have hdom_lo : ((Chart.id.loewner U_dr s).dom : Set ℂ) = H \ fwdHull U_dr s := by
      rw [hlo.coe_dom]
      ext z; simp only [Chart.loewner, Chart.id, mem_image, mem_diff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hUdr_cont hUdr_0 s.coe_nonneg hw
      · intro hz
        exact ⟨fwdMap U_dr s z, QuantumZipper.FwdHolo.mapsTo_fwdMap hUdr_cont s.coe_nonneg hz,
          QuantumZipper.RS.fwdMapInv_fwdMap hUdr_cont hUdr_0 s.coe_nonneg hz⟩
    have h1 := hlo.isConformalBijection_fwd
    rw [hdom_lo] at h1
    exact h1
  have hU_c_bij : IsConformalBijection c.1 U (H \ fwdHull U_dr s) := by
    have h1 := hc.isConformalBijection_fwd
    refine ⟨h1.1.mono hU_sub_cdom,
      ⟨fun z hz => ?_, h1.2.injOn.mono hU_sub_cdom, fun w hw => ?_⟩⟩
    · obtain ⟨w, hw, rfl⟩ := hz
      rw [hc.2.2 _ hw.1, hfwdHull_eq]; exact hw
    · refine ⟨c.2.1 w, ?_, hc.2.2 _ hw.1⟩
      exact mem_image_of_mem _ (hfwdHull_eq ▸ hw)
  have hφ₀_conf : IsConformalBijection φ₀ U H :=
    ⟨hLoew_conf.1.comp hU_c_bij.1 hU_c_bij.2.mapsTo, hLoew_conf.2.comp hU_c_bij.2⟩
  have hψ₀_bij : BijOn ψ₀ H U ∧ ∀ w ∈ H, φ₀ (ψ₀ w) = w := by
    refine ⟨⟨fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun z hz => ?_⟩, fun w hw => ?_⟩
    · have h1 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hUdr_cont hUdr_0 s.coe_nonneg hw
      rw [hfwdHull_eq] at h1
      exact ⟨_, h1, by simp [ψ₀, hfwdMapInv_eq]⟩
    · have h1 := QuantumZipper.RS.fwdMapInv_mem_H hUdr_cont hUdr_0 s.coe_nonneg hw₁
      have h2 := QuantumZipper.RS.fwdMapInv_mem_H hUdr_cont hUdr_0 s.coe_nonneg hw₂
      have heq' : fwdMapInv U_dr s w₁ = fwdMapInv U_dr s w₂ := hc.injOn h1 h2 heq
      have h3 := congrArg (fwdMap U_dr s) heq'
      rwa [QuantumZipper.RS.fwdMap_fwdMapInv hUdr_cont hUdr_0 s.coe_nonneg hw₁,
           QuantumZipper.RS.fwdMap_fwdMapInv hUdr_cont hUdr_0 s.coe_nonneg hw₂] at h3
    · obtain ⟨w, hw, rfl⟩ := hz
      have hw' : w ∈ H \ fwdHull U_dr s := hfwdHull_eq ▸ hw
      refine ⟨fwdMap U_dr s w, QuantumZipper.FwdHolo.mapsTo_fwdMap hUdr_cont s.coe_nonneg hw', ?_⟩
      simp only [ψ₀, QuantumZipper.RS.fwdMapInv_fwdMap hUdr_cont hUdr_0 s.coe_nonneg hw']
    · simp only [φ₀, ψ₀]
      have hwH := QuantumZipper.RS.fwdMapInv_mem_H hUdr_cont hUdr_0 s.coe_nonneg hw
      rw [hc.2.2 _ hwH, QuantumZipper.RS.fwdMap_fwdMapInv hUdr_cont hUdr_0 s.coe_nonneg hw]
  have huInf_cont : ContinuousOn uInf H :=
    LocalExt.continuousOn_of_isBoundedHarmonicExtension
      (LocalExt.isBoundedHarmonicExtension_bheAt 2 ρL ![0] vL ![0])
  have hlog_cont : ContinuousOn (fun w => (logDerivFwd U_dr s w).im) (H \ fwdHull U_dr s) :=
    Complex.continuous_im.comp_continuousOn
      ((Sec7.SideHeight.isCanonicalDerivLog_fwdMap hUdr_cont hUdr_0 s.coe_nonneg).1.1.continuousOn)
  have hvInf_cont : ContinuousOn vInf U := by
    have h1 : ContinuousOn (fun z => uInf (φ₀ z)) U := huInf_cont.comp hφ₀_conf.1.continuousOn hφ₀_conf.2.mapsTo
    have h2 : ContinuousOn (fun z => c.2.2 z) U := hcliftc.mono hU_sub_cdom
    have h3 : ContinuousOn (fun z => (logDerivFwd U_dr s (c.1 z)).im) U :=
      hlog_cont.comp hU_c_bij.1.continuousOn hU_c_bij.2.mapsTo
    have hcomb : ContinuousOn (fun z => uInf (φ₀ z) - θ₂ * chiC 2 - chiC 2 * (c.2.2 z + (logDerivFwd U_dr s (c.1 z)).im)) U :=
      (h1.sub continuousOn_const).sub (continuousOn_const.mul (h2.add h3))
    refine hcomb.congr fun z hz => ?_
    have hcz : c.1 z ∈ H \ fwdHull W s := by rw [← hfwdHull_eq]; exact hU_c_bij.2.mapsTo hz
    simp only [vInf, φ₀, hfwdMap_eq, hlogDeriv_eq _ hcz]
  have hvInf_pt : ∀ w ∈ H \ fwdHull W s,
      vInf (c.2.1 w) + θ₂ * chiC 2 + chiC 2 * c.2.2 (c.2.1 w) = couplingMean 2 W s uInf w := by
    intro w hw
    simp only [vInf, couplingMean, hc.2.2 _ hw.1]
    ring
  -- Step 2: Inverse reflection `gExt n` on `Hbar ∩ ball 0 R`
  have h0₂' : (η₂ 0).im = 0 := by rw [h0₂]; simp
  set I_c : Chart := c.loewner U_dr s
  have hIc : I_c.IsConformal := hc.loewner hUdr_cont hUdr_0 s.coe_nonneg
  have hIc_dom : (I_c.dom : Set ℂ) = U := by
    rw [hIc.coe_dom]
    ext z; simp only [I_c, Chart.loewner, mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hψ₀_bij.1.mapsTo hw
    · intro hz
      obtain ⟨w, hw, hwe⟩ := hψ₀_bij.1.surjOn hz
      exact ⟨w, hw, hwe⟩
  have hIc_fwd : EqOn I_c.1 φ₀ U := fun _ _ => rfl
  have hIc_inv : EqOn I_c.2.1 ψ₀ H := fun _ _ => rfl
  have hdrv : ∀ n, ∀ ε > 0, ∃ z ∈ (I_c.dom : Set ℂ), ‖I_c.1 z‖ < ε ∧ ‖(dn n).1 z‖ < ε := by
    intro n ε hε
    set zseq : ℕ → ℂ := fun k => η₂ (r + (1 / ((k : ℝ) + 1) : ℝ).toNNReal)
    have hzseq_U : ∀ k, zseq k ∈ U := fun k => by
      have hpos_add : 0 < (1 / ((k : ℝ) + 1) : ℝ).toNNReal := Real.toNNReal_pos.2 (by positivity)
      have hgt_r : r < r + (1 / ((k : ℝ) + 1) : ℝ).toNNReal := lt_add_of_pos_right r hpos_add
      rw [← hU_eq']
      refine ⟨hin _ (hr.trans hgt_r), ?_⟩
      rintro ⟨t, ⟨-, htr⟩, hte⟩
      exact (not_le_of_gt hgt_r) ((hinj₂ hte).symm.trans_le htr)
    have hzseq_lim : Tendsto zseq atTop (𝓝 (η₂ r)) := by
      have ht0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℝ).toNNReal) atTop (𝓝 0) := by
        have h1 := (continuous_real_toNNReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [Function.comp_def] using h1
      have ht : Tendsto (fun k : ℕ => r + (1 / ((k : ℝ) + 1) : ℝ).toNNReal) atTop (𝓝 (r + 0)) :=
        tendsto_const_nhds.add ht0
      rw [add_zero] at ht
      exact (hc₂.tendsto r).comp ht
    have hdn_lim : Tendsto (fun k => (dn n).1 (zseq k)) atTop (𝓝 0) := by
      have hact := (hdn_ret n).isActiveChart h0₂'
      have hwithin : Tendsto zseq atTop (𝓝[activeDomain η₁ (n + 1) η₂ r] (η₂ r)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzseq_lim
          (Eventually.of_forall fun k => hUD n (hU_eq'.symm ▸ hzseq_U k))
      exact hact.2.2.1.comp hwithin
    have hφ₀_lim : Tendsto (fun k => φ₀ (zseq k)) atTop (𝓝 0) := by
      have hK_hull : IsHPHull (fwdHull U_dr s) := isHPHull_fwdHull hUdr_cont s.coe_nonneg
      obtain ⟨C, hC⟩ := (isMapOut_fwdMap hUdr_cont hUdr_0 s.coe_nonneg).exists_norm_le hK_hull
      have hc1_lim : Tendsto (fun k => c.1 (zseq k)) atTop (𝓝 (γ r)) := by
        have hmem_r : η₂ r ∈ c.dom := by rw [← SetLike.mem_coe, hcdom]; exact hin r hr
        have h1 : Tendsto (fun k => c.1 (zseq k)) atTop (𝓝 (c.1 (η₂ r))) :=
          (hc.isConformalBijection_fwd.1.continuousOn.continuousAt (c.dom.isOpen.mem_nhds hmem_r)).tendsto.comp hzseq_lim
        have hrpos : (0 : ℝ) < r := hr
        have hcr : c.1 (η₂ r) = γ r := by
          rw [hcfwd (hin r hr)]; simp [γ, not_le.2 hrpos]
        rwa [hcr] at h1
      obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hc1_lim).exists_norm_le
      set B := M + C + |U_dr s| + 1
      have hbdd : ∀ k, φ₀ (zseq k) ∈ closedBall (0 : ℂ) B ∩ Hbar := fun k => by
        have hcz : c.1 (zseq k) ∈ H \ fwdHull U_dr s := hU_c_bij.2.mapsTo (hzseq_U k)
        have h1 := hC (c.1 (zseq k)) hcz
        have h2 : ‖c.1 (zseq k)‖ ≤ M := hM _ ⟨k, rfl⟩
        have h3 : ‖φ₀ (zseq k)‖ ≤ ‖φ₀ (zseq k) + (U_dr s : ℂ)‖ + ‖(U_dr s : ℂ)‖ := by
          calc ‖φ₀ (zseq k)‖ = ‖(φ₀ (zseq k) + (U_dr s : ℂ)) - (U_dr s : ℂ)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        rw [Complex.norm_real, Real.norm_eq_abs] at h3
        refine ⟨by rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [B]; linarith [h1, h2, h3],
          QuantumZipper.H_subset_Hbar (hφ₀_conf.2.mapsTo (hzseq_U k))⟩
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨δ₀, hδ₀, hfreq⟩ := hnot
      obtain ⟨σ, hσ, hσδ⟩ := Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.2 hfreq)
      have hKcomp : IsCompact (closedBall (0 : ℂ) B ∩ Hbar) :=
        (isCompact_closedBall _ _).inter_right QuantumZipper.isClosed_Hbar
      obtain ⟨w, hwK, τ, hτ, hwlim⟩ := hKcomp.tendsto_subseq (fun j => hbdd (σ j))
      have hwne0 : w ≠ 0 := fun hw0 => by
        rw [hw0] at hwlim
        obtain ⟨j, hj⟩ := Metric.tendsto_atTop.1 hwlim δ₀ hδ₀
        exact not_lt.2 (hσδ (τ j)) (hj j le_rfl)
      have hEl_w : E_loew w = γ r := by
        have hlim1 : Tendsto (fun j => E_loew (φ₀ (zseq (σ (τ j))))) atTop (𝓝 (E_loew w)) := by
          have hcE := (R6Fc.extendFrom_props hαr_tr hUdr_cont hUdr_0 s.coe_nonneg).1
          exact (hcE w hwK.2).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hwlim
              (Eventually.of_forall fun j => (hbdd (σ (τ j))).2))
        have hlim2 : Tendsto (fun j => E_loew (φ₀ (zseq (σ (τ j))))) atTop (𝓝 (γ r)) := by
          refine (hc1_lim.comp (hσ.comp hτ).tendsto_atTop).congr fun j => ?_
          have hH := hφ₀_conf.2.mapsTo (hzseq_U (σ (τ j)))
          have hEeq := (R6Fc.extendFrom_props hαr_tr hUdr_cont hUdr_0 s.coe_nonneg).2.1 hH
          change _ = extendFrom QuantumZipper.H (fwdMapInv U_dr s) (φ₀ (zseq (σ (τ j))))
          rw [hEeq]
          exact (QuantumZipper.RS.fwdMapInv_fwdMap hUdr_cont hUdr_0 s.coe_nonneg
            (hU_c_bij.2.mapsTo (hzseq_U (σ (τ j))))).symm
        exact tendsto_nhds_unique hlim1 hlim2
      have hwim0 : w.im = 0 := by
        rcases (show (0 : ℝ) ≤ w.im from hwK.2).lt_or_eq with hwH | him0
        · exfalso
          have h1 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hUdr_cont hUdr_0 s.coe_nonneg hwH
          have hEeq : E_loew w = fwdMapInv U_dr s w :=
            (R6Fc.extendFrom_props hαr_tr hUdr_cont hUdr_0 s.coe_nonneg).2.1 hwH
          rw [← hEeq, hEl_w, hfwdHull_eq, hfwd_hull] at h1
          exact h1.2 ⟨(r : ℝ), ⟨hr, le_rfl⟩, rfl⟩
        · exact him0.symm
      have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [hwim0])
      have hαr_s : αr s = γ r := by
        rw [hαr_eq s ⟨s.coe_nonneg, le_rfl⟩, Real.toNNReal_coe]
        have hrpos : (0 : ℝ) < r := hr
        have hs_coe : (s : ℝ) = capClock γ (r : ℝ) := Real.coe_toNNReal _ (by
          have := hγ.strictMonoOn_capClock (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 hrpos.le) hrpos
          rw [hγ.capClock_zero] at this; exact this.le)
        unfold capTrace
        rw [hs_coe, hγ.capInv_eq hrpos.le]
      have hαr_cut : YuanSimpleApprox.IsCutTime αr s := by
        refine ⟨by
          rw [hαr_s]; simp only [γ, not_le.2 (show (0 : ℝ) < r from hr), ↓reduceIte, Real.toNNReal_coe]
          exact hψ.1.1.mapsTo (hin r hr), ?_⟩
        rintro ⟨u, hu, heq⟩
        rw [hαr_eq u ⟨hu.1, hu.2.le⟩, hαr_s] at heq
        simp only [capTrace, Real.coe_toNNReal u hu.1] at heq
        have hrpos : (0 : ℝ) < r := hr
        have hs_coe : (s : ℝ) = capClock γ (r : ℝ) := Real.coe_toNNReal _ (by
          have := hγ.strictMonoOn_capClock (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 hrpos.le) hrpos
          rw [hγ.capClock_zero] at this; exact this.le)
        have hinv_lt : capInv γ u < (r : ℝ) := by
          have := hγ.capInv_lt_capInv hu.1 hu.2 (by rwa [ENNReal.ofReal_coe_nnreal])
          rwa [hs_coe, hγ.capInv_eq hrpos.le] at this
        rcases (capInv_nonneg γ u).lt_or_eq with hpos | h0
        · simp only [γ, not_le.2 hpos, not_le.2 hrpos, ↓reduceIte, Real.toNNReal_coe] at heq
          have h1 := hψ.1.1.injOn (hin (capInv γ u).toNNReal (Real.toNNReal_pos.2 hpos)) (hin r hr) heq
          have h2 := congrArg NNReal.toReal (hinj₂ h1)
          rw [Real.coe_toNNReal _ hpos.le] at h2; linarith
        · rw [← h0] at heq
          have h1 : 0 < (ψ_L (η₂ r)).im := hψ.1.1.mapsTo (hin r hr)
          have hγr : γ r = ψ_L (η₂ r) := by simp [γ, not_le.2 hrpos]
          rw [← hγr, ← heq] at h1
          simp only [γ, le_refl, ↓reduceIte, Complex.zero_im, lt_self_iff_false] at h1
      have hre0 : w.re = 0 :=
        hαr_tr.eq_zero_of_extendFrom_eq_of_isCutTime hUdr_cont hUdr_0 hs_pos hαr_cut
          (by rw [← hwr]; change E_loew w = αr s; rw [hEl_w, hαr_s])
      exact hwne0 (by rw [hwr, hre0, ofReal_zero])
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hφ₀_lim ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hdn_lim ε hε
    exact ⟨zseq (max N₁ N₂), hIc_dom.symm ▸ hzseq_U _,
      by simpa [hIc_fwd (hzseq_U _)] using hN₁ _ (le_max_left _ _),
      by simpa using hN₂ _ (le_max_right _ _)⟩
  set gExt : ℕ → ℂ → ℂ := fun n => extendFrom H (fun w => (dn n).1 (ψ₀ w)) with hgExt_def
  have hgExt_props : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      ContinuousOn (gExt n) (Hbar ∩ ball (0 : ℂ) R) ∧
      EqOn (gExt n) ((dn n).1 ∘ ψ₀) (H ∩ ball (0 : ℂ) R) ∧
      (∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (gExt n z).im = 0) ∧
      gExt n 0 = 0 ∧
      StrictMonoOn (fun t : ℝ => (gExt n (t : ℂ)).re) (Ioo (-R) R) ∧
      ContinuousOn (fun t : ℝ => (gExt n (t : ℂ)).re) (Ioo (-R) R) ∧
      (∀ t ∈ Ioo (-R) R, (dn n).2.1 ((gExt n (t : ℂ)).re : ℂ) = EI (t : ℂ)) ∧
      (∀ t ∈ Ioo (-R) R, EI (t : ℂ) ≠ η₁ (n + 1)) := by
    intro R hR
    obtain ⟨T_R, hT_R⟩ := hcutoff R hR
    obtain ⟨N, hN⟩ := exists_nat_gt (T_R : ℝ)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hTR_le : T_R ≤ (n + 1 : ℝ≥0) := by
      have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (T_R : ℝ) ≤ ((n + 1 : ℝ≥0) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    have hIO : (I_c.dom : Set ℂ) ⊆ ((dn n).dom : Set ℂ) := by
      rw [hIc_dom, hdn_dom n]; exact fun z hz => hUD n (hU_eq'.symm ▸ hz)
    have hnot : ∀ t ∈ Ioo (-R) R, EI (t : ℂ) ∉ ((dn n).dom : Set ℂ) := fun t ht => by
      have hK_T : IsCompact (Restart.prefixSet η₁ T_R η₂ r) :=
        (isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)
      have hK_n : IsCompact (Restart.prefixSet η₁ (n + 1) η₂ r) :=
        (isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)
      rw [hdn_dom n, Restart.activeDomain_eq hK_n.isClosed]
      intro hmem
      apply (hT_R t ht).1
      rw [Restart.activeDomain_eq hK_T.isClosed]
      exact ⟨hmem.1, fun h => hmem.2 (fillH_mono (union_subset_union_left _
        (image_mono (Icc_subset_Icc_right hTR_le))) h)⟩
    have hbdd : ∀ t ∈ Ioo (-R) R, ∃ M : ℝ, ∀ᶠ z in 𝓝[H] (t : ℂ), ‖(dn n).1 (I_c.2.1 z)‖ ≤ M := by
      intro t _
      have hK_n : IsHPHull (fillH (Restart.prefixSet η₁ (n + 1) η₂ r)) :=
        Restart.isHPHull_fillH_prefixSet hc₁.continuousOn hc₂.continuousOn
          (by rw [h0₁]; simp) (by rw [h0₂]; simp)
      obtain ⟨C, hC⟩ := (ConformalImage.isMapOut_mapOut hK_n).exists_norm_le hK_n
      have hlim : Tendsto (fun z => I_c.2.1 z) (𝓝[H] (t : ℂ)) (𝓝 (EI (t : ℂ))) := by
        have h1 : Tendsto EI (𝓝[H] (t : ℂ)) (𝓝 (EI (t : ℂ))) :=
          ((hEI_cont (t : ℂ) (ofReal_mem_Hbar' t)).mono QuantumZipper.H_subset_Hbar).tendsto
        exact h1.congr' (eventually_nhdsWithin_of_forall fun z hz => by
          rw [hEI_eq hz]
          change c.2.1 (fwdMapInv W s z) = c.2.1 (fwdMapInv U_dr s z)
          rw [hfwdMapInv_eq])
      refine ⟨‖EI (t : ℂ)‖ + 1 + C + ‖shift n‖, ?_⟩
      filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.1 hlim) 1 one_pos] with z hzH hz1
      have hzn : ‖I_c.2.1 z‖ ≤ ‖EI (t : ℂ)‖ + 1 := by
        have h1 : ‖I_c.2.1 z - EI (t : ℂ)‖ < 1 := by simpa [dist_eq_norm] using hz1
        calc ‖I_c.2.1 z‖ = ‖(I_c.2.1 z - EI (t : ℂ)) + EI (t : ℂ)‖ := by ring_nf
          _ ≤ ‖I_c.2.1 z - EI (t : ℂ)‖ + ‖EI (t : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖EI (t : ℂ)‖ + 1 := by linarith
      have hzD : I_c.2.1 z ∈ activeDomain η₁ (n + 1) η₂ r := by
        rw [← hdn_dom n]; exact hIO (hIc.inv_mem_dom hzH)
      have hzK : I_c.2.1 z ∈ H \ fillH (Restart.prefixSet η₁ (n + 1) η₂ r) := by
        have hKc : IsCompact (Restart.prefixSet η₁ (n + 1) η₂ r) :=
          (isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)
        rwa [Restart.activeDomain_eq hKc.isClosed] at hzD
      rw [hdn_fwd n _ hzD]
      calc ‖ConformalImage.mapOut (fillH (Restart.prefixSet η₁ (n + 1) η₂ r)) (I_c.2.1 z) - shift n‖
          ≤ ‖ConformalImage.mapOut (fillH (Restart.prefixSet η₁ (n + 1) η₂ r)) (I_c.2.1 z)‖ + ‖shift n‖ :=
            norm_sub_le _ _
        _ ≤ (‖I_c.2.1 z‖ + C) + ‖shift n‖ := by linarith [hC _ hzK]
        _ ≤ ‖EI (t : ℂ)‖ + 1 + C + ‖shift n‖ := by linarith
    have hEI_I : EqOn EI I_c.2.1 H := fun w hw => by
      rw [hEI_eq hw]
      change c.2.1 (fwdMapInv W s w) = c.2.1 (fwdMapInv U_dr s w)
      rw [hfwdMapInv_eq]
    obtain ⟨g_n, hg_mono, hg_cont, hg_lim, hg_E, -⟩ :=
      R6Cor.exists_inverse_reflection (hdn_conf n) hIc hIO (fun _ _ => rfl)
        (hdn_ret n).continuousOn_inv hEI_I hEI_cont hnot hbdd
    have hg0 : g_n 0 = 0 := R6Cor.phi_zero_eq_zero hIc (by simpa using hg_lim 0 ⟨by linarith, hR⟩) (hdrv n)
    have hΦ_eq : EqOn (fun w => (dn n).1 (ψ₀ w)) (fun w => (dn n).1 (I_c.2.1 w)) H := fun _ _ => rfl
    have hΦ_cont : ContinuousOn (fun w => (dn n).1 (ψ₀ w)) H := by
      have hT := Sec7.PocketStopSide.isConformal_pocketTransitionChart (hdn_conf n) hIc hIO
      exact hT.1.continuousOn.congr fun w hw => (hΦ_eq hw).symm
    have hgExt_H : EqOn (gExt n) ((dn n).1 ∘ ψ₀) (H ∩ ball (0 : ℂ) R) := fun w hw =>
      extendFrom_extends hΦ_cont w hw.1
    have hclH : ∀ z ∈ Hbar ∩ ball (0 : ℂ) R, z ∈ closure H := fun z hz => Hbar_subset_closure_H hz.1
    have hgExt_R : ∀ t ∈ Ioo (-R) R, gExt n (t : ℂ) = (g_n t : ℂ) := fun t ht => by
      refine extendFrom_eq (ofReal_mem_closure_H t) ?_
      exact (hg_lim t ht).congr' (eventually_nhdsWithin_of_forall fun w hw => (hΦ_eq hw).symm)
    have hgExt_cont : ContinuousOn (gExt n) (Hbar ∩ ball (0 : ℂ) R) := by
      refine continuousOn_extendFrom hclH fun z hz => ?_
      rcases (show (0 : ℝ) ≤ z.im from hz.1).lt_or_eq with hpos | him0
      · exact ⟨(dn n).1 (ψ₀ z), (hΦ_cont z hpos).tendsto⟩
      · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0.symm])
        have hre_Ioo : z.re ∈ Ioo (-R) R := by
          have h1 := Complex.abs_re_le_norm z
          have h2 : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
          exact abs_lt.1 (lt_of_le_of_lt h1 h2)
        rw [hzr]
        exact ⟨(g_n z.re : ℂ), (hg_lim z.re hre_Ioo).congr'
          (eventually_nhdsWithin_of_forall fun w hw => (hΦ_eq hw).symm)⟩
    have hgExt_real : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (gExt n z).im = 0 := fun z hz him0 => by
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
      have hre_Ioo : z.re ∈ Ioo (-R) R := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm z)
        (by simpa [Metric.mem_ball, dist_zero_right] using hz))
      rw [hzr, hgExt_R z.re hre_Ioo]; simp
    have hgExt_0 : gExt n 0 = 0 := by
      have := hgExt_R 0 ⟨by linarith, hR⟩
      simpa [hg0] using this
    have hgExt_re : ∀ t ∈ Ioo (-R) R, (gExt n (t : ℂ)).re = g_n t := fun t ht => by
      rw [hgExt_R t ht, ofReal_re]
    refine ⟨hgExt_cont, hgExt_H, hgExt_real, hgExt_0,
      hg_mono.congr fun t ht => (hgExt_re t ht).symm,
      hg_cont.congr fun t ht => hgExt_re t ht,
      fun t ht => by rw [hgExt_re t ht]; exact hg_E t ht,
      fun t ht => (hT_R t ht).2 (n + 1) hTR_le⟩
  -- Step 3: Apply `N14_3StrictChartLimit.tendsto_scaled_charts`
  have hDo : ∀ n : ℕ, IsOpen (activeDomain η₁ (n + 1) η₂ r) := fun n => by
    have hKc : IsCompact (Restart.prefixSet η₁ (n + 1) η₂ r) :=
      (isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)
    rw [Restart.activeDomain_eq hKc.isClosed]
    exact (Restart.isHPHull_fillH_prefixSet hc₁.continuousOn hc₂.continuousOn
      (by rw [h0₁]; simp) (by rw [h0₂]; simp)).isOpen
  have hdn_bij : ∀ n : ℕ, IsConformalBijection (dn n).1 (activeDomain η₁ (n + 1) η₂ r) H := fun n => by
    have h1 := (hdn_conf n).isConformalBijection_fwd
    rwa [hdn_dom n] at h1
  have hdn_inv_bij : ∀ n : ℕ, BijOn (dn n).2.1 H (activeDomain η₁ (n + 1) η₂ r) ∧
      ∀ w ∈ H, (dn n).1 ((dn n).2.1 w) = w := fun n =>
    ⟨(hdn_ret n).bijOn h0₂', (hdn_ret n).fwd_inv⟩
  have hker' : KernelConvergesTo (fun n => activeDomain η₁ (n + 1) η₂ r) U (ψ₀ I) := by
    rw [← hU_eq']
    have hpt_eq : ψ₀ I = c.2.1 (fwdMapInv W s I) := by
      change c.2.1 (fwdMapInv U_dr s I) = c.2.1 (fwdMapInv W s I)
      rw [hfwdMapInv_eq]
    rw [hpt_eq]
    exact hker
  obtain ⟨hy_pos, -, hφ_lim, hderiv_lim, hg_lim⟩ :=
    tendsto_scaled_charts hDo (hU_eq' ▸ hUo) hUD' hdn_bij hdn_inv_bij hφ₀_conf hψ₀_bij hker'
      (fun R hR => (hgExt_props R hR).mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩)
  set w₀ := ψ₀ I
  set y : ℕ → ℝ := fun n => ((dn n).1 w₀).im
  set cn : ℕ → ℝ := fun n => (y n)⁻¹
  have hcn_pos : ∀ n, 0 < cn n := fun n => inv_pos.2 (hy_pos n)
  -- Step 4: Uniform lift convergence on compact subsets of `U`
  have hαr_H : ∀ u ∈ Ioc (0 : ℝ) s, αr u ∈ H := fun u hu => by
    rw [hαr_eq u ⟨hu.1.le, hu.2⟩]
    simp only [capTrace, Real.coe_toNNReal u hu.1.le]
    have hu_life : ENNReal.ofReal u < capLife γ := lt_of_le_of_lt
      (by rw [ENNReal.coe_nnreal_eq]; exact ENNReal.ofReal_le_ofReal hu.2) hs_life
    have hinv_pos : 0 < capInv γ u := by
      obtain ⟨h0, hck⟩ := hγ.capInv_spec hu.1.le hu_life
      refine lt_of_le_of_ne h0 fun h => ?_
      rw [← h, hγ.capClock_zero] at hck; linarith [hu.1]
    simp only [γ, not_le.2 hinv_pos, ↓reduceIte]
    exact hψ.1.1.mapsTo (hin (capInv γ u).toNNReal (Real.toNNReal_pos.2 hinv_pos))
  obtain ⟨v_m1, hv_m1⟩ := Sec5.CrossRestart.exists_isForwardSol_of_mem_H hαr_tr hαr_H
    hUdr_cont hUdr_0 (x := -1) (by norm_num) s.coe_nonneg
  set w₀' : ℝ := (v_m1 s).re
  have hv_m1_eq : v_m1 s = (w₀' : ℂ) := by
    rcases Restart.FCAux79.isForwardSol_real_cases hUdr_cont hUdr_0 s.coe_nonneg hv_m1 with
      ⟨hpos, -, -⟩ | ⟨-, -, hvT⟩
    · norm_num at hpos
    · apply Complex.ext
      · rfl
      · rw [hvT]; simp
  have hEl_w₀' : E_loew (w₀' : ℂ) = -1 := by
    rw [← hv_m1_eq]
    change extendFrom QuantumZipper.H (fwdMapInv U_dr s) (v_m1 s) = -1
    simpa using Sec5.CrossRestart.extendFrom_eq_of_isForwardSol_real hαr_tr hUdr_cont hUdr_0 s.coe_nonneg hv_m1
  have hEI_w₀' : EI (w₀' : ℂ) = -1 := by
    simp only [EI, Function.comp_apply, hEl_w₀']
    have h1 := (hbL_neg (-1) (by norm_num)).2.2
    have hbm1 : b_L (-1) = -1 := by
      have : (𝓝[leftComponent η₁R] ((-1 : ℝ) : ℂ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (ofReal_mem_closure_leftComponent
          (isSimpleChord_of_nnreal hc₁ htr₁ hinj₁ h0₁ hH₁) (by norm_num))
      exact Complex.ofReal_injective (tendsto_nhds_unique (hbL_neg (-1) (by norm_num)).1 (by simpa using hψ.2))
    rwa [hbm1, ofReal_neg, ofReal_one] at h1
  set L₀ : ℂ → ℝ := fun z => c.2.2 z + (logDerivFwd U_dr s (c.1 z)).im
  have hL₀c : ContinuousOn L₀ U :=
    (hcliftc.mono hU_sub_cdom).add
      (hlog_cont.comp hU_c_bij.1.continuousOn hU_c_bij.2.mapsTo)
  have hL₀_eq : ∀ z ∈ U, deriv φ₀ z = (‖deriv φ₀ z‖ : ℂ) * Complex.exp (I * (L₀ z : ℂ)) := by
    intro z hz
    have hzd' : z ∈ c.dom := by
      obtain ⟨w, hw, rfl⟩ := hz; exact hc.inv_mem_dom hw.1
    have hcz : c.1 z ∈ H \ fwdHull U_dr s := hU_c_bij.2.mapsTo hz
    have hch : deriv φ₀ z = deriv (fwdMap U_dr s) (c.1 z) * deriv c.1 z :=
      deriv_comp z (hLoew_conf.1.differentiableAt ((isHPHull_fwdHull hUdr_cont s.coe_nonneg).isOpen.mem_nhds hcz))
        (hc.isConformalBijection_fwd.1.differentiableAt (c.dom.isOpen.mem_nhds hzd'))
    have h1 : deriv (fwdMap U_dr s) (c.1 z) = Complex.exp (logDerivFwd U_dr s (c.1 z)) := by
      have h1' := ((Sec7.SideHeight.isCanonicalDerivLog_fwdMap hUdr_cont hUdr_0 s.coe_nonneg).1.2 (c.1 z) hcz).symm
      rwa [deriv_add_const] at h1'
    have h2 : deriv c.1 z = (‖deriv c.1 z‖ : ℂ) * Complex.exp (I * (c.2.2 z : ℂ)) :=
      hclift_eq z hzd'
    have h3 : Complex.exp (logDerivFwd U_dr s (c.1 z)) =
        (‖deriv (fwdMap U_dr s) (c.1 z)‖ : ℂ) * Complex.exp (I * ((logDerivFwd U_dr s (c.1 z)).im : ℂ)) := by
      rw [h1, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; apply Complex.ext <;> simp
    calc deriv φ₀ z = deriv (fwdMap U_dr s) (c.1 z) * deriv c.1 z := hch
      _ = ((‖deriv (fwdMap U_dr s) (c.1 z)‖ : ℂ) * Complex.exp (I * ((logDerivFwd U_dr s (c.1 z)).im : ℂ))) *
            ((‖deriv c.1 z‖ : ℂ) * Complex.exp (I * (c.2.2 z : ℂ))) :=
            congrArg₂ (· * ·) (h1.trans h3) h2
      _ = (‖deriv φ₀ z‖ : ℂ) * Complex.exp (I * (L₀ z : ℂ)) := by
            rw [hch, norm_mul]; simp only [L₀]; push_cast; rw [mul_add, Complex.exp_add]; ring
  have hL_zero : ∀ n, Tendsto (fun w => (dn n).2.2 (ψ₀ w) - L₀ (ψ₀ w)) (𝓝[H] (w₀' : ℂ)) (𝓝 0) := by
    intro n
    have hψ₀_m1 : Tendsto ψ₀ (𝓝[H] (w₀' : ℂ)) (𝓝 (-1 : ℂ)) := by
      rw [← hEI_w₀']
      have h1 : Tendsto EI (𝓝[H] (w₀' : ℂ)) (𝓝 (EI (w₀' : ℂ))) :=
        ((hEI_cont (w₀' : ℂ) (ofReal_mem_Hbar' w₀')).mono QuantumZipper.H_subset_Hbar).tendsto
      exact h1.congr' (eventually_nhdsWithin_of_forall fun w hw => by
        rw [hEI_eq hw]; change c.2.1 (fwdMapInv W s w) = c.2.1 (fwdMapInv U_dr s w); rw [hfwdMapInv_eq])
    have hψ₀_L : Tendsto ψ₀ (𝓝[H] (w₀' : ℂ)) (𝓝[leftComponent η₁R] (-1 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ₀_m1
        (eventually_nhdsWithin_of_forall fun w hw => by
          have := hψ₀_bij.1.mapsTo hw; rw [← hU_eq'] at this; exact this.1)
    have hψ₀_H : Tendsto ψ₀ (𝓝[H] (w₀' : ℂ)) (𝓝[H] (-1 : ℂ)) :=
      hψ₀_L.mono_right (nhdsWithin_mono _ (leftComponent_subset_H η₁R))
    have hKc_n : IsCompact (Restart.prefixSet η₁ (n + 1) η₂ r) :=
      (isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)
    have hK_n : IsHPHull (fillH (Restart.prefixSet η₁ (n + 1) η₂ r)) :=
      Restart.isHPHull_fillH_prefixSet hc₁.continuousOn hc₂.continuousOn
        (by rw [h0₁]; simp) (by rw [h0₂]; simp)
    have hm1_not_cl : (-1 : ℂ) ∉ closure (fillH (Restart.prefixSet η₁ (n + 1) η₂ r)) := by
      obtain ⟨δ₁, hδ₁, hnear₁⟩ := mem_leftComponent_of_near_neg
        (isSimpleChord_of_nnreal hc₁ htr₁ hinj₁ h0₁ hH₁) (by norm_num : (-1 : ℝ) < 0)
      have hnot2 : (-1 : ℂ) ∉ η₂ '' Icc 0 r := by
        rintro ⟨t, _, ht⟩
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
        · rw [h0₂] at ht; norm_num at ht
        · have h1 : 0 < (η₂ t).im := hH₂ t ht0; rw [ht] at h1; simp at h1
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.1 (isCompact_Icc.image hc₂).isClosed.isOpen_compl (-1) hnot2
      set ρ := min δ₁ δ₂
      have hρ : 0 < ρ := lt_min hδ₁ hδ₂
      intro hcl
      obtain ⟨z, hzK, hzd⟩ := Metric.mem_closure_iff.1 hcl ρ hρ
      have hzH : z ∈ H := hK_n.1 hzK
      have hzb : z ∈ ball (-1 : ℂ) ρ := by rwa [Metric.mem_ball, dist_comm]
      have hzb' : z ∈ ball ((-1 : ℝ) : ℂ) ρ := by rwa [Complex.ofReal_neg, Complex.ofReal_one]
      have hzU : z ∈ U := by
        rw [← hU_eq']
        exact ⟨hnear₁ z hzH (ball_subset_ball (min_le_left _ _) hzb'),
               hball₂ (ball_subset_ball (min_le_right _ _) hzb)⟩
      have hzD : z ∈ activeDomain η₁ (n + 1) η₂ r := hUD' n hzU
      rw [Restart.activeDomain_eq hKc_n.isClosed] at hzD
      exact hzD.2 hzK
    obtain ⟨ρ₁, hρ₁, hdisj₁⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl (-1) hm1_not_cl
    have hdisj_Kn : Disjoint (ball ((-1 : ℝ) : ℂ) ρ₁) (fillH (Restart.prefixSet η₁ (n + 1) η₂ r)) :=
      Set.disjoint_left.2 fun z hzb hzK => hdisj₁ (by simpa using hzb) (subset_closure hzK)
    have hdn_m1 : Tendsto (fun w => (dn n).2.2 (ψ₀ w)) (𝓝[H] (w₀' : ℂ)) (𝓝 0) := by
      have haux := (Restart.isCanonicalDerivLog_canonDerivLog hK_n).tendsto_im_nhdsWithin_zero hK_n
        (ConformalImage.isMapOut_mapOut hK_n) hρ₁ hdisj_Kn
      have hψ₀_H' : Tendsto ψ₀ (𝓝[H] (w₀' : ℂ)) (𝓝[QuantumZipper.H] ((-1 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_neg, Complex.ofReal_one]; exact hψ₀_H
      refine (haux.comp hψ₀_H').congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hdn_lift n (ψ₀ w) (hUD' n (hψ₀_bij.1.mapsTo hw))).symm
    have hc_lift_lim : Tendsto (fun w => c.2.2 (ψ₀ w)) (𝓝[H] (w₀' : ℂ)) (𝓝 0) :=
      hclift_m1.comp hψ₀_L
    have hfwdInv_m1 : Tendsto (fwdMapInv U_dr s) (𝓝[H] (w₀' : ℂ)) (𝓝[QuantumZipper.H] ((-1 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          rw [Complex.ofReal_neg, Complex.ofReal_one, ← hEl_w₀']
          have h1 := ((R6Fc.extendFrom_props hαr_tr hUdr_cont hUdr_0 s.coe_nonneg).1 (w₀' : ℂ)
            (ofReal_mem_Hbar' w₀')).mono QuantumZipper.H_subset_Hbar |>.tendsto
          exact h1.congr' (eventually_nhdsWithin_of_forall fun w hw =>
            (R6Fc.extendFrom_props hαr_tr hUdr_cont hUdr_0 s.coe_nonneg).2.1 hw))
        (eventually_nhdsWithin_of_forall fun w hw =>
          QuantumZipper.RS.fwdMapInv_mem_H hUdr_cont hUdr_0 s.coe_nonneg hw)
    have hm1_not_fwd : ((-1 : ℝ) : ℂ) ∉ closure (fwdHull U_dr s) :=
      Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol hUdr_cont s.coe_nonneg hv_m1
    obtain ⟨ρ₂, hρ₂, hdisj₂⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl ((-1 : ℝ) : ℂ) hm1_not_fwd
    have hlog_lim : Tendsto (fun w => (logDerivFwd U_dr s (c.1 (ψ₀ w))).im) (𝓝[H] (w₀' : ℂ)) (𝓝 0) := by
      have hK_f := isHPHull_fwdHull hUdr_cont s.coe_nonneg
      have haux := (Sec7.SideHeight.isCanonicalDerivLog_fwdMap hUdr_cont hUdr_0 s.coe_nonneg).tendsto_im_nhdsWithin_zero
        hK_f (isMapOut_fwdMap hUdr_cont hUdr_0 s.coe_nonneg) hρ₂
        (Set.disjoint_left.2 fun z hzb hzK => hdisj₂ hzb (subset_closure hzK))
      refine (haux.comp hfwdInv_m1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [Function.comp_apply, ψ₀, hc.2.2 _ (QuantumZipper.RS.fwdMapInv_mem_H hUdr_cont hUdr_0 s.coe_nonneg hw)]
    simpa [L₀] using hdn_m1.sub (hc_lift_lim.add hlog_lim)
  set R₀ : ℝ := |w₀'| + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hlift_unif : ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      TendstoUniformlyOn (fun n => (dn n).2.2) L₀ atTop K :=
    det_lift_uniform_limit (hU_eq' ▸ hUo) (fun n => (hdn_bij n).1.mono (hUD' n)) hφ₀_conf hψ₀_bij
      hcn_pos hderiv_lim
      (fun n => ((hdn_ret n).continuousOn_lift h0₂').mono (hUD' n)) hL₀c
      (fun n z hz => (hdn_ret n).deriv_eq h0₂' z (hUD' n hz)) hL₀_eq hR₀_pos
      ((hgExt_props R₀ hR₀_pos).mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩)
      (hg_lim R₀ hR₀_pos) (by simp only [R₀]; linarith) hL_zero
  -- Step 5: Uniform bound `M` on `|(βn n).fn|` and pointwise a.e. limit of `(βn n).fn (t / cn n)`
  set Mb := (exists_bound_of_isPiecewiseConstant hb).choose
  set M := max Mb (max (|-sleLambda 2 - θ₁ * chiC 2|)
    (max (|sleLambda 2 - θ₁ * chiC 2|)
      (max (|-sleLambda 2 - θ₂ * chiC 2|) (|sleLambda 2 - θ₂ * chiC 2|))))
  have hM_nonneg : 0 ≤ M := le_trans (exists_bound_of_isPiecewiseConstant hb).choose_spec.1 (le_max_left _ _)
  have hβ_bd : ∀ n, ∀ᵐ t ∂volume, |(βn n).fn (t / cn n)| ≤ M := fun n => by
    obtain ⟨M', -, hM'bd, hM'eq⟩ :=
      det_word_bounded_ae hb (hβ_sort n) hc₁ hc₂ (hdn_ret n) (hβ_ret n) (hβ_unt n)
        ⟨hH₁, hH₂⟩ ⟨h0₁, h0₂⟩ hdisj
    have hnull : volume ((fun t : ℝ => t / cn n) ⁻¹' ((βn n).jumps : Set ℝ)) = 0 := by
      have hfin : ((fun t : ℝ => t / cn n) ⁻¹' ((βn n).jumps : Set ℝ)).Finite :=
        ((βn n).jumps.finite_toSet.image (· * cn n)).subset fun t ht =>
          ⟨t / cn n, ht, div_mul_cancel₀ t (hcn_pos n).ne'⟩
      exact hfin.countable.measure_zero volume
    rw [ae_iff]
    refine measure_mono_null (fun t ht => ?_) hnull
    by_contra hnot
    rw [hM'eq] at hM'bd
    exact ht (hM'bd (t / cn n) hnot)
  obtain ⟨badL, hbadL_fin, hbadL⟩ := hbdry_left U_dr E_c hUdr_eq hUdr_cont hUdr_0 hEc_cont hEc_c
  have hvL_gap' := hvL_gap U_dr hUdr_eq hUdr_cont hUdr_0
  set fInf : ℝ → ℝ := fun t => forceBoundaryData 2 ρL ![0] vL ![0] t - θ₂ * chiC 2
  have htwo_pi_chi : 2 * Real.pi * chiC 2 = 2 * sleLambda 2 := by
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    unfold chiC sleLambda
    field_simp [hsq]; nlinarith [hsq2]
  have hside_match : -sleLambda 2 - θ₁ * chiC 2 = sleLambda 2 - θ₂ * chiC 2 := by
    have h1 : θ₁ = θ₂ - 2 * Real.pi := by linarith
    rw [h1, sub_mul, htwo_pi_chi]; ring
  have hβ_pt_lim : ∀ᵐ t ∂volume, Tendsto (fun n => (βn n).fn (t / cn n)) atTop (𝓝 (fInf t)) := by
    set exc : Set ℝ := {0, WangWu.chartAL U_dr s, WangWu.chartAR U_dr s} ∪ badL
    have hexc_fin : exc.Finite := (Set.toFinite _).union hbadL_fin
    have hae : ∀ᵐ t ∂volume, t ∉ exc := by
      rw [ae_iff]; simp only [not_not]; exact hexc_fin.countable.measure_zero volume
    filter_upwards [hae] with t ht
    have ht0 : t ≠ 0 := fun h => ht (Or.inl (Or.inl h))
    have htL : t ≠ WangWu.chartAL U_dr s := fun h => ht (Or.inl (Or.inr (Or.inl h)))
    have htR : t ≠ WangWu.chartAR U_dr s := fun h => ht (Or.inl (Or.inr (Or.inr h)))
    have htbad : t ∉ badL := fun h => ht (Or.inr h)
    set R : ℝ := |t| + 2 with hR_def
    have hR : 0 < R := by positivity
    have hpre_s : ∀ ε > 0, ε < 1 → ∀ᶠ n in atTop,
        ∃ sn ∈ Ioo (t - ε) (t + ε),
          t / cn n = (gExt n (sn : ℂ)).re ∧
          (dn n).2.1 ((t / cn n : ℝ) : ℂ) = EI (sn : ℂ) ∧
          (∀ u ∈ Ioo (-R) R, EI (u : ℂ) ≠ η₁ (n + 1)) ∧
          (∀ u ∈ Icc (0 : ℝ) (R - 1), (gExt n (u : ℂ)).re < τn n) ∧
          ((sn < 0 → t / cn n < 0) ∧ (0 < sn → 0 < t / cn n)) := by
      intro ε hε hε1
      have hK_sub : ((↑) : ℝ → ℂ) '' Icc (t - ε) (t + ε) ⊆ Hbar ∩ ball (0 : ℂ) R := by
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨ofReal_mem_Hbar' u, ?_⟩
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hu.1, hu.2, le_abs_self t, neg_abs_le t]
      have hunif := tendstoUniformlyOn_of_compact (hg_lim R hR)
        (isCompact_Icc.image Complex.continuous_ofReal) hK_sub
      filter_upwards [hgExt_props R hR, (Metric.tendstoUniformlyOn_iff.1 hunif) (ε / 2) (half_pos hε)] with n hn hgu
      obtain ⟨_, _, hg_real, hg0, hg_mono, hg_cont, hg_inv, hg_ne1⟩ := hn
      set g : ℝ → ℝ := fun u => (gExt n (u : ℂ)).re
      have hg0_re : g 0 = 0 := by simp [g, hg0]
      have hlo : cn n * g (t - ε) < t := by
        have h1 := hgu ((t - ε : ℝ) : ℂ) ⟨t - ε, ⟨le_rfl, by linarith⟩, rfl⟩
        rw [dist_eq_norm] at h1
        have h2 := Complex.abs_re_le_norm (((t - ε : ℝ) : ℂ) - ((cn n : ℝ) : ℂ) * gExt n ((t - ε : ℝ) : ℂ))
        simp only [sub_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] at h2
        linarith [(abs_lt.1 (lt_of_le_of_lt h2 h1)).1]
      have hhi : t < cn n * g (t + ε) := by
        have h1 := hgu ((t + ε : ℝ) : ℂ) ⟨t + ε, ⟨by linarith, le_rfl⟩, rfl⟩
        rw [dist_eq_norm] at h1
        have h2 := Complex.abs_re_le_norm (((t + ε : ℝ) : ℂ) - ((cn n : ℝ) : ℂ) * gExt n ((t + ε : ℝ) : ℂ))
        simp only [sub_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] at h2
        linarith [(abs_lt.1 (lt_of_le_of_lt h2 h1)).2]
      have hIcc_sub : Icc (t - ε) (t + ε) ⊆ Ioo (-R) R := fun u hu => by
        constructor <;> linarith [hu.1, hu.2, le_abs_self t, neg_abs_le t]
      have hgt_lo : g (t - ε) < t / cn n := (lt_div_iff₀ (hcn_pos n)).2 (by linarith)
      have hgt_hi : t / cn n < g (t + ε) := (div_lt_iff₀ (hcn_pos n)).2 (by linarith)
      obtain ⟨sn, hsn_mem, hsn_eq⟩ := intermediate_value_Ioo (by linarith : t - ε ≤ t + ε)
        (hg_cont.mono hIcc_sub) ⟨hgt_lo, hgt_hi⟩
      have hsn_Ioo : sn ∈ Ioo (-R) R := hIcc_sub (Ioo_subset_Icc_self hsn_mem)
      have hg_lt_τ : ∀ u ∈ Icc (0 : ℝ) (R - 1), g u < τn n := by
        intro u hu
        by_contra hge
        rw [not_lt] at hge
        have hsub0 : Icc 0 u ⊆ Ioo (-R) R := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hu.2]⟩
        obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hu.1 (hg_cont.mono hsub0)
          ⟨by rw [hg0_re]; exact (hτ_pos n).le, hge⟩
        have hinvx := hg_inv x (hsub0 hx)
        change (dn n).2.1 (g x : ℂ) = EI (x : ℂ) at hinvx
        rw [hgx, hτ_inv n] at hinvx
        exact hg_ne1 x (hsub0 hx) hinvx.symm
      refine ⟨sn, hsn_mem, hsn_eq.symm, ?_, hg_ne1, hg_lt_τ, ?_, ?_⟩
      · rw [← hsn_eq]; exact hg_inv sn hsn_Ioo
      · intro hneg
        rw [← hsn_eq, ← hg0_re]
        exact hg_mono hsn_Ioo ⟨by linarith, hR⟩ hneg
      · intro hpos
        rw [← hsn_eq, ← hg0_re]
        exact hg_mono ⟨by linarith, hR⟩ hsn_Ioo hpos
    have hval_const : ∀ᶠ n in atTop, (βn n).fn (t / cn n) = fInf t := by
      by_cases h1 : t < WangWu.chartAL U_dr s
      · obtain ⟨hnotJ, hbeq⟩ := hbadL t h1 htbad
        obtain ⟨δb, hδb, hb_loc⟩ := Metric.eventually_nhds_iff.1 (hb _ hnotJ)
        obtain ⟨δJ, hδJ, hJ_loc⟩ := Metric.isOpen_iff.1 jumps.finite_toSet.isClosed.isOpen_compl _ hnotJ
        set δ₁ := min δb δJ
        have hδ₁ : 0 < δ₁ := lt_min hδb hδJ
        have hEI_re_cont : ContinuousAt (fun u : ℝ => (EI (u : ℂ)).re) t :=
          ((Complex.continuous_re.comp_continuousOn
            (hEI_cont.comp Complex.continuous_ofReal.continuousOn fun u _ => ofReal_mem_Hbar' u)).continuousAt
            Filter.univ_mem)
        obtain ⟨δc, hδc, hδc_map⟩ := Metric.continuousAt_iff.1 hEI_re_cont δ₁ hδ₁
        set ε := min (1 / 2) (min ((WangWu.chartAL U_dr s - t) / 2) δc)
        have hε : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) hδc)
        filter_upwards [hpre_s ε hε (lt_of_le_of_lt (min_le_left _ _) (by norm_num))] with n
          ⟨sn, hsn, _, hinv_eq, _, _, _⟩
        have hsn_lt : sn < WangWu.chartAL U_dr s := by
          have : ε ≤ (WangWu.chartAL U_dr s - t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith [hsn.2]
        obtain ⟨him0, hre_neg⟩ := hreg_L sn hsn_lt
        have hdist_re : dist (EI (sn : ℂ)).re (EI (t : ℂ)).re < δ₁ := by
          refine hδc_map ?_
          rw [Real.dist_eq, abs_lt]
          have : ε ≤ δc := (min_le_right _ _).trans (min_le_right _ _)
          exact ⟨by linarith [hsn.1], by linarith [hsn.2]⟩
        have hnotJ_sn : (EI (sn : ℂ)).re ∉ jumps :=
          hJ_loc (Metric.mem_ball.2 (hdist_re.trans_le (min_le_right _ _)))
        have hnotA : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ∉ η₁ '' Icc 0 (n + 1) ∪ η₂ '' Icc 0 r := by
          rw [hinv_eq]
          rintro (⟨u, _, hu⟩ | ⟨u, _, hu⟩)
          · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu0
            · rw [h0₁] at hu; rw [← hu] at hre_neg; simp at hre_neg
            · have := hH₁ u hu0; rw [hu] at this; linarith [show 0 < (EI (sn : ℂ)).im from this]
          · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu0
            · rw [h0₂] at hu; rw [← hu] at hre_neg; simp at hre_neg
            · have := hH₂ u hu0; rw [hu] at this; linarith [show 0 < (EI (sn : ℂ)).im from this]
        rw [(hβ_unt n (t / cn n) (by rw [hinv_eq]; exact him0) hnotA (by rw [hinv_eq]; exact hnotJ_sn)).2,
          hinv_eq, hb_loc (hdist_re.trans_le (min_le_left _ _))]
        simp only [fInf]; linarith
      · push Not at h1
        have h1' : WangWu.chartAL U_dr s < t := lt_of_le_of_ne h1 htL.symm
        by_cases h2 : t < 0
        · set ε := min (1 / 2) (min ((t - WangWu.chartAL U_dr s) / 2) (-t / 2))
          have hε : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
          filter_upwards [hpre_s ε hε (lt_of_le_of_lt (min_le_left _ _) (by norm_num))] with n
            ⟨sn, hsn, _, hinv_eq, hg_ne1, _, hneg_s, _⟩
          have hsn_Ioo : sn ∈ Ioo (WangWu.chartAL U_dr s) (WangWu.chartAR U_dr s) := by
            have hle1 : ε ≤ (t - WangWu.chartAL U_dr s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
            have hle2 : ε ≤ -t / 2 := (min_le_right _ _).trans (min_le_right _ _)
            exact ⟨by linarith [hsn.1], by linarith [hsn.2, haR_pos]⟩
          have hsn_neg : sn < 0 := by
            have hle2 : ε ≤ -t / 2 := (min_le_right _ _).trans (min_le_right _ _)
            linarith [hsn.2]
          obtain ⟨u, ⟨hu0, hur⟩, hue⟩ := hreg_mid sn hsn_Ioo hsn_neg.ne
          have hH : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ∈ H := by rw [hinv_eq, ← hue]; exact hH₂ u hu0
          have hne2 : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ≠ η₂ r := fun h => by
            rw [hinv_eq, ← hue] at h; exact hur.ne (hinj₂ h)
          have hne1 : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ≠ η₁ (n + 1) := by
            have hε12 : ε ≤ 1 / 2 := min_le_left _ _
            rw [hinv_eq]; exact hg_ne1 sn ⟨by dsimp only [R]; linarith [hsn.1, neg_abs_le t], by dsimp only [R]; linarith [hsn.2, le_abs_self t]⟩
          have hnot_in : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ∉ η₁ '' Icc 0 (n + 1) ∩ η₂ '' Icc 0 r := by
            rintro ⟨⟨s₁, _, hs₁⟩, -⟩
            rw [hinv_eq, ← hue] at hs₁
            rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s₁) with rfl | hs₁0
            · rw [h0₁] at hs₁; have h1 : 0 < (η₂ u).im := hH₂ u hu0; rw [← hs₁] at h1; simp at h1
            · exact hdisj s₁ u hs₁0 hu0 hs₁
          have hmem2 : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ∈ η₂ '' Icc 0 r := by
            rw [hinv_eq]; exact ⟨u, ⟨hu0.le, hur.le⟩, hue⟩
          have hval := ((hβ_ret n (t / cn n) hH hne2 hne1 hnot_in).2.2.1 hmem2).1 (hneg_s hsn_neg)
          rw [hval]
          have hsum0 : ∑ i ∈ Finset.univ.filter (fun i => t < vL i), ρL i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_filter] at hi
            by_contra hne
            linarith [hvL_gap' i hne]
          simp only [fInf, forceBoundaryData, h2, ↓reduceIte, hsum0, add_zero, mul_one, sleLambda]
        · push Not at h2
          have h2' : 0 < t := lt_of_le_of_ne h2 ht0.symm
          by_cases h3 : t < WangWu.chartAR U_dr s
          · set ε := min (1 / 2) (min (t / 2) ((WangWu.chartAR U_dr s - t) / 2))
            have hε : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
            filter_upwards [hpre_s ε hε (lt_of_le_of_lt (min_le_left _ _) (by norm_num))] with n
              ⟨sn, hsn, _, hinv_eq, hg_ne1, _, _, hpos_s⟩
            have hsn_pos : 0 < sn := by
              have hle1 : ε ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
              linarith [hsn.1]
            have hsn_Ioo : sn ∈ Ioo (WangWu.chartAL U_dr s) (WangWu.chartAR U_dr s) := by
              have hle2 : ε ≤ (WangWu.chartAR U_dr s - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
              exact ⟨haL_neg.trans hsn_pos, by linarith [hsn.2]⟩
            obtain ⟨u, ⟨hu0, hur⟩, hue⟩ := hreg_mid sn hsn_Ioo hsn_pos.ne'
            have hH : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ∈ H := by rw [hinv_eq, ← hue]; exact hH₂ u hu0
            have hne2 : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ≠ η₂ r := fun h => by
              rw [hinv_eq, ← hue] at h; exact hur.ne (hinj₂ h)
            have hne1 : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ≠ η₁ (n + 1) := by
              have hε12 : ε ≤ 1 / 2 := min_le_left _ _
              rw [hinv_eq]; exact hg_ne1 sn ⟨by dsimp only [R]; linarith [hsn.1, neg_abs_le t], by dsimp only [R]; linarith [hsn.2, le_abs_self t]⟩
            have hnot_in : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ∉ η₁ '' Icc 0 (n + 1) ∩ η₂ '' Icc 0 r := by
              rintro ⟨⟨s₁, _, hs₁⟩, -⟩
              rw [hinv_eq, ← hue] at hs₁
              rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s₁) with rfl | hs₁0
              · rw [h0₁] at hs₁; have h1 : 0 < (η₂ u).im := hH₂ u hu0; rw [← hs₁] at h1; simp at h1
              · exact hdisj s₁ u hs₁0 hu0 hs₁
            have hmem2 : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ∈ η₂ '' Icc 0 r := by
              rw [hinv_eq]; exact ⟨u, ⟨hu0.le, hur.le⟩, hue⟩
            have hval := ((hβ_ret n (t / cn n) hH hne2 hne1 hnot_in).2.2.1 hmem2).2 (hpos_s hsn_pos)
            rw [hval]
            have hsumR : ∑ j ∈ Finset.univ.filter (fun j : Fin 1 => (![0] : Fin 1 → ℝ) j ≤ t),
                (![0] : Fin 1 → ℝ) j = 0 := Finset.sum_eq_zero fun j _ => by fin_cases j; rfl
            simp only [fInf, forceBoundaryData, not_lt.2 h2'.le, ↓reduceIte, hsumR, add_zero, mul_one, sleLambda]
          · push Not at h3
            have h3' : WangWu.chartAR U_dr s < t := lt_of_le_of_ne h3 htR.symm
            set ε := min (1 / 2) ((t - WangWu.chartAR U_dr s) / 2)
            have hε : 0 < ε := lt_min (by norm_num) (by linarith)
            obtain ⟨T_R, hT_R⟩ := hcutoff R hR
            obtain ⟨N₁, hN₁⟩ := exists_nat_gt (T_R : ℝ)
            filter_upwards [hpre_s ε hε (lt_of_le_of_lt (min_le_left _ _) (by norm_num)),
              eventually_ge_atTop N₁] with n ⟨sn, hsn, htc_eq, hinv_eq, hg_ne1, hg_lt_τ, _⟩ hn₁
            have hsn_gt : WangWu.chartAR U_dr s < sn := by
              have hle : ε ≤ (t - WangWu.chartAR U_dr s) / 2 := min_le_right _ _
              linarith [hsn.1]
            have hε12 : ε ≤ 1 / 2 := min_le_left _ _
            have hsn_Ioo : sn ∈ Ioo (-R) R :=
              ⟨by dsimp only [R]; linarith [hsn.1, neg_abs_le t], by dsimp only [R]; linarith [hsn.2, le_abs_self t]⟩
            obtain ⟨u, hu0, hue⟩ := hreg_R sn hsn_gt
            have hu_le : u ≤ (n + 1 : ℝ≥0) := by
              by_contra hgt
              have hTR_le : T_R ≤ (n + 1 : ℝ≥0) := by
                have h1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁
                have h2 : (T_R : ℝ) ≤ ((n + 1 : ℝ≥0) : ℝ) := by push_cast; linarith
                exact_mod_cast h2
              exact (hT_R sn hsn_Ioo).2 u (hTR_le.trans (le_of_not_ge hgt)) hue.symm
            have hH : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ∈ H := by rw [hinv_eq, ← hue]; exact hH₁ u hu0
            have hne1 : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ≠ η₁ (n + 1) := by
              rw [hinv_eq]; exact hg_ne1 sn hsn_Ioo
            have hmem1 : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ∈ η₁ '' Icc 0 (n + 1) := by
              rw [hinv_eq]; exact ⟨u, ⟨hu0.le, hu_le⟩, hue⟩
            have hnot2 : (dn n).2.1 ((t / cn n : ℝ) : ℂ) ∉ η₂ '' Icc 0 r := by
              rintro ⟨s₂, _, hs₂⟩
              rw [hinv_eq, ← hue] at hs₂
              rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s₂) with rfl | hs₂0
              · rw [h0₂] at hs₂; have h1 : 0 < (η₁ u).im := hH₁ u hu0; rw [← hs₂] at h1; simp at h1
              · exact hdisj u s₂ hu0 hs₂0 hs₂.symm
            have hsn_le_R1 : sn ∈ Icc (0 : ℝ) (R - 1) :=
              ⟨(haR_pos.trans hsn_gt).le, by dsimp only [R]; linarith [hsn.2, le_abs_self t]⟩
            have hlt_τ : t / cn n < τn n := by rw [htc_eq]; exact hg_lt_τ sn hsn_le_R1
            have hval := (hβ_fst n (t / cn n) hH hne1 hmem1 hnot2).1 hlt_τ
            rw [hval, hside_match]
            have hsumR : ∑ j ∈ Finset.univ.filter (fun j : Fin 1 => (![0] : Fin 1 → ℝ) j ≤ t),
                (![0] : Fin 1 → ℝ) j = 0 := Finset.sum_eq_zero fun j _ => by fin_cases j; rfl
            simp only [fInf, forceBoundaryData, not_lt.2 h2'.le, ↓reduceIte, hsumR, add_zero, mul_one, sleLambda]
    exact tendsto_const_nhds.congr' (hval_const.mono fun n hn => hn.symm)
  -- Step 6: Pointwise mean convergence on `U` + test-function DCT + Green-covariance convergence
  have hmean_pt : ∀ z ∈ U, Tendsto (fun n => (βn n).mean ((dn n).1 z)) atTop
      (𝓝 (uInf (φ₀ z) - θ₂ * chiC 2)) := by
    intro z hz
    have hφz_lim : Tendsto (fun n => ((cn n : ℝ) : ℂ) * (dn n).1 z) atTop (𝓝 (φ₀ z)) :=
      (tendstoUniformlyOn_of_compact hφ_lim isCompact_singleton (singleton_subset_iff.2 hz)).tendsto_at rfl
    have hφzH : φ₀ z ∈ H := hφ₀_conf.2.mapsTo hz
    have hpoiss := tendsto_poissonIntegralH_of_ae hφzH hφz_lim hM_nonneg
      (fun n => ((measurable_boundaryWord_fn (βn n)).comp (measurable_id.div_const (cn n))).aestronglyMeasurable)
      hβ_bd hβ_pt_lim
    have hf_meas : AEStronglyMeasurable (forceBoundaryData 2 ρL ![0] vL ![0]) volume := by
      obtain ⟨bw0, -, -, hfn0⟩ := Restart.BoundaryWord.exists_fn_eq_strictMonoOn
        (isPiecewiseConstant_forceBoundaryData 2 ρL ![0] vL ![0])
      refine (measurable_boundaryWord_fn bw0).aestronglyMeasurable.congr ?_
      set J0 : Finset ℝ := Finset.image vL Finset.univ ∪ Finset.image (![0] : Fin 1 → ℝ) Finset.univ ∪ {0}
      have hae0 : ∀ᵐ t ∂volume, t ∉ J0 := by
        rw [ae_iff]; simp only [not_not]; exact J0.countable_toSet.measure_zero volume
      filter_upwards [hae0] with t ht using hfn0 t ht
    obtain ⟨Mf, -, hMf⟩ := exists_bound_of_isPiecewiseConstant
      (isPiecewiseConstant_forceBoundaryData 2 ρL ![0] vL ![0])
    have hf_bd : ∀ᵐ t ∂volume, |forceBoundaryData 2 ρL ![0] vL ![0] t| ≤ Mf := by
      set J0 : Finset ℝ := Finset.image vL Finset.univ ∪ Finset.image (![0] : Fin 1 → ℝ) Finset.univ ∪ {0}
      have hae0 : ∀ᵐ t ∂volume, t ∉ J0 := by
        rw [ae_iff]; simp only [not_not]; exact J0.countable_toSet.measure_zero volume
      filter_upwards [hae0] with t ht using hMf t ht
    show Tendsto (fun n => (βn n).mean ((dn n).1 z)) atTop
      (𝓝 (LocalExt.bheAt 2 ρL ![0] vL ![0] (φ₀ z) - θ₂ * chiC 2))
    rw [bheAt_eq_poissonIntegralH 2 ρL ![0] vL ![0] hφzH,
      ← integral_poissonKernelH_sub_const hφzH hf_meas hf_bd (θ₂ * chiC 2)]
    exact hpoiss.congr fun n =>
      (boundaryWord_mean_eq_scaled_poisson (βn n) (hβ_sort n) (hcn_pos n)
        ((hdn_bij n).2.mapsTo (hUD' n hz))).symm
  have hv_pt : ∀ z ∈ U, Tendsto (fun n => (βn n).mean ((dn n).1 z) - chiC 2 * (dn n).2.2 z)
      atTop (𝓝 (vInf z)) := fun z hz => by
    have hcz : c.1 z ∈ H \ fwdHull W s := by rw [← hfwdHull_eq]; exact hU_c_bij.2.mapsTo hz
    have hvz : vInf z = (uInf (φ₀ z) - θ₂ * chiC 2) - chiC 2 * L₀ z := by
      simp only [vInf, φ₀, L₀, hfwdMap_eq, hlogDeriv_eq _ hcz]
    rw [hvz]
    exact (hmean_pt z hz).sub (tendsto_const_nhds.mul
      ((hlift_unif {z} isCompact_singleton (singleton_subset_iff.2 hz)).tendsto_at rfl))
  refine ⟨hvInf_cont, hvInf_pt, hv_pt, fun φ hφ => ⟨?_, ?_⟩⟩
  · have hK_supp : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
    have hlift_K := hlift_unif (tsupport φ) hK_supp hφ
    obtain ⟨ML, hML⟩ := (hK_supp.image_of_continuousOn (hL₀c.mono hφ)).isBounded.exists_norm_le
    have hmean_bd : ∀ n, ∀ z ∈ U, |(βn n).mean ((dn n).1 z)| ≤ M := fun n z hz => by
      have hzH : (dn n).1 z ∈ H := (hdn_bij n).2.mapsTo (hUD' n hz)
      have hscH : ((cn n : ℝ) : ℂ) * (dn n).1 z ∈ H := by
        show 0 < (((cn n : ℝ) : ℂ) * (dn n).1 z).im
        simp [mul_pos (hcn_pos n) (show 0 < ((dn n).1 z).im from hzH)]
      rw [boundaryWord_mean_eq_scaled_poisson (βn n) (hβ_sort n) (hcn_pos n) hzH]
      calc |∫ t, poissonKernelH (((cn n : ℝ) : ℂ) * (dn n).1 z) t * (βn n).fn (t / cn n)|
          = ‖∫ t, poissonKernelH (((cn n : ℝ) : ℂ) * (dn n).1 z) t * (βn n).fn (t / cn n)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ t, ‖poissonKernelH (((cn n : ℝ) : ℂ) * (dn n).1 z) t * (βn n).fn (t / cn n)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t, poissonKernelH (((cn n : ℝ) : ℂ) * (dn n).1 z) t * M := by
            refine MeasureTheory.integral_mono_ae ?_
              ((integrable_poissonKernelH hscH).mul_const M) ?_
            · refine ((integrable_poissonKernelH hscH).mul_const M).mono' ?_ ?_
              · exact ((continuous_poissonKernelH hscH).measurable.aestronglyMeasurable.mul
                  ((measurable_boundaryWord_fn (βn n)).comp (measurable_id.div_const (cn n))).aestronglyMeasurable).norm
              · filter_upwards [hβ_bd n] with t ht
                rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelH_nonneg hscH t)]
                exact mul_le_mul_of_nonneg_left ht (poissonKernelH_nonneg hscH t)
            · filter_upwards [hβ_bd n] with t ht
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelH_nonneg hscH t)]
              exact mul_le_mul_of_nonneg_left ht (poissonKernelH_nonneg hscH t)
        _ = M := by
            rw [MeasureTheory.integral_mul_const, integral_poissonKernelH hscH, one_mul]
    set bound : ℂ → ℝ := fun z => (M + |chiC 2| * (ML + 1)) * |φ z|
    have hbound_int : Integrable bound volume :=
      (φ.continuous.abs.integrable_of_hasCompactSupport (φ.hasCompactSupport.comp_left abs_zero)).const_mul _
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun n => ?_
      have hcont_n : Continuous (fun z => ((βn n).mean ((dn n).1 z) - chiC 2 * (dn n).2.2 z) * φ z) := by
        refine continuous_mul_of_tsupport_subset (hU_eq' ▸ hUo) ?_ φ hφ
        have hbm : ContinuousOn (fun z => (βn n).mean ((dn n).1 z)) U :=
          (LocalExt.continuousOn_of_isBoundedHarmonicExtension
            ((βn n).isBoundedHarmonicExtension_mean (hβ_sort n))).comp
            ((hdn_bij n).1.continuousOn.mono (hUD' n))
            (fun z hz => (hdn_bij n).2.mapsTo (hUD' n hz))
        exact hbm.sub (continuousOn_const.mul (((hdn_ret n).continuousOn_lift h0₂').mono (hUD' n)))
      exact hcont_n.aestronglyMeasurable
    · filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hlift_K) 1 one_pos] with n hln
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · have hzU : z ∈ U := hφ hz
        have h1 : |(dn n).2.2 z| ≤ ML + 1 := by
          have hd1 : |L₀ z - (dn n).2.2 z| < 1 := by simpa [Real.dist_eq] using hln z hz
          have hd2 : |L₀ z| ≤ ML := by simpa [Real.norm_eq_abs] using hML (L₀ z) ⟨z, hz, rfl⟩
          exact abs_le.2 ⟨by linarith [(abs_lt.1 hd1).2, (abs_le.1 hd2).1],
            by linarith [(abs_lt.1 hd1).1, (abs_le.1 hd2).2]⟩
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc |(βn n).mean ((dn n).1 z) - chiC 2 * (dn n).2.2 z|
            ≤ |(βn n).mean ((dn n).1 z)| + |chiC 2 * (dn n).2.2 z| := abs_sub _ _
          _ = |(βn n).mean ((dn n).1 z)| + |chiC 2| * |(dn n).2.2 z| := by rw [abs_mul]
          _ ≤ M + |chiC 2| * (ML + 1) := by
              linarith [hmean_bd n z hzU, mul_le_mul_of_nonneg_left h1 (abs_nonneg (chiC 2))]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero]
        simp only [bound, image_eq_zero_of_notMem_tsupport hz, abs_zero, mul_zero, le_rfl]
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · have hzU : z ∈ U := hφ hz
        have hcz : c.1 z ∈ H \ fwdHull W s := by rw [← hfwdHull_eq]; exact hU_c_bij.2.mapsTo hzU
        have hvz : vInf z = (uInf (φ₀ z) - θ₂ * chiC 2) - chiC 2 * L₀ z := by
          simp only [vInf, φ₀, L₀, hfwdMap_eq, hlogDeriv_eq _ hcz]
        rw [hvz]
        exact ((hmean_pt z hzU).sub (tendsto_const_nhds.mul (hlift_K.tendsto_at hz))).mul_const (φ z)
      · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, tendsto_const_nhds]
  · have hK_r : IsCompact (η₂ '' Icc 0 r) := isCompact_Icc.image hc₂
    have hDV : ∀ n : ℕ, activeDomain η₁ (n + 1) η₂ r ⊆ H \ (η₁ '' Icc 0 (n + 1 : ℝ≥0) ∪ η₂ '' Icc 0 r) :=
      fun n z hz => hz.1
    have hDcl : ∀ n : ℕ, closure (activeDomain η₁ (n + 1) η₂ r) ∩
        (H \ (η₁ '' Icc 0 (n + 1 : ℝ≥0) ∪ η₂ '' Icc 0 r)) ⊆ activeDomain η₁ (n + 1) η₂ r := fun n => by
      have hK_n : IsCompact (Restart.prefixSet η₁ (n + 1) η₂ r) :=
        (isCompact_Icc.image hc₁).union hK_r
      obtain ⟨R0, -, -, hEq⟩ := HalfPlaneSep.exists_H_diff_fillH_eq hK_n.isClosed hK_n.isBounded
      rw [Restart.activeDomain_eq hK_n.isClosed, hEq]
      intro z ⟨hzcl, hzV⟩
      exact mem_connectedComponentIn_of_mem_closure (QuantumZipper.isOpen_H.sdiff hK_n.isClosed) hzcl hzV
    exact tendsto_zeroGFFTestCov_clopen hc₁ htr₁ hK_r hDo hDV hDcl (hU_eq' ▸ hUo) (hU_eq' ▸ hUW) (hU_eq' ▸ hUcl)
      hUD' hφ

end IGBlueprint.Lib.N14_3Strict
