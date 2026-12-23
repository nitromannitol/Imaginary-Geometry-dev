import IGBlueprint.Lib.N22_1FinGreenB
import IGBlueprint.Lib.N22_1FinRs
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N21_2FinMod
import IGBlueprint.Lib.N25_2GffLaw

/-!
# Node 27.1: zero-one law for shrinking caps

An event of a free field that can be read, for every `n`, in the window `O n`, where the windows
leave every compact subset of the domain, has probability zero or one (`gff_zero_one`). Hence
nonnegative readings `q n` in `O n` with means bounded below have an infinite sum almost surely
(`ae_tsum_eq_top`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB QuantumZipper IGBlueprint.Lib.N22_1Fin

variable {U : Window} {m : ℂ → ℝ} {μ : Measure (Fld U)}

/-- The test function `-Δθ/2π` as a test of `U`. -/
def lapU (θ : zsSub (U : Set ℂ)) : Test U :=
  ⟨lapT θ, (lapT θ).contDiff, (lapT θ).hasCompactSupport, (lapT_tsupport θ).trans θ.2.2.2⟩

/-- A test of `U` as a test of the plane. -/
def toC (φ : Test U) : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩

/-- the centred reading -/
def ctr (m : ℂ → ℝ) (φ : Test U) (h : Fld U) : ℝ := h φ - ∫ z, m z * φ z

theorem ctr_sub (hm : LocallyIntegrableOn m (points U)) (φ ψ : Test U) (h : Fld U) :
    ctr m (φ - ψ) h = ctr m φ h - ctr m ψ h := by
  unfold ctr
  rw [← N25_2.regular_apply hm, ← N25_2.regular_apply hm, ← N25_2.regular_apply hm, map_sub,
    map_sub]
  ring

section Law

variable (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
  (hm : LocallyIntegrableOn m (points U)) (hμ : GFF μ id m)
include hU hUne hμ

theorem cov_lap (φ : Test U) (θ : zsSub (U : Set ℂ)) :
    cov[ctr m φ, ctr m (lapU θ); μ] = ∫ z, θ.1 z * φ z := by
  have h1 := hμ.2.2.covariance_eq (lapU θ) φ
  rw [covariance_comm] at h1
  refine h1.trans ?_
  exact gc_lap (anch_of_adm hU hUne) hUne θ (toC φ)

omit hU hUne in
theorem aem_ctr (φ : Test U) : Measurable (ctr (U := U) m φ) := hμ.2.2.measurable φ

omit hU hUne in
theorem var_ctr (φ : Test U) : Var[ctr m φ; μ] = greenCov (points U) φ φ := by
  have h1 : HasGaussianLaw (ctr m φ) μ := hμ.2.2.gaussian.hasGaussianLaw_eval φ
  rw [← covariance_self h1.aemeasurable]
  exact hμ.2.2.covariance_eq φ φ

/-- An event read in a window missed by `θ` is independent of the reading of `-Δθ/2π`. -/
theorem indep_lap {O : Window} (hO : O ≤ U) (θ : zsSub (U : Set ℂ))
    (hθ : ∀ z ∈ points O, θ.1 z = 0) {C : Set (Fld O)} (hC : MeasurableSet C) :
    ∫ h, (restrictField O ⁻¹' C).indicator (fun _ => (1 : ℂ)) h * cis (ctr m (lapU θ) h) ∂μ =
      (∫ h, (restrictField O ⁻¹' C).indicator (fun _ => (1 : ℂ)) h ∂μ) *
        ∫ h, cis (ctr m (lapU θ) h) ∂μ := by
  have hG := hμ.2.2.gaussian
  let X : Test O → Fld U → ℝ := fun χ => ctr m (asTest U χ)
  let Y : Unit → Fld U → ℝ := fun _ => ctr m (lapU θ)
  have hXY : IsGaussianProcess (Sum.elim X Y) μ := by
    have := hG.comp_right (Sum.elim (fun χ : Test O => asTest U χ) fun _ : Unit => lapU θ)
    refine this.congr fun t => ?_
    cases t <;> exact Eventually.of_forall fun _ => rfl
  have hi := hXY.indepFun_of_covariance_eq_zero (fun s => (aem_ctr hμ _).aemeasurable)
    (fun t => (aem_ctr hμ _).aemeasurable) fun χ _ => by
      show cov[ctr m (asTest U χ), ctr m (lapU θ); μ] = 0
      rw [cov_lap hU hUne hμ]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      show θ.1 z * asTest U χ z = 0
      rw [N4_7.asTest_apply hO χ z]
      by_cases hz : z ∈ points O
      · rw [hθ z hz, zero_mul]
      · rw [show χ z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (χ.tsupport_subset h),
          mul_zero]
  -- the restriction is a function of the readings `X`
  obtain ⟨C', hC', rfl⟩ : ∃ C' : Set (Test O → ℝ), MeasurableSet C' ∧
      (fun k : Fld O => fun χ => k χ) ⁻¹' C' = C := hC
  let sh : (Test O → ℝ) → Test O → ℝ := fun x χ => x χ + ∫ z, m z * asTest U χ z
  have hsh : Measurable sh := measurable_pi_iff.2 fun χ => (measurable_pi_apply χ).add_const _
  have hset : (restrictField O : Fld U → Fld O) ⁻¹' ((fun k : Fld O => fun χ => k χ) ⁻¹' C') =
      (fun h χ => X χ h) ⁻¹' (sh ⁻¹' C') := by
    ext h
    have : (fun χ : Test O => restrictField O h χ) = sh fun χ => X χ h := by
      funext χ
      show restrictField O h χ = h (asTest U χ) - _ + _
      rw [N2_3R.restrictField_apply hO, sub_add_cancel]
    show (fun χ : Test O => restrictField O h χ) ∈ C' ↔ sh (fun χ => X χ h) ∈ C'
    rw [this]
  rw [hset]
  have hF : Measurable ((sh ⁻¹' C').indicator fun _ => (1 : ℂ)) :=
    measurable_const.indicator (hsh hC')
  have hE : Measurable fun y : Unit → ℝ => cis (y ()) :=
    N22_1Fin.continuous_cis.measurable.comp (measurable_pi_apply ())
  have h2 := hi.comp hF hE
  have h3 := h2.integral_mul_eq_mul_integral
    (hF.comp (measurable_pi_iff.2 fun χ => aem_ctr hμ _)).aestronglyMeasurable
    (hE.comp (measurable_pi_iff.2 fun _ => aem_ctr hμ _)).aestronglyMeasurable
  exact h3

/-- An event which can be read near the boundary only. -/
def Escapes (μ : Measure (Fld U)) (S : Set (Fld U)) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∃ O : Window, O ≤ U ∧ Disjoint K (points O) ∧
    ∃ C : Set (Fld O), MeasurableSet C ∧ S =ᵐ[μ] restrictField O ⁻¹' C

omit hU hUne hμ in
theorem cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  have e : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    simp only [N26_1Fin.cis_eq_exp]
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [e, norm_mul, N22_1Fin.norm_cis, one_mul]
  exact h

include hm in
/-- Readings of close tests are close in mean. -/
theorem mean_close (φ : Test U) {ε : ℝ} (hε : 0 < ε) : ∃ θ : zsSub (U : Set ℂ),
    ∫ h, ‖cis (ctr m φ h) - cis (ctr m (lapU θ) h)‖ ∂μ ≤ ε := by
  have := hμ.1
  have hA := anch_of_adm hU hUne
  obtain ⟨θ, hθ⟩ := exists_grad_approx hA (rz U (toC φ)) hε
  refine ⟨θ, ?_⟩
  set X := ctr m (φ - lapU θ) with hX
  have hG : HasGaussianLaw X μ := hμ.2.2.gaussian.hasGaussianLaw_eval (φ - lapU θ)
  have hL : MemLp X 2 μ := hG.memLp_two
  have hv : ∫ h, X h ^ 2 ∂μ ≤ ε ^ 2 := by
    have h0 : ∫ h, X h ∂μ = 0 := hμ.2.2.centered _
    have h1 : Var[X; μ] = greenCov (points U) (φ - lapU θ) (φ - lapU θ) := var_ctr hμ _
    rw [variance_of_integral_eq_zero hG.aemeasurable h0] at h1
    rw [h1]
    have h2 : greenCov (points U) (φ - lapU θ) (φ - lapU θ) =
        ‖rz U (toC φ) - gradLin U θ‖ ^ 2 := gc_sub_lap hA hUne (toC φ) θ
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) hθ.le 2
  have hmono : ∫ h, ‖cis (ctr m φ h) - cis (ctr m (lapU θ) h)‖ ∂μ ≤ ∫ h, |X h| ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hL.integrable one_le_two).abs (Eventually.of_forall fun h => ?_)
    show _ ≤ |X h|
    rw [hX, ctr_sub hm]
    exact cis_sub_le _ _
  refine hmono.trans ?_
  have h3 : (∫ h, |X h| ∂μ) ^ 2 ≤ ∫ h, |X h| ^ 2 ∂μ := by
    have h4 : MemLp (fun h => |X h|) 2 μ := hL.abs
    have h5 := variance_nonneg (fun h => |X h|) μ
    rw [variance_eq_sub h4] at h5
    have h6 : ∫ h, |X h| ^ 2 ∂μ = μ[(fun h => |X h|) ^ 2] := rfl
    rw [h6]; linarith
  simp only [sq_abs] at h3
  exact abs_le_of_sq_le_sq' (h3.trans hv) hε.le |>.2

include hm in
theorem tail_char {S : Set (Fld U)} (hSm : MeasurableSet S) (hS : Escapes μ S) (φ : Test U) :
    ∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m φ h) ∂μ =
      (∫ h, S.indicator (fun _ => (1 : ℂ)) h ∂μ) * ∫ h, cis (ctr m φ h) ∂μ := by
  have := hμ.1
  have hcm : ∀ ψ : Test U, Measurable fun h : Fld U => cis (ctr m ψ h) := fun ψ =>
    N22_1Fin.continuous_cis.measurable.comp (aem_ctr hμ ψ)
  have hci : ∀ ψ : Test U, Integrable (fun h : Fld U => cis (ctr m ψ h)) μ := fun ψ =>
    Integrable.of_bound (hcm ψ).aestronglyMeasurable 1
      (Eventually.of_forall fun h => (N22_1Fin.norm_cis _).le)
  have hSb : ∀ h, ‖S.indicator (fun _ => (1 : ℂ)) h‖ ≤ 1 := fun h => by
    by_cases hh : h ∈ S
    · rw [indicator_of_mem hh, norm_one]
    · rw [indicator_of_notMem hh, norm_zero]; exact zero_le_one
  have hSs : Measurable (S.indicator fun _ : Fld U => (1 : ℂ)) := measurable_const.indicator hSm
  have hsi : ∀ ψ : Test U, Integrable (fun h => S.indicator (fun _ => (1 : ℂ)) h *
      cis (ctr m ψ h)) μ := fun ψ =>
    (hci ψ).bdd_mul hSs.aestronglyMeasurable (Eventually.of_forall hSb)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨θ, hθ⟩ := mean_close hU hUne hm hμ φ (half_pos hε)
  obtain ⟨O, hO, hd, C, hC, he⟩ := hS (tsupport θ.1) θ.2.2.1 θ.2.2.2
  have hind := indep_lap hU hUne hμ hO θ
    (fun z hz => image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hd h hz) hC
  have hie : (S.indicator fun _ : Fld U => (1 : ℂ)) =ᵐ[μ]
      (restrictField O ⁻¹' C).indicator fun _ => (1 : ℂ) := indicator_ae_eq_of_ae_eq_set he
  have hind' : ∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m (lapU θ) h) ∂μ =
      (∫ h, S.indicator (fun _ => (1 : ℂ)) h ∂μ) * ∫ h, cis (ctr m (lapU θ) h) ∂μ := by
    rw [integral_congr_ae hie, ← hind]
    exact integral_congr_ae (hie.mono fun h hh => congrArg (· * cis (ctr m (lapU θ) h)) hh)
  set D := fun h => ‖cis (ctr m φ h) - cis (ctr m (lapU θ) h)‖ with hD
  have hDi : Integrable D μ := ((hci φ).sub (hci _)).norm
  have h1 : ‖∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m φ h) ∂μ -
      ∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m (lapU θ) h) ∂μ‖ ≤ ε / 2 := by
    rw [← integral_sub (hsi _) (hsi _)]
    refine (norm_integral_le_of_norm_le hDi (Eventually.of_forall fun h => ?_)).trans hθ
    rw [← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hSb h)
  have h2 : ‖∫ h, cis (ctr m (lapU θ) h) ∂μ - ∫ h, cis (ctr m φ h) ∂μ‖ ≤ ε / 2 := by
    rw [← integral_sub (hci _) (hci _)]
    refine (norm_integral_le_of_norm_le hDi (Eventually.of_forall fun h => ?_)).trans hθ
    rw [norm_sub_rev]
  have h3 : ‖∫ h, S.indicator (fun _ => (1 : ℂ)) h ∂μ‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hSb)).trans ?_
    simp
  rw [dist_eq_norm]
  calc _ = ‖(∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m φ h) ∂μ -
        ∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m (lapU θ) h) ∂μ) +
        (∫ h, S.indicator (fun _ => (1 : ℂ)) h ∂μ) *
          (∫ h, cis (ctr m (lapU θ) h) ∂μ - ∫ h, cis (ctr m φ h) ∂μ)‖ := by
        rw [hind']; congr 1; ring
    _ ≤ ε / 2 + 1 * (ε / 2) := by
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_mul]
        exact mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
    _ = ε := by ring

include hm in
/-- **Zero-one law.** An event which can be read near the boundary only is trivial. -/
theorem gff_zero_one {S : Set (Fld U)} (hSm : MeasurableSet S) (hS : Escapes μ S) :
    μ S = 0 ∨ μ S = 1 := by
  have := hμ.1
  have hne : μ S ≠ ⊤ := measure_ne_top _ _
  have : IsFiniteMeasure (μ S • μ) := ⟨by
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact measure_lt_top _ _⟩
  have he : μ.restrict S = μ S • μ := by
    refine N21_2Fin.finite_law_fld fun φ => ?_
    have h1 : ∀ h : Fld U, cis (h φ) = cis (∫ z, m z * φ z) * cis (ctr m φ h) := fun h => by
      simp only [N26_1Fin.cis_eq_exp, ctr]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 := tail_char hU hUne hm hμ hSm hS φ
    have h3 : ∫ h, S.indicator (fun _ => (1 : ℂ)) h ∂μ = ((μ S).toReal : ℂ) := by
      rw [integral_indicator hSm, integral_const, measureReal_restrict_apply_univ,
        Complex.real_smul, mul_one]; rfl
    have h4 : ∫ h in S, cis (ctr m φ h) ∂μ =
        ∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m φ h) ∂μ := by
      rw [← integral_indicator hSm]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      by_cases hh : h ∈ S <;> simp [indicator, hh]
    rw [integral_smul_measure]
    simp only [h1]
    rw [integral_const_mul, integral_const_mul, h4, h2, h3, Complex.real_smul]
    ring
  have h5 := congrArg (fun ν : Measure (Fld U) => ν S) he
  simp only [Measure.restrict_apply hSm, inter_self, Measure.smul_apply, smul_eq_mul] at h5
  rcases eq_or_ne (μ S) 0 with h0 | h0
  · exact Or.inl h0
  · right
    have h6 : μ S * μ S = μ S * 1 := by rw [mul_one]; exact h5.symm
    exact (ENNReal.mul_right_inj h0 hne).1 h6

end Law

section Sum

theorem restrict_twice {O W : Window} (hOW : O ≤ W) (hW : W ≤ U) (h : Fld U) :
    restrictField O (restrictField W h) = restrictField O h := by
  refine DFunLike.ext _ _ fun χ => ?_
  rw [N2_3R.restrictField_apply hOW, N2_3R.restrictField_apply hW,
    N2_3R.restrictField_apply (hOW.trans hW)]
  congr 1
  refine DFunLike.ext _ _ fun z => ?_
  rw [N4_7.asTest_apply hW, N4_7.asTest_apply hOW, N4_7.asTest_apply (hOW.trans hW)]

/-- the union of the late windows -/
def lateWin (O : ℕ → Window) (N : ℕ) : Window := ⨆ n, O (n + N)

theorem le_lateWin (O : ℕ → Window) (N n : ℕ) : O (n + N) ≤ lateWin O N :=
  le_iSup (fun n => O (n + N)) n

theorem tsum_top_shift {f : ℕ → ℝ≥0∞} (hf : ∀ n, f n ≤ 1) (N : ℕ) :
    ∑' n, f (n + N) = ⊤ ↔ ∑' n, f n = ⊤ := by
  have h : ∑ i ∈ Finset.range N, f i + ∑' i, f (i + N) = ∑' i, f i :=
    Summable.sum_add_tsum_nat_add' (f := f) (k := N) ENNReal.summable
  have hfin : ∑ i ∈ Finset.range N, f i ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hf i)
  rw [← h, ENNReal.add_eq_top]
  exact ⟨Or.inr, fun h => h.resolve_left hfin⟩

theorem measurable_tsum_restrict {W : Window} {O : ℕ → Window} (hO : ∀ n, O n ≤ W)
    {g : ∀ n, Fld (O n) → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) :
    Measurable fun k : Fld W => ∑' n, g n (restrictField (O n) k) :=
  Measurable.tsum fun n => (hg n).comp (N2_3R.measurable_restrictField (hO n))

/-- **Readings in shrinking caps.** If the caps leave every compact subset of the domain and the
means of the readings are bounded below, the readings have infinite sum almost surely. -/
theorem ae_tsum_eq_top (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hm : LocallyIntegrableOn m (points U)) (hμ : GFF μ id m) {O : ℕ → Window}
    (hO : ∀ n, O n ≤ U)
    (hesc : ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∃ N, ∀ n ≥ N, Disjoint K (points (O n)))
    {g : ∀ n, Fld (O n) → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) (hg1 : ∀ n k, g n k ≤ 1)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hlow : ∀ n, c ≤ ∫⁻ h, g n (restrictField (O n) h) ∂μ) :
    ∀ᵐ h ∂μ, ∑' n, g n (restrictField (O n) h) = ⊤ := by
  have := hμ.1
  let F : Fld U → ℝ≥0∞ := fun h => ∑' n, g n (restrictField (O n) h)
  have hF : Measurable F := measurable_tsum_restrict hO hg
  have hS : MeasurableSet {h | F h = ⊤} := hF (measurableSet_singleton _)
  have hE : Escapes μ {h | F h = ⊤} := fun K hK hKU => by
    obtain ⟨N, hN⟩ := hesc K hK hKU
    refine ⟨lateWin O N, iSup_le fun n => hO _, ?_, ?_⟩
    · refine Set.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨n, hn⟩ := Opens.mem_iSup.1 (show z ∈ (⨆ n, O (n + N) : Opens ℂ) from hz')
      exact Set.disjoint_left.1 (hN (n + N) (Nat.le_add_left _ _)) hz hn
    · refine ⟨{k | ∑' n, g (n + N) (restrictField (O (n + N)) k) = ⊤},
        (measurable_tsum_restrict (le_lateWin O N) fun n => hg _) (measurableSet_singleton _),
        Eventually.of_forall fun h => ?_⟩
      show (∑' n, g n (restrictField (O n) h) = ⊤) = _
      refine propext ?_
      rw [← tsum_top_shift (fun n => hg1 n _) N]
      show _ ↔ ∑' n, g (n + N) (restrictField (O (n + N)) (restrictField (lateWin O N) h)) = ⊤
      simp only [restrict_twice (le_lateWin O N _) (iSup_le fun n => hO _ : lateWin O N ≤ U)]
  rcases gff_zero_one hU hUne hm hμ hS hE with h0 | h1
  · exfalso
    -- the readings would tend to zero
    have h2 : ∀ᵐ h ∂μ, Tendsto (fun n => g n (restrictField (O n) h)) atTop (𝓝 0) := by
      have : ∀ᵐ h ∂μ, F h ≠ ⊤ := by rw [ae_iff]; simpa using h0
      filter_upwards [this] with h hh
      exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hh
    have h3 := tendsto_lintegral_of_dominated_convergence (μ := μ) (fun _ => 1)
      (fun n => (hg n).comp (N2_3R.measurable_restrictField (hO n)))
      (fun n => Eventually.of_forall fun h => hg1 n _) (by simp) h2
    rw [lintegral_zero] at h3
    exact hc (le_antisymm (ge_of_tendsto' h3 hlow) bot_le)
  · have : ∀ᵐ h ∂μ, h ∈ {h | F h = ⊤} := (mem_ae_iff_prob_eq_one hS).2 h1
    exact this

end Sum

end IGBlueprint.Lib.N27_1Fin
