import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N30_4FinEne
import IGBlueprint.Lib.N30_4FinEneMem
import IGBlueprint.Lib.N30_4FinRing
import IGBlueprint.Lib.N30_2EventLocalizedMean
import IGBlueprint.Lib.N30_2SplitConditional
import IGBlueprint.Lib.N30_2CountableCutoffs
import IGBlueprint.Lib.N30_2EnergyTestFamily
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N26_2Hvalue

/-!
# IG IV, Theorem 1.7: the outer boundary values off a relatively closed set

A split mean off a relatively closed set `K` of a proper domain `U` has the outer boundary values
of `U`: cut away from a neighbourhood of `K`, the mean minus `m` is in the Dirichlet space of the
complement. No estimate of the Green function is used: the cut conditional mean of the zero-boundary
field is an element of the energy space of `U`, one event and one cutoff at a time, and the cutoffs
and events are countably many.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N26_1Fin QuantumZipper QuantumZipper.K3 LQGMetric
  LQGMetric.MarkovZB LQGMetric.MarkovHarm
open N30_2MultiplierRiesz N30_2CompletedMultiplier N30_2PlateProjection N30_2AmbientCov N30_2EnergyTesting
open N30_2CountableCutoffs N30_4FinEne

/-- A function harmonic on `V` integrates to zero against `-Δf/2π` when `f` is supported in `V`. -/
private theorem integral_harmonic_cmTest {U V : Window} {u : ℂ → ℝ} (hu : Harmonic (points V) u)
    (f : zsSub (U : Set ℂ)) (hf : tsupport f.1 ⊆ points V) : ∫ z, u z * cmTestOn f z = 0 := by
  have h0 := LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic V.isOpen hu (f := f.1)
    (f.2.1.of_le (WithTop.coe_le_coe.2 le_top)) f.2.2.1 hf
  have e : (fun z => u z * cmTestOn f z) =
      fun z => -(2 * π)⁻¹ * (u z * Laplacian.laplacian f.1 z) := by
    funext z
    rw [cmTestOn_apply, cmTest_apply]
    show u z * (-(2 * π)⁻¹ * Laplacian.laplacian f.1 z) = _
    ring
  rw [e, integral_const_mul, h0, mul_zero]

/-- The pairing of `T - m` with a test supported where `T` is the function `k`. -/
private theorem sub_regular_eval {U V : Window} (hVU : V ≤ U) {m k : ℂ → ℝ} {T : Fld U}
    (hm : Harmonic (points U) m) (hk : Harmonic (points V) k) (hT : Represents T (points V) k)
    (ρ : Test U) (hρ : tsupport (ρ : ℂ → ℝ) ⊆ points V) :
    T ρ - regular U m ρ = ∫ z, (k z - m z) * ρ z := by
  have hmc : ContinuousOn m (points U) := fun z hz => (hm z hz).1.continuousAt.continuousWithinAt
  have hkc : ContinuousOn k (points V) := fun z hz => (hk z hz).1.continuousAt.continuousWithinAt
  let ρV : Test V := ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, hρ⟩
  have i1 : Integrable fun z => k z * ρ z := N30_2EnergyLocalRep.integrable_mul_test (U := V) hkc ρV
  have i2 : Integrable fun z => m z * ρ z :=
    N30_2EnergyLocalRep.integrable_mul_test (U := V) (hmc.mono hVU) ρV
  rw [hT ρ hρ, N25_2.regular_apply (hmc.locallyIntegrableOn U.isOpen.measurableSet),
    ← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ring

theorem offOuter_of_splitMean_closed {U : Window} {m : ℂ → ℝ} (hU : Greenian U) (_hUt : U ≠ ⊤)
    (hm : Harmonic (points U) m) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h M : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m)) {X : Type} [MeasurableSpace X] {S : Ω → X}
    {A : Ω → Window} (hM : SplitMean (Background.proper U m) P (readSigma P S) h A M) {K : Ω → Set ℂ}
    (hK : ∀ᵐ x ∂P, K x ⊆ points U ∧ points (A x) = points U \ K x) :
    ∀ᵐ x ∂P, offOuter U m (K x) (M x) := by
  have hUadm : ZBAdmissible U := hU.2
  have hne : (U : Set ℂ).Nonempty := hU.1
  have hmc : ContinuousOn m (points U) := fun z hz => (hm z hz).1.continuousAt.continuousWithinAt
  have hml : LocallyIntegrableOn m (points U) := hmc.locallyIntegrableOn U.isOpen.measurableSet
  have hG : readSigma P S ≤ ‹MeasurableSpace Ω› := N42_1Fin.readSigma_le S
  obtain ⟨hRA, hMm, hRM, hharm, hGG⟩ := hM
  have hAle : ∀ᵐ x ∂P, A x ≤ U := hK.mono fun x hx =>
    show points (A x) ⊆ points U by rw [hx.2]; exact sdiff_subset
  -- the zero-boundary part of a measurable version of the field
  obtain ⟨h₁, hh₁m, hae⟩ := hh.1
  have hlaw : P.map h₁ = (gffLaw U m).map id := by
    rw [Measure.map_id, ← hh.2]
    exact (Measure.map_congr hae).symm
  have hgff : GFF P h₁ m :=
    N22_1Fin.gff_map hml (N25_2.gff_gffLaw hUadm hml) inferInstance hh₁m hlaw
  have hZ : IsZeroBoundaryGFF U (fun x => h₁ x - regular U m) P := ((N25_2.gff_iff hml).1 hgff).2.2
  -- the conditional mean of the zero-boundary part
  have hcond : ∀ φ : Test U, condExp (readSigma P S) P (fun x => (h₁ x - regular U m) φ)
      =ᵐ[P] fun x => M x φ - regular U m φ := by
    intro φ
    have hYm : AEMeasurable (fun x => (h x - M x) φ) P :=
      ((measurable_distOn_apply φ).comp_aemeasurable ⟨h₁, hh₁m, hae⟩).sub
        ((measurable_distOn_apply φ).comp_aemeasurable hMm)
    obtain ⟨hYi, hY0⟩ := N30_2SplitConditional.residual_condExp_zero hUadm hG hAle
      (Y := fun x => h x - M x) hGG φ hYm
    obtain ⟨g, hg, hgM⟩ := N30_2KnownMean.exists_measurable_of_known_cuts (P := P) (G := readSigma P S)
      (M := fun x => M x φ) (fun q => hRM.2 {T : Fld U | T φ < (q : ℝ)}
        (measurableSet_lt (measurable_distOn_apply φ) measurable_const))
    have hMS : AEStronglyMeasurable[readSigma P S] (fun x => M x φ) P := ⟨g, hg.stronglyMeasurable, hgM⟩
    have hwi : Integrable (fun x => (h₁ x - regular U m) φ) P :=
      (N30_2ZeroBoundaryIso.memLp_eval hZ φ).integrable one_le_two
    have hMi : Integrable (fun x => M x φ) P := by
      refine ((hwi.add (integrable_const (regular U m φ))).sub hYi).congr ?_
      filter_upwards [hae] with x hx
      show (h₁ x φ - regular U m φ) + regular U m φ - (h x φ - M x φ) = M x φ
      rw [hx]
      ring
    have e : (fun x => (h₁ x - regular U m) φ) =ᵐ[P]
        (fun x => M x φ - regular U m φ) + fun x => (h x - M x) φ := by
      filter_upwards [hae] with x hx
      show h₁ x φ - regular U m φ = (M x φ - regular U m φ) + (h x φ - M x φ)
      rw [hx]
      ring
    have hDi : Integrable (fun x => M x φ - regular U m φ) P := hMi.sub (integrable_const _)
    refine (condExp_congr_ae e).trans ((condExp_add hDi hYi _).trans ?_)
    have hD := condExp_of_aestronglyMeasurable' hG (hMS.sub aestronglyMeasurable_const) hDi
    filter_upwards [hD, hY0] with x h1 h2
    have h3 : condExp (readSigma P S) P (fun x => M x φ - regular U m φ) x = M x φ - regular U m φ := h1
    rw [Pi.add_apply, h3, h2, Pi.zero_apply, add_zero]
  -- countably many cutoffs
  let ψ (j : CutoffIdx × Bool) : ℂ → ℝ :=
    if j.2 then fun z => 1 - (fixedCutoff j.1).ψ z else (fixedCutoff j.1).ψ
  have hψs : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ j) := by
    rintro ⟨i, b⟩
    cases b
    · exact (fixedCutoff i).smooth
    · exact contDiff_const.sub (fixedCutoff i).smooth
  have hψc : ∀ j, HasCompactSupport (fderiv ℝ (ψ j)) := by
    rintro ⟨i, b⟩
    cases b
    · exact (fixedCutoff i).gradCompact
    · have e : fderiv ℝ (fun z => 1 - (fixedCutoff i).ψ z) = fun z => -(fderiv ℝ (fixedCutoff i).ψ z) :=
        funext fun z => fderiv_const_sub (1 : ℝ)
      show HasCompactSupport (fderiv ℝ fun z => 1 - (fixedCutoff i).ψ z)
      rw [e]
      exact (fixedCutoff i).gradCompact.comp_left (g := fun L : ℂ →L[ℝ] ℝ => -L) (by simp)
  have hsharp := fun j => N30_4FinRing.sharpen (hψs j) (hψc j)
  choose χ hχs hχc hχ1 hχeq hχsupp using hsharp
  let B (j : CutoffIdx × Bool) : Window := ⟨{z | 0 < ψ j z}, isOpen_lt continuous_const (hψs j).continuous⟩
  let s (j : CutoffIdx × Bool) : Set Ω := {x | points (B j) ∩ points U ⊆ points (A x)}
  have hs : ∀ j, NullMeasurableSet (s j) P := by
    intro j
    have hT : MeasurableSet {V : Window | ((points (B j) ∩ points U) \ points V).Nonempty} :=
      MeasurableSpace.measurableSet_generateFrom ⟨_, (B j).isOpen.inter U.isOpen, rfl⟩
    have h1 := (hRA.1.nullMeasurable hT).compl
    have e : s j = (A ⁻¹' {V : Window | ((points (B j) ∩ points U) \ points V).Nonempty})ᶜ := by
      ext x
      show _ ↔ ¬ ((points (B j) ∩ points U) \ points (A x)).Nonempty
      rw [sdiff_nonempty, not_not]
      rfl
    rw [e]
    exact h1
  have hmean : ∀ j, ∃ M' : Ω → supportedEnergy U (B j : Set ℂ), ∀ φ : Test U,
      (fun x => ⟪testVector φ, (M' x).1⟫) =ᵐ[P.restrict (s j)]
        condExp (readSigma P S) P (fun x => (h₁ x - regular U m) (cutoffTest (χ j) (hχs j) φ)) := by
    intro j
    refine N30_2EventLocalizedMean.exists_cutoff_condMean_on hZ hne hUadm (hχs j) (hχsupp j) (hχc j)
      zero_le_one (hχ1 j) hG ?_
    intro f hf
    have h0 : ∀ᵐ x ∂P.restrict (s j), M x (cmTestOn f) - regular U m (cmTestOn f) = 0 := by
      filter_upwards [ae_restrict_mem₀ (hs j), ae_restrict_of_ae hharm, ae_restrict_of_ae hAle]
        with x hx hxh hle
      obtain ⟨k, hk, hkM⟩ := hxh
      have hft : tsupport f.1 ⊆ points (A x) := fun z hz => hx ⟨hf hz, f.2.2.2 hz⟩
      have hρ : tsupport (cmTestOn f : ℂ → ℝ) ⊆ tsupport f.1 := tsupport_cmTest_subset f.2
      rw [sub_regular_eval hle hm hk hkM (cmTestOn f) (hρ.trans hft)]
      exact integral_harmonic_cmTest (V := A x) (fun z hz => (hk z hz).sub (hm z (hle hz))) f hft
    filter_upwards [ae_restrict_of_ae (hcond (cmTestOn f)), h0] with x h1 h2
    exact h1.trans h2
  choose M' hM' using hmean
  have hall : ∀ᵐ x ∂P, ∀ j, x ∈ s j → ∀ n : ℕ × ℕ,
      ⟪testVector (distGen U n), (M' j x).1⟫ =
        M x (cutoffTest (χ j) (hχs j) (distGen U n)) - regular U m (cutoffTest (χ j) (hχs j) (distGen U n)) := by
    refine ae_all_iff.2 fun j => ?_
    have h1 : ∀ᵐ x ∂P.restrict (s j), ∀ n : ℕ × ℕ, ⟪testVector (distGen U n), (M' j x).1⟫ =
        M x (cutoffTest (χ j) (hχs j) (distGen U n)) - regular U m (cutoffTest (χ j) (hχs j) (distGen U n)) := by
      refine ae_all_iff.2 fun n => ?_
      filter_upwards [hM' j (distGen U n),
        ae_restrict_of_ae (hcond (cutoffTest (χ j) (hχs j) (distGen U n)))] with x h1 h2
      exact h1.trans h2
    exact ae_imp_of_ae_restrict h1
  -- one good sample, all cutoff functions `g`
  filter_upwards [hK, hharm, hall] with x hKx hx hxall
  obtain ⟨k, hk, hkM⟩ := hx
  refine ⟨by rw [← hKx.2]; exact ⟨k, hk, hkM⟩, fun _ g hg hcs hV => ?_⟩
  obtain ⟨V, hV, hKV, hgV⟩ := hV
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := hg
  have hAU : points (A x) ⊆ points U := by rw [hKx.2]; exact sdiff_subset
  have hwin : win (points U \ K x) = A x := by
    rw [← hKx.2]
    exact Opens.ext (interior_eq_iff_isOpen.2 (A x).isOpen)
  rw [hwin]
  have hβs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => 1 - g z) := contDiff_const.sub hgs
  have hfd : fderiv ℝ (fun z => 1 - g z) = fun z => -(fderiv ℝ g z) :=
    funext fun z => fderiv_const_sub (1 : ℝ)
  have hβc : HasCompactSupport (fderiv ℝ fun z => 1 - g z) := by
    rcases hcs with h1 | h1
    · rw [hfd]
      exact (h1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => -L) (by simp)
    · exact h1.fderiv (𝕜 := ℝ)
  have hβb : ∃ Pb : ℝ, 0 ≤ Pb ∧ ∀ z, |1 - g z| ≤ Pb := by
    rcases hcs with h1 | h1
    · obtain ⟨Q, hQ⟩ := h1.exists_bound_of_continuous hgs.continuous
      refine ⟨1 + |Q|, by positivity, fun z => ?_⟩
      have h2 := (hQ z).trans (le_abs_self Q)
      rw [Real.norm_eq_abs] at h2
      calc |1 - g z| ≤ |1| + |g z| := abs_sub _ _
        _ ≤ _ := by rw [abs_one]; linarith
    · obtain ⟨Q, hQ⟩ := h1.exists_bound_of_continuous hβs.continuous
      refine ⟨|Q|, abs_nonneg _, fun z => ?_⟩
      have h2 := (hQ z).trans (le_abs_self Q)
      rwa [Real.norm_eq_abs] at h2
  obtain ⟨Pb, hPb, hβb⟩ := hβb
  have hVg : tsupport (fun z => 1 - g z) ⊆ Vᶜ := by
    refine closure_minimal (fun z hz hzV => hz ?_) hV.isClosed_compl
    show 1 - g z = 0
    rw [hgV hzV, sub_self]
  have hidx : ∃ j, (∀ z ∈ closure (K x), ψ j z = 0) ∧ ∀ z ∈ tsupport (fun z => 1 - g z), ψ j z = 1 := by
    have hLF : closure (K x) ⊆ (tsupport fun z => 1 - g z)ᶜ := fun z hz hzF => hVg hzF (hKV hz)
    rcases hcs with h1 | h1
    · have hLc : IsCompact (closure (K x)) := by
        refine h1.isCompact.of_isClosed_subset isClosed_closure fun z hz => subset_tsupport _ ?_
        show g z ≠ 0
        rw [hgV (hKV hz)]
        exact one_ne_zero
      obtain ⟨i, hi, hiO⟩ := exists_cutoff_index hLc (isClosed_tsupport _).isOpen_compl hLF
      refine ⟨(i, false), fun z hz => ?_, fun z hz => ?_⟩
      · exact image_eq_zero_of_notMem_tsupport fun h =>
          (fixedCutoff i).supported h (interior_subset (hi hz))
      · exact (fixedCutoff i).outside fun h => hiO h hz
    · have hFc : IsCompact (tsupport fun z => 1 - g z) := h1.isCompact
      obtain ⟨i, hi, hiO⟩ := exists_cutoff_index hFc isClosed_closure.isOpen_compl
        (subset_compl_comm.1 hLF)
      refine ⟨(i, true), fun z hz => ?_, fun z hz => ?_⟩
      · have h2 : (fixedCutoff i).ψ z = 1 := (fixedCutoff i).outside fun h => hiO h hz
        show 1 - (fixedCutoff i).ψ z = 0
        rw [h2, sub_self]
      · have h2 : (fixedCutoff i).ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          (fixedCutoff i).supported h (interior_subset (hi hz))
        show 1 - (fixedCutoff i).ψ z = 1
        rw [h2, sub_zero]
  obtain ⟨j, hj0, hj1⟩ := hidx
  have hBA : points (B j) ∩ points U ⊆ points (A x) := by
    intro z hz
    rw [hKx.2]
    refine ⟨hz.2, fun hzK => ?_⟩
    have h1 : 0 < ψ j z := hz.1
    rw [hj0 z (subset_closure hzK)] at h1
    exact lt_irrefl _ h1
  have hv := hxall j hBA
  have hu : Harmonic (points (A x)) fun z => k z - m z := fun z hz => (hk z hz).sub (hm z (hAU hz))
  have hχU : ∀ z ∈ points U, z ∈ tsupport (χ j) → z ∈ points (A x) :=
    fun z hzU hz => hBA ⟨hχsupp j hz, hzU⟩
  have hq : ContinuousOn (fun z => χ j z * (k z - m z)) (points U) := by
    intro z hz
    by_cases h : z ∈ tsupport (χ j)
    · exact ((hχs j).continuous.continuousAt.mul
        (hu z (hχU z hz h)).1.continuousAt).continuousWithinAt
    · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with y hy
      rw [hy]
      simp
  have hr : EnergyRep (M' j x).1 fun z => χ j z * (k z - m z) := by
    refine N30_2EnergyTestFamily.energyRep_of_distGen hne hUadm hq fun n => ?_
    have hts : tsupport (cutoffTest (χ j) (hχs j) (distGen U n) : ℂ → ℝ) ⊆ points (A x) := fun z hz =>
      hχU z ((cutoffTest (χ j) (hχs j) (distGen U n)).tsupport_subset hz) (tsupport_mul_subset_left hz)
    rw [hv n, sub_regular_eval (V := A x) hAU hm hk hkM _ hts]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (k z - m z) * (χ j z * distGen U n z) = χ j z * (k z - m z) * distGen U n z
    ring
  have hβA : tsupport (fun z => 1 - g z) ∩ points U ⊆ points (A x) := fun z hz => by
    rw [hKx.2]
    exact ⟨hz.2, fun hzK => hVg hz.1 (hKV (subset_closure hzK))⟩
  refine ⟨(‖mulGrad U (fun z => 1 - g z) hβs‖ * ‖(M' j x).1‖) ^ 2, sq_nonneg _, fun φ => ?_⟩
  let φ' : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hAU⟩
  have hGc : greenCov (points (A x)) φ φ = ‖ambientRiesz (A x) φ'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← greenCov_eq hUadm hAU φ' φ']
    rfl
  -- the pairing with the cut test is bounded by the energy of the test in the complement
  have hw : ‖testVector (cutoffTest (fun z => 1 - g z) hβs φ')‖
      ≤ ‖mulGrad U (fun z => 1 - g z) hβs‖ * ‖ambientRiesz (A x) φ'‖ := by
    set C := ‖mulGrad U (fun z => 1 - g z) hβs‖ with hC
    set w := testVector (cutoffTest (fun z => 1 - g z) hβs φ') with hwdef
    have key : ∀ y : gradClosure (U : Set ℂ) (zeroSpace U),
        ⟪w, y⟫ ≤ C * ‖ambientRiesz (A x) φ'‖ * ‖y‖ := fun y => by
      refine (denseRange_gradLin U).induction_on y ?_ fun f => ?_
      · exact isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
      have hfA : (testMul U (fun z => 1 - g z) hβs f).1 ∈ zeroSpace (A x : Set ℂ) :=
        ⟨(testMul U (fun z => 1 - g z) hβs f).2.1, (testMul U (fun z => 1 - g z) hβs f).2.2.1, fun z hz =>
          hβA ⟨tsupport_mul_subset_left hz, f.2.2.2 (tsupport_mul_subset_right hz)⟩⟩
      have e1 : ⟪w, gradLin U f⟫ = ⟪ambientRiesz (A x) φ',
          gradFeat (A x : Set ℂ) (testMul U (fun z => 1 - g z) hβs f).1⟫ := by
        rw [hwdef, tv_inner hne hUadm, inner_aR hUadm hAU φ' hfA]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show f.1 z * ((1 - g z) * φ z) = (1 - g z) * f.1 z * φ z
        ring
      have e2 : ‖gradFeat (A x : Set ℂ) (testMul U (fun z => 1 - g z) hβs f).1‖ ≤ C * ‖gradLin U f‖ := by
        have e3 : ‖gradFeat (A x : Set ℂ) (testMul U (fun z => 1 - g z) hβs f).1‖
            = ‖mulGrad U (fun z => 1 - g z) hβs (gradLin U f)‖ := by
          rw [actual_mulGrad_test hne hUadm hβs hβc hPb hβb]
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [← energy_eq_norm hfA, N30_2LocalEnergySpace.norm_gradLin_sq]
          exact (N30_2Around.energy_of_tsupport hfA.2.2).trans
            (N30_2Around.energy_of_tsupport (testMul U (fun z => 1 - g z) hβs f).2.2.2).symm
        rw [e3]
        exact ContinuousLinearMap.le_opNorm _ _
      rw [e1]
      refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left e2 (norm_nonneg _)).trans_eq ?_)
      ring
    have h2 := key w
    rw [real_inner_self_eq_norm_mul_norm] at h2
    rcases (norm_nonneg w).eq_or_lt with h3 | h3
    · rw [← h3]
      positivity
    · exact le_of_mul_le_mul_right h2 h3
  have e1 : ∫ z, (1 - g z) * (hvalue (M x) z - m z) * φ z
      = ⟪testVector (cutoffTest (fun z => 1 - g z) hβs φ'), (M' j x).1⟫ := by
    rw [hr]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (1 - g z) * (hvalue (M x) z - m z) * φ z = χ j z * (k z - m z) * ((1 - g z) * φ z)
    by_cases hz : z ∈ points (A x)
    · rw [N26_2.hvalue_eq (A x).isOpen hAU hk hkM hz]
      by_cases hb : (1 : ℝ) - g z = 0
      · rw [hb]
        ring
      · rw [hχeq j z (hj1 z (subset_tsupport _ hb))]
        ring
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      rw [h0]
      ring
  rw [e1, hGc, ← mul_pow, sq_le_sq, abs_of_nonneg
    (show (0 : ℝ) ≤ ‖mulGrad U (fun z => 1 - g z) hβs‖ * ‖(M' j x).1‖ * ‖ambientRiesz (A x) φ'‖ by positivity)]
  calc _ ≤ ‖testVector (cutoffTest (fun z => 1 - g z) hβs φ')‖ * ‖(M' j x).1‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖mulGrad U (fun z => 1 - g z) hβs‖ * ‖ambientRiesz (A x) φ'‖ * ‖(M' j x).1‖ :=
      mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = _ := by ring

end IGBlueprint.PrintedP5
