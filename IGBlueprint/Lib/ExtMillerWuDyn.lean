import IGBlueprint.Lib.ExtBeffaraGen
import QuantumZipper.Proofs.RS.LocalDynkinSuper
import QuantumZipper.Proofs.Thm11.FrozenMartingales

/-!
# Miller–Wu, interior dimension: optional sampling for a diffusion with additive noise

`Dyn` bundles a solution of `U = u + ∫ b(U) + B e`. `Dyn.super`: between two bounded stopping times
a function which is nonnegative and has nonpositive generator along the path decreases in mean, also
on an event known at the first time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.FrozenMart
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A diffusion with bounded Lipschitz drift and additive one-dimensional noise. -/
structure Dyn (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (b : E → E) (u e : E)
    (U : ℝ≥0 → Ω → E) : Prop where
  bm : IsPreBrownianReal B P
  Bc : ∀ ω, Continuous (B · ω)
  ad : ∀ t, Measurable[𝓕 t] (B t)
  past : ∀ t, 𝓕 t ≤ MeasurableSpace.comap (fun ω (r : Set.Iic t) => B r ω) MeasurableSpace.pi
  lip : ∃ L : ℝ≥0, LipschitzWith L b
  bdd : ∃ M : ℝ, ∀ x, ‖b x‖ ≤ M
  eq : ∀ ω (t : ℝ≥0), U t ω = u + (∫ r in (0 : ℝ)..t, b (U r.toNNReal ω)) + B t ω • e

variable {b : E → E} {u e : E} {U : ℝ≥0 → Ω → E}

theorem Dyn.cont (h : Dyn P 𝓕 B b u e U) (ω : Ω) : Continuous (U · ω) := by
  obtain ⟨L, hL⟩ := h.lip
  obtain ⟨M, hM⟩ := h.bdd
  exact Dynkin.continuous_of_integralEq h.Bc hL.continuous hM h.eq ω

theorem Dyn.meas (h : Dyn P 𝓕 B b u e U) (t : ℝ≥0) : Measurable[𝓕 t] (U t) := by
  obtain ⟨L, hL⟩ := h.lip
  obtain ⟨M, hM⟩ := h.bdd
  exact Dynkin.measurable_of_integralEq 𝓕 h.ad h.Bc hL hM h.eq h.cont t

theorem Dyn.prog (h : Dyn P 𝓕 B b u e U) : IsStronglyProgressive 𝓕 U :=
  StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (h.meas t).stronglyMeasurable) h.cont

theorem Dyn.stop_meas (h : Dyn P 𝓕 B b u e U) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Measurable[hσ.measurableSpace] fun ω => U (σ ω) ω :=
  measurable_stoppedValue h.prog hσ

theorem Dyn.stop_meas' (h : Dyn P 𝓕 B b u e U) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Measurable fun ω => U (σ ω) ω := (h.stop_meas hσ).mono hσ.measurableSpace_le le_rfl

/-- The hitting time of a closed set, capped at `N`, is a stopping time. -/
theorem Dyn.hit_st (h : Dyn P 𝓕 B b u e U) {C : Set E} (hC : IsClosed C) (N : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω => ((hittingBtwn U C 0 N ω : ℝ≥0) : WithTop ℝ≥0) :=
  ItoLite.isStoppingTime_hittingBtwn_of_isClosed (fun t => h.meas t) h.cont hC N

/-- Comparison of integrals over the sets of a sub-σ-algebra passes to weights. -/
theorem lintegral_mul_mono_of_indicator {Ω : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hle : m ≤ mΩ) {g₁ g₂ : Ω → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω, A.indicator g₁ ω ∂P ≤ ∫⁻ ω, A.indicator g₂ ω ∂P)
    {Z : Ω → ℝ≥0∞} (hZ : Measurable[m] Z) :
    ∫⁻ ω, Z ω * g₁ ω ∂P ≤ ∫⁻ ω, Z ω * g₂ ω ∂P := by
  have hZm : Measurable Z := hZ.mono hle le_rfl
  have hmeas : (P.withDensity g₁).trim hle ≤ (P.withDensity g₂).trim hle := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA,
      withDensity_apply _ (hle _ hA), withDensity_apply _ (hle _ hA),
      ← lintegral_indicator (hle _ hA), ← lintegral_indicator (hle _ hA)]
    exact h A hA
  have e : ∀ g : Ω → ℝ≥0∞, Measurable g →
      ∫⁻ ω, Z ω * g ω ∂P = ∫⁻ ω, Z ω ∂(P.withDensity g).trim hle := fun g hg => by
    rw [lintegral_trim hle hZ, lintegral_withDensity_eq_lintegral_mul _ hg hZm]
    exact lintegral_congr fun ω => mul_comm _ _
  rw [e g₁ hg₁, e g₂ hg₂]
  exact lintegral_mono' hmeas le_rfl

section super

variable {O K : Set E} {F : E → ℝ} {N : ℝ≥0} {σ τ : Ω → ℝ≥0}

/-- The estimate with a cutoff at radius `R`. -/
theorem Dyn.super_cut (h : Dyn P 𝓕 B b u e U) (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    (hF : ContDiffOn ℝ 3 F O) (hUK : ∀ ω (t : ℝ≥0), t ≤ N → U t ω ∈ K)
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hστ : ∀ ω, σ ω ≤ τ ω)
    (hτN : ∀ ω, τ ω ≤ N) (hF0 : ∀ ω t, σ ω ≤ t → t ≤ τ ω → 0 ≤ F (U t ω))
    (hL : ∀ ω t, σ ω ≤ t → t < τ ω → dynkinGen b e F (U t ω) ≤ 0) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) {R : ℕ} (hR : ‖u‖ < R) (h0 : ∀ ω, U 0 ω = u) :
    ∃ θ : Ω → ℝ≥0, (∀ ω, θ ω = hittingBtwn U {x | (R : ℝ) ≤ ‖x‖} 0 N ω) ∧
      ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, σ ω ≤ θ ω → f ω = F (U (min (τ ω) (θ ω)) ω)) ∧
      ∫⁻ ω, (A ∩ {ω | σ ω ≤ θ ω}).indicator (fun ω => ENNReal.ofReal (f ω)) ω ∂P ≤
        ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (F (U (σ ω) ω))) ω ∂P := by
  have hPp : IsProbabilityMeasure P := h.bm.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Lb, hb⟩ := h.lip
  obtain ⟨Mb, hbM⟩ := h.bdd
  have hbc := hb.continuous
  obtain ⟨f, hfd, hfr, hfc, hfO, hf1⟩ := exists_cutoff_of_isCompact
    ((isCompact_closedBall (0 : E) (R : ℝ)).inter_left hK) hO (inter_subset_left.trans hKO)
  set G : E → ℝ := fun x => f x * F x with hGdef
  have hGd : ContDiff ℝ 3 G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · exact hfd.contDiffAt.mul (hF.contDiffAt (hO.mem_nhds hx))
    · have hx' : x ∉ tsupport f := fun h => hx (hfO h)
      rw [notMem_tsupport_iff_eventuallyEq] at hx'
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hx'] with y hy
      show f y * F y = 0
      rw [hy, Pi.zero_apply, zero_mul]
  have hGc : HasCompactSupport G := hfc.mul_right
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖fderiv ℝ G x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 G x‖ ≤ C := by
    obtain ⟨C1, h1⟩ := (hGd.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
      (hGc.fderiv (𝕜 := ℝ))
    obtain ⟨C2, h2⟩ := (hGd.continuous_iteratedFDeriv (m := 2)
      (by norm_num)).bounded_above_of_compact_support (hGc.iteratedFDeriv 2)
    obtain ⟨C3, h3⟩ := (hGd.continuous_iteratedFDeriv (m := 3)
      (by norm_num)).bounded_above_of_compact_support (hGc.iteratedFDeriv 3)
    exact ⟨max C1 (max C2 C3), fun x => ⟨(h1 x).trans (le_max_left _ _),
      (h2 x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h3 x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0).1
  obtain ⟨C0, hC0'⟩ := hGd.continuous.bounded_above_of_compact_support hGc
  have hLc : Continuous (dynkinGen b e G) := Dynkin.continuous_dynkinGen hGd hbc e
  set Cb := C * Mb + 1 / 2 * (C * ‖e‖ ^ 2) with hCb
  have hLb : ∀ x, |dynkinGen b e G x| ≤ Cb := by
    intro x
    have h1 : |fderiv ℝ G x (b x)| ≤ C * Mb := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ G x).le_opNorm (b x)).trans
        (mul_le_mul (hC x).1 (hbM x) (norm_nonneg _) hC0)
    have h2 : |iteratedFDeriv ℝ 2 G x ![e, e]| ≤ C * ‖e‖ ^ 2 :=
      (Dynkin.abs_iteratedFDeriv_two_vec_le _ x e).trans
        (mul_le_mul_of_nonneg_right (hC x).2.1 (by positivity))
    calc _ ≤ |fderiv ℝ G x (b x)| + |1 / 2 * iteratedFDeriv ℝ 2 G x ![e, e]| := abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hCb]
          gcongr
  have hCb0 : 0 ≤ Cb := (abs_nonneg _).trans (hLb 0)
  have hGE : ∀ x ∈ K ∩ closedBall 0 (R : ℝ), G =ᶠ[𝓝 x] F := fun x hx => (hf1 x hx).mono fun y hy => by
    show f y * F y = F y
    rw [hy, Pi.one_apply, one_mul]
  have hLeq : ∀ x ∈ K ∩ closedBall 0 (R : ℝ), dynkinGen b e G x = dynkinGen b e F x := by
    intro x hx
    simp only [dynkinGen, (hGE x hx).fderiv_eq, ((hGE x hx).iteratedFDeriv ℝ 2).eq_of_nhds]
  -- the martingale
  set I : ℝ≥0 → Ω → ℝ := fun t ω => ∫ r in (0 : ℝ)..t, dynkinGen b e G (U r.toNNReal ω) with hI
  set M : ℝ≥0 → Ω → ℝ := fun t ω => G (U t ω) - G u - I t ω with hMd
  have hM : Martingale M 𝓕 P :=
    Dynkin.dynkin_additive h.bm h.Bc 𝓕 h.ad h.past hb hbM h.eq hGd hC
  have hgc : ∀ ω, Continuous fun r : ℝ => dynkinGen b e G (U r.toNNReal ω) := fun ω =>
    hLc.comp ((h.cont ω).comp continuous_real_toNNReal)
  have hMc : ∀ ω, Continuous fun t => M t ω := fun ω => by
    have hprim := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => (hgc ω).intervalIntegrable a b) 0
    exact ((hGd.continuous.comp (h.cont ω)).sub continuous_const).sub
      (hprim.comp NNReal.continuous_coe)
  have hN : Martingale (fun t => M (min t N)) 𝓕 P := martingale_min_const hM N
  have hNc : ∀ ω, Continuous fun t => M (min t N) ω := fun ω =>
    (hMc ω).comp (continuous_id.min continuous_const)
  have hNb : ∀ t ω, |M (min t N) ω| ≤ C0 + C0 + Cb * N := by
    intro t ω
    have h1 := hC0' (U (min t N) ω)
    have h2 := hC0' u
    have h3 : ‖I (min t N) ω‖ ≤ Cb * N := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r _ => by rw [Real.norm_eq_abs]; exact hLb _)).trans ?_
      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right t N) hCb0
    rw [Real.norm_eq_abs] at h1 h2 h3
    calc _ ≤ |G (U (min t N) ω) - G u| + |I (min t N) ω| := abs_sub _ _
      _ ≤ |G (U (min t N) ω)| + |G u| + _ := by gcongr; exact abs_sub _ _
      _ ≤ _ := by gcongr
  -- the stopping times
  have hcl : IsClosed {x : E | (R : ℝ) ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  set θ : Ω → ℝ≥0 := fun ω => hittingBtwn U {x | (R : ℝ) ≤ ‖x‖} 0 N ω with hθd
  have hθ : IsStoppingTime 𝓕 fun ω => ((θ ω : ℝ≥0) : WithTop ℝ≥0) := h.hit_st hcl N
  have hbef : ∀ ω (q : ℝ≥0), q < θ ω → ‖U q ω‖ < R := fun ω q hq => by
    have h1 : U q ω ∉ {x : E | (R : ℝ) ≤ ‖x‖} := notMem_of_lt_hittingBtwn hq zero_le
    exact not_le.1 h1
  have hball : ∀ ω (q : ℝ≥0), q ≤ θ ω → U q ω ∈ closedBall (0 : E) (R : ℝ) := fun ω q hq =>
    mem_of_forall_lt_of_isClosed (h.cont ω) isClosed_closedBall (by
      rw [h0, mem_closedBall_zero_iff]; exact hR.le) fun s hs => by
      rw [mem_closedBall_zero_iff]; exact (hbef ω s (hs.trans_le hq)).le
  set σ' : Ω → ℝ≥0 := fun ω => min (σ ω) (θ ω) with hσ'
  set τ' : Ω → ℝ≥0 := fun ω => min (τ ω) (θ ω) with hτ'
  have hσ't : IsStoppingTime 𝓕 fun ω => ((σ' ω : ℝ≥0) : WithTop ℝ≥0) := by
    have := hσ.min hθ; simpa only [hσ', WithTop.coe_min] using this
  have hτ't : IsStoppingTime 𝓕 fun ω => ((τ' ω : ℝ≥0) : WithTop ℝ≥0) := by
    have := hτ.min hθ; simpa only [hτ', WithTop.coe_min] using this
  have hστ' : ∀ ω, σ' ω ≤ τ' ω := fun ω => min_le_min_right _ (hστ ω)
  have hτ'N : ∀ ω, τ' ω ≤ N := fun ω => (min_le_left _ _).trans (hτN ω)
  set A' : Set Ω := A ∩ {ω | σ ω ≤ θ ω} with hA'
  have hA'm : MeasurableSet[hσ't.measurableSpace] A' := by
    have h1 := hσ.measurableSet_inter_le hθ A hA
    have e : (hσ.min hθ).measurableSpace = hσ't.measurableSpace := by
      congr 1
    rw [← e]
    convert h1 using 2
    ext ω; simp only [mem_ofPred_eq, WithTop.coe_le_coe]
  have hA'm2 : MeasurableSet[hτ't.measurableSpace] A' :=
    hσ't.measurableSpace_mono hτ't (fun ω => WithTop.coe_le_coe.2 (hστ' ω)) _ hA'm
  have hA'm0 : MeasurableSet A' := hσ't.measurableSpace_le _ hA'm
  have hos : ∫ ω, A'.indicator 1 ω * M (min (τ' ω) N) ω ∂P =
      ∫ ω, A'.indicator 1 ω * M (min (σ' ω) N) ω ∂P := by
    have hb1 : ∀ ω, |A'.indicator (1 : Ω → ℝ) ω| ≤ 1 := fun ω => by
      by_cases hω : ω ∈ A' <;> simp [hω]
    have a1 := ItoLite.integral_mul_stoppedValue_eq_of_le hN hNc hNb hτ't
      (fun ω => WithTop.coe_le_coe.2 (hτ'N ω))
      (Y := A'.indicator 1) (Measurable.indicator (m := hτ't.measurableSpace)
        (@measurable_const ℝ Ω _ hτ't.measurableSpace 1) hA'm2) hb1
    have a2 := ItoLite.integral_mul_stoppedValue_eq_of_le hN hNc hNb hσ't
      (fun ω => WithTop.coe_le_coe.2 ((hστ' ω).trans (hτ'N ω)))
      (Y := A'.indicator 1) (Measurable.indicator (m := hσ't.measurableSpace)
        (@measurable_const ℝ Ω _ hσ't.measurableSpace 1) hA'm) hb1
    exact a1.trans a2.symm
  have hτ'e : ∀ ω, min (τ' ω) N = τ' ω := fun ω => min_eq_left (hτ'N ω)
  have hσ'e : ∀ ω, min (σ' ω) N = σ' ω := fun ω => min_eq_left ((hστ' ω).trans (hτ'N ω))
  simp only [hτ'e, hσ'e] at hos
  have hmG : ∀ {ν : Ω → ℝ≥0}, IsStoppingTime 𝓕 (fun ω => ((ν ω : ℝ≥0) : WithTop ℝ≥0)) →
      Measurable fun ω => G (U (ν ω) ω) := fun hν => hGd.continuous.measurable.comp (h.stop_meas' hν)
  have hiG : ∀ {ν : Ω → ℝ≥0}, IsStoppingTime 𝓕 (fun ω => ((ν ω : ℝ≥0) : WithTop ℝ≥0)) →
      Integrable (fun ω => A'.indicator 1 ω * G (U (ν ω) ω)) P := fun hν =>
    Integrable.of_bound ((measurable_one.indicator hA'm0).mul (hmG hν)).aestronglyMeasurable C0
      (ae_of_all _ fun ω => by
        by_cases hω : ω ∈ A'
        · simpa [hω] using hC0' _
        · simpa [hω] using (norm_nonneg _).trans (hC0' 0))
  have hMprog : IsStronglyProgressive 𝓕 M :=
    hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc
  have hiM : ∀ {ν : Ω → ℝ≥0}, IsStoppingTime 𝓕 (fun ω => ((ν ω : ℝ≥0) : WithTop ℝ≥0)) →
      (∀ ω, ν ω ≤ N) → Integrable (fun ω => A'.indicator 1 ω * M (ν ω) ω) P := fun {ν} hν hνN => by
    have hm : Measurable fun ω => M (ν ω) ω :=
      (measurable_stoppedValue hMprog hν).mono hν.measurableSpace_le le_rfl
    refine Integrable.of_bound ((measurable_one.indicator hA'm0).mul hm).aestronglyMeasurable
      (C0 + C0 + Cb * N) (ae_of_all _ fun ω => ?_)
    have := hNb (ν ω) ω
    rw [min_eq_left (hνN ω)] at this
    by_cases hω : ω ∈ A'
    · simpa [hω] using this
    · simpa [hω] using (abs_nonneg _).trans this
  have hpt : ∀ ω, A'.indicator 1 ω * G (U (τ' ω) ω) - A'.indicator 1 ω * G (U (σ' ω) ω) ≤
      A'.indicator 1 ω * M (τ' ω) ω - A'.indicator 1 ω * M (σ' ω) ω := by
    intro ω
    by_cases hω : ω ∈ A'
    swap
    · simp [hω]
    have hσθ : σ ω ≤ θ ω := hω.2
    have hσ'2 : σ' ω = σ ω := min_eq_left hσθ
    have hneg : I (τ' ω) ω - I (σ' ω) ω ≤ 0 := by
      simp only [hI]
      rw [intervalIntegral.integral_interval_sub_left ((hgc ω).intervalIntegrable _ _)
        ((hgc ω).intervalIntegrable _ _),
        intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 (hστ' ω)), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonpos measurableSet_Ioo fun r hr => ?_
      have hr0 : 0 ≤ r := (σ' ω).coe_nonneg.trans hr.1.le
      have h1 : σ ω ≤ r.toNNReal := by
        rw [← hσ'2, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1.le
      have h2 : r.toNNReal < τ' ω := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0]; exact hr.2
      have h3 : r.toNNReal < τ ω := h2.trans_le (min_le_left _ _)
      have h4 : r.toNNReal < θ ω := h2.trans_le (min_le_right _ _)
      rw [hLeq _ ⟨hUK ω _ (h3.le.trans (hτN ω)), hball ω _ h4.le⟩]
      exact hL ω _ h1 h3
    simp only [indicator_of_mem hω, Pi.one_apply, one_mul, hMd]
    linarith
  have hint : ∫ ω, A'.indicator 1 ω * G (U (τ' ω) ω) ∂P ≤ ∫ ω, A'.indicator 1 ω * G (U (σ' ω) ω) ∂P := by
    have h1 := integral_mono ((hiG hτ't).sub (hiG hσ't))
      ((hiM hτ't hτ'N).sub (hiM hσ't fun ω => (hστ' ω).trans (hτ'N ω))) hpt
    rw [integral_sub' (hiG hτ't) (hiG hσ't), integral_sub' (hiM hτ't hτ'N)
      (hiM hσ't fun ω => (hστ' ω).trans (hτ'N ω)), hos, sub_self] at h1
    linarith
  have hval : ∀ ω (q : ℝ≥0), q ≤ N → q ≤ θ ω → G (U q ω) = F (U q ω) := fun ω q h1 h2 =>
    (hGE _ ⟨hUK ω q h1, hball ω q h2⟩).self_of_nhds
  have hvτ : ∀ ω, G (U (τ' ω) ω) = F (U (τ' ω) ω) := fun ω => hval ω _ (hτ'N ω) (min_le_right _ _)
  have hvσ : ∀ ω, G (U (σ' ω) ω) = F (U (σ' ω) ω) := fun ω =>
    hval ω _ ((hστ' ω).trans (hτ'N ω)) (min_le_right _ _)
  refine ⟨θ, fun _ => rfl, fun ω => G (U (τ' ω) ω), hmG hτ't, fun ω _ => hvτ ω, ?_⟩
  have hnn : ∀ {ν : Ω → ℝ≥0}, (∀ ω, σ' ω ≤ ν ω) → (∀ ω, ν ω ≤ τ' ω) →
      ∀ ω, 0 ≤ A'.indicator 1 ω * G (U (ν ω) ω) := fun {ν} h1 h2 ω => by
    by_cases hω : ω ∈ A'
    swap
    · simp [hω]
    have hσ'2 : σ' ω = σ ω := min_eq_left hω.2
    rw [indicator_of_mem hω, Pi.one_apply, one_mul, hval ω _ ((h2 ω).trans (hτ'N ω))
      ((h2 ω).trans (min_le_right _ _))]
    exact hF0 ω _ (hσ'2 ▸ h1 ω) ((h2 ω).trans (min_le_left _ _))
  have hconv : ∀ {ν : Ω → ℝ≥0}, ∀ ω, A'.indicator (fun ω => ENNReal.ofReal (G (U (ν ω) ω))) ω =
      ENNReal.ofReal (A'.indicator 1 ω * G (U (ν ω) ω)) := fun {ν} ω => by
    by_cases hω : ω ∈ A' <;> simp [hω]
  have hfin := ENNReal.ofReal_le_ofReal hint
  rw [ofReal_integral_eq_lintegral_ofReal (hiG hτ't) (ae_of_all _ (hnn hστ' fun _ => le_rfl)),
    ofReal_integral_eq_lintegral_ofReal (hiG hσ't) (ae_of_all _ (hnn (fun _ => le_rfl) hστ'))] at hfin
  simp only [← hconv] at hfin
  refine hfin.trans (lintegral_mono fun ω => ?_)
  by_cases hω : ω ∈ A'
  · have hσ'2 : σ' ω = σ ω := min_eq_left hω.2
    rw [indicator_of_mem hω, indicator_of_mem hω.1, hvσ, hσ'2]
  · rw [indicator_of_notMem hω]; exact zero_le

/-- **Optional sampling on an event known at the first time.** -/
theorem Dyn.super (h : Dyn P 𝓕 B b u e U) (h0 : ∀ ω, U 0 ω = u) (hO : IsOpen O) (hK : IsClosed K)
    (hKO : K ⊆ O) (hF : ContDiffOn ℝ 3 F O) (hUK : ∀ ω (t : ℝ≥0), t ≤ N → U t ω ∈ K)
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hστ : ∀ ω, σ ω ≤ τ ω)
    (hτN : ∀ ω, τ ω ≤ N) (hF0 : ∀ ω t, σ ω ≤ t → t ≤ τ ω → 0 ≤ F (U t ω))
    (hL : ∀ ω t, σ ω ≤ t → t < τ ω → dynkinGen b e F (U t ω) ≤ 0) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (F (U (τ ω) ω))) ω ∂P ≤
      ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (F (U (σ ω) ω))) ω ∂P := by
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt ‖u‖
  have hR : ∀ n : ℕ, ‖u‖ < ((R₀ + n : ℕ) : ℝ) := fun n => by
    push_cast; exact hR₀.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg n))
  choose θ hθ f hfm hfe hfi using fun n =>
    h.super_cut hO hK hKO hF hUK hσ hτ hστ hτN hF0 hL hA (hR n) h0
  have hAm : MeasurableSet A := hσ.measurableSpace_le _ hA
  have hθs : ∀ n, IsStoppingTime 𝓕 fun ω => ((θ n ω : ℝ≥0) : WithTop ℝ≥0) := fun n => by
    simp only [hθ]
    exact h.hit_st (isClosed_le continuous_const continuous_norm) N
  have hmθ : ∀ n, MeasurableSet {ω | σ ω ≤ θ n ω} := fun n => by
    have a := hσ.measurableSpace_le _ (hσ.measurableSet_le_stopping_time (hθs n))
    simpa only [WithTop.coe_le_coe] using a
  have hlarge : ∀ ω, ∀ᶠ n in atTop, θ n ω = N := by
    intro ω
    obtain ⟨Rb, hRb⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := N)).exists_bound_of_continuousOn
      (h.cont ω).continuousOn
    filter_upwards [eventually_gt_atTop ⌈Rb⌉₊] with n hn
    have hlt : Rb < ((R₀ + n : ℕ) : ℝ) := by
      have h1 : (⌈Rb⌉₊ : ℝ) < n := by exact_mod_cast hn
      push_cast
      linarith [Nat.le_ceil Rb, Nat.cast_nonneg (α := ℝ) R₀]
    rw [hθ, hittingBtwn, ite_eq_right]
    rintro ⟨j, hj, hjm⟩
    have := hRb j hj
    simp only [mem_ofPred_eq] at hjm
    linarith
  have hlim : ∀ ω, A.indicator (fun ω => ENNReal.ofReal (F (U (τ ω) ω))) ω ≤
      liminf (fun n => (A ∩ {ω | σ ω ≤ θ n ω}).indicator (fun ω => ENNReal.ofReal (f n ω)) ω)
        atTop := by
    intro ω
    refine le_of_eq (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
    filter_upwards [hlarge ω] with n hn
    have h1 : σ ω ≤ θ n ω := hn ▸ (hστ ω).trans (hτN ω)
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, indicator_of_mem (Set.mem_inter hω h1), hfe n ω h1,
        min_eq_left (hn ▸ hτN ω)]
    · rw [indicator_of_notMem hω, indicator_of_notMem fun h => hω h.1]
  refine (lintegral_mono hlim).trans ((lintegral_liminf_le fun n =>
    (hfm n).ennreal_ofReal.indicator (hAm.inter (hmθ n))).trans ?_)
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hfi n)

/-- **Optional sampling with a weight known at the first time.** -/
theorem Dyn.super_mul (h : Dyn P 𝓕 B b u e U) (h0 : ∀ ω, U 0 ω = u) (hO : IsOpen O)
    (hK : IsClosed K) (hKO : K ⊆ O) (hF : ContDiffOn ℝ 3 F O)
    (hUK : ∀ ω (t : ℝ≥0), t ≤ N → U t ω ∈ K)
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hστ : ∀ ω, σ ω ≤ τ ω)
    (hτN : ∀ ω, τ ω ≤ N) (hF0 : ∀ ω t, σ ω ≤ t → t ≤ τ ω → 0 ≤ F (U t ω))
    (hL : ∀ ω t, σ ω ≤ t → t < τ ω → dynkinGen b e F (U t ω) ≤ 0) (hFm : Measurable F)
    {Z : Ω → ℝ≥0∞} (hZ : Measurable[hσ.measurableSpace] Z) :
    ∫⁻ ω, Z ω * ENNReal.ofReal (F (U (τ ω) ω)) ∂P ≤
      ∫⁻ ω, Z ω * ENNReal.ofReal (F (U (σ ω) ω)) ∂P := by
  exact lintegral_mul_mono_of_indicator hσ.measurableSpace_le
    (hFm.comp (h.stop_meas' hτ)).ennreal_ofReal (hFm.comp (h.stop_meas' hσ)).ennreal_ofReal
    (fun A hA => h.super h0 hO hK hKO hF hUK hσ hτ hστ hτN hF0 hL hA) hZ

end super

end IGBlueprint.Lib.ExtMillerWu
