import IGBlueprint.Lib.PrintedP4Decay
import IGBlueprint.Lib.N42_1FinFibLaw
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N22_1CutoffPatch
import IGBlueprint.Lib.N25_5FinChart

/-!
# The noise given the pieces, read through a chart which the pieces choose

`h - M` given a record `R` of the pieces has, along the record, at most the variance of the zero boundary field of a
set `W r`. If `f r` is a bank chart of a set which contains `W r`, the noise pulled back by `f r` and cut off near the
real line has variance of order `e³` on tests of height `e`, so it vanishes on the bank.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin LQGMetric

namespace IGBlueprint.PrintedIV

/-- A real function all of whose level sets are known from `G` has a `G`-measurable version. -/
theorem aesm_of_knownAll {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hk : ∀ B, MeasurableSet B → Known P G (X ⁻¹' B)) : AEStronglyMeasurable[G] X P := by
  have hk' : ∀ q : ℚ, ∃ B : Set Ω, MeasurableSet[G] B ∧ ∀ᵐ ω ∂P, ω ∈ X ⁻¹' Iio (q : ℝ) ↔ ω ∈ B :=
    fun q => hk (Iio (q : ℝ)) measurableSet_Iio
  choose C hC hXC using hk'
  let Y : Ω → EReal := fun ω => ⨅ q : ℚ, if ω ∈ C q then ((q : ℝ) : EReal) else ⊤
  have hY : Measurable[G] Y := by
    letI : MeasurableSpace Ω := G
    exact Measurable.iInf fun q => Measurable.ite (hC q) measurable_const measurable_const
  refine ⟨fun ω => (Y ω).toReal, ?_, ?_⟩
  · letI : MeasurableSpace Ω := G
    exact (measurable_ereal_toReal.comp hY).stronglyMeasurable
  · filter_upwards [ae_all_iff.2 hXC] with ω hω
    have e : Y ω = (X ω : EReal) := by
      have h1 : ∀ q : ℚ, ω ∈ C q ↔ X ω < q := fun q => (hω q).symm
      refine le_antisymm ?_ (le_iInf fun q => ?_)
      · by_contra hc
        obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt (not_le.1 hc)
        have hq : X ω < q := EReal.coe_lt_coe_iff.1 hq1
        have := iInf_le (fun q : ℚ => if ω ∈ C q then ((q : ℝ) : EReal) else ⊤) q
        rw [ite_eq_left ((h1 q).2 hq)] at this
        exact absurd (this.trans_lt hq2) (lt_irrefl _)
      · split
        · exact EReal.coe_le_coe_iff.2 ((h1 q).1 (by assumption)).le
        · exact le_top
    show X ω = (Y ω).toReal
    rw [e, EReal.toReal_coe]

variable {Ω E : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {h M : Ω → HField} {A : Ω → Set ℂ} {R : Ω → E} {W : E → Set ℂ}

/-- The characteristic function of the noise given the record. -/
theorem noise_char (hGm : G ≤ mΩ) (hh : Measurable h) (hMm : Measurable M) (hmean : GreenGiven P G h M A)
    (hR : Measurable R) (hRG : MeasurableSpace.comap R inferInstance ≤ G)
    (hW : ∀ r, IsOpen (W r) ∧ W r ⊆ IGBlueprint.H) (hA : ∀ᵐ ω ∂P, A ω = W (R ω))
    (φ : HTest) (hgc : Measurable fun r => gc (W r) φ φ) (t : ℝ) :
    P[fun ω => cis (t * (h ω φ - M ω φ)) | MeasurableSpace.comap R inferInstance] =ᵐ[P]
      fun ω => charGaussian 0 (t ^ 2 * gc (W (R ω)) φ φ) := by
  have hm : ∀ {k : Ω → HField}, Measurable k → ∀ ψ : HTest, Measurable fun ω => k ω ψ := fun hk ψ =>
    (LQGMetric.measurable_distOn_apply ψ).comp hk
  have hMk : AEStronglyMeasurable[G] (fun ω => M ω (t • φ)) P :=
    aesm_of_knownAll fun B hB => hmean.2.1 _ ((LQGMetric.measurable_distOn_apply (t • φ)) hB)
  have hc : Continuous fun x : ℝ => cis (-x) := by unfold cis; fun_prop
  have hf : AEStronglyMeasurable[G] (fun ω => cis (-(M ω (t • φ)))) P := hc.comp_aestronglyMeasurable hMk
  have hg : Integrable (fun ω => cis (h ω (t • φ))) P :=
    integrable_cis (P := P) (hm hh (t • φ)).aestronglyMeasurable
  have hfg : (fun ω => cis (t * (h ω φ - M ω φ))) =
      (fun ω => cis (-(M ω (t • φ)))) * (fun ω => cis (h ω (t • φ))) := by
    funext ω
    simp only [Pi.mul_apply, cis, ← Complex.exp_add, map_smul, smul_eq_mul]
    congr 1
    push_cast
    ring
  have hfgi : Integrable ((fun ω => cis (-(M ω (t • φ)))) * (fun ω => cis (h ω (t • φ)))) P := by
    rw [← hfg]
    exact integrable_cis (P := P) (((hm hh φ).sub (hm hMm φ)).const_mul t).aestronglyMeasurable
  have h1 : P[fun ω => cis (t * (h ω φ - M ω φ)) | G] =ᵐ[P]
      fun ω => charGaussian 0 (t ^ 2 * gc (W (R ω)) φ φ) := by
    rw [hfg]
    have hb : P[(fun ω => cis (-(M ω (t • φ)))) * (fun ω => cis (h ω (t • φ))) | G] =ᵐ[P]
        (fun ω => cis (-(M ω (t • φ)))) * P[fun ω => cis (h ω (t • φ)) | G] :=
      condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hf hfgi hg
    refine hb.trans ?_
    filter_upwards [hmean.2.2 (t • φ), hA] with ω h2 h3
    rw [Pi.mul_apply, h2, h3]
    have e : greenCov (W (R ω)) (t • φ : HTest) (t • φ : HTest) = t ^ 2 * gc (W (R ω)) φ φ :=
      GaussOn.gc_smul (hW (R ω)).1 (hW (R ω)).2 t φ
    rw [e]
    simp only [charGaussian, cis, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hRm : MeasurableSpace.comap R inferInstance ≤ mΩ := hR.comap_le
  have h2 : StronglyMeasurable[MeasurableSpace.comap R inferInstance]
      fun ω => charGaussian 0 (t ^ 2 * gc (W (R ω)) φ φ) := by
    have h3 : Measurable fun r => charGaussian 0 (t ^ 2 * gc (W r) φ φ) := by
      have h4 : Continuous fun v : ℝ => charGaussian 0 v := by unfold charGaussian; fun_prop
      exact h4.measurable.comp (hgc.const_mul _)
    exact (h3.comp (comap_measurable R)).stronglyMeasurable
  have h5 : Integrable (fun ω => charGaussian 0 (t ^ 2 * gc (W (R ω)) φ φ)) P :=
    integrable_condExp.congr h1
  refine (condExp_condExp_of_le hRG hGm).symm.trans ?_
  refine (condExp_congr_ae h1).trans ?_
  rw [condExp_of_stronglyMeasurable hRm h2 h5]

/-- A real variable with the characteristic function of a centred normal law has its second moment. -/
theorem lintegral_sq_of_char {S : Type*} [MeasurableSpace S] {κ : Measure S} [IsProbabilityMeasure κ]
    {X : S → ℝ} (hX : Measurable X) {v : ℝ} (hv : 0 ≤ v)
    (hc : ∀ t : ℝ, ∫ s, cis (t * X s) ∂κ = charGaussian 0 (t ^ 2 * v)) :
    ∫⁻ s, ENNReal.ofReal (X s ^ 2) ∂κ = ENNReal.ofReal v := by
  have : IsProbabilityMeasure (κ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hlaw : κ.map X = gaussianReal 0 v.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, charFun_gaussianReal, integral_map hX.aemeasurable (by fun_prop)]
    have h1 : (fun s => Complex.exp ((t : ℂ) * (X s : ℂ) * Complex.I)) = fun s => cis (t * X s) := by
      funext s
      rw [cis]
      push_cast
      ring_nf
    rw [h1, hc t, charGaussian, Real.coe_toNNReal v hv]
    congr 1
    push_cast
    ring
  have h0 : (∫⁻ s, ENNReal.ofReal (X s ^ 2) ∂κ) = ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂κ.map X :=
    (lintegral_map (f := fun x : ℝ => ENNReal.ofReal (x ^ 2)) (by fun_prop) hX).symm
  rw [h0, hlaw]
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v.toNNReal) := memLp_id_gaussianReal 2
  have h3 : ∫ x, x ^ 2 ∂gaussianReal 0 v.toNNReal = v := by
    have h4 := variance_id_gaussianReal (μ := 0) (v := v.toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h4
    simpa only [id_eq, Real.coe_toNNReal v hv] using h4
  have h5 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v.toNNReal) := h2.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal h5 (ae_of_all _ fun x => sq_nonneg _), h3]

/-- The variance of the noise along almost every record. -/
theorem noise_sq (hGm : G ≤ mΩ) (hh : Measurable h) (hMm : Measurable M) (hmean : GreenGiven P G h M A)
    (hR : Measurable R) (hRG : MeasurableSpace.comap R inferInstance ≤ G)
    (hW : ∀ r, IsOpen (W r) ∧ W r ⊆ IGBlueprint.H) (hA : ∀ᵐ ω ∂P, A ω = W (R ω))
    (hgc : ∀ φ : HTest, Measurable fun r => gc (W r) φ φ) :
    ∃ κ : @ProbabilityTheory.Kernel E HField _ _, IsMarkovKernel κ ∧
      (∀ g : E × HField → ℝ≥0∞, Measurable g →
        ∫⁻ ω, g (R ω, h ω - M ω) ∂P = ∫⁻ ω, ∫⁻ y, g (R ω, y) ∂κ (R ω) ∂P) ∧
      ∀ᵐ ω ∂P, ∀ ψ : HTest, ∫⁻ y, ENNReal.ofReal (y ψ ^ 2) ∂κ (R ω) ≤ ENNReal.ofReal (gc (W (R ω)) ψ ψ) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  let N : Ω → HField := fun ω => h ω - M ω
  have hm : ∀ {k : Ω → HField}, Measurable k → ∀ ψ : HTest, Measurable fun ω => k ω ψ := fun hk ψ =>
    (LQGMetric.measurable_distOn_apply ψ).comp hk
  have hN : Measurable N := N25_2.measurable_fld_iff.2 fun ψ => (hm hh ψ).sub (hm hMm ψ)
  let κ := condDistrib N R P
  refine ⟨κ, inferInstance, fun g hg => ?_, ?_⟩
  · show ∫⁻ ω, g (R ω, N ω) ∂P = _
    rw [← lintegral_map (μ := P) (f := g) (g := fun ω => (R ω, N ω)) hg (hR.prodMk hN),
      ← compProd_map_condDistrib hR.aemeasurable hN.aemeasurable, Measure.lintegral_compProd hg,
      lintegral_map (hg.lintegral_kernel_prod_right') hR]
  have hfib : ∀ᵐ ω ∂P, ∀ (j : ℕ × ℕ) (q : ℚ),
      ∫ y, cis ((q : ℝ) * y (distGen hWin j)) ∂κ (R ω) =
        charGaussian 0 ((q : ℝ) ^ 2 * gc (W (R ω)) (distGen hWin j) (distGen hWin j)) := by
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro q
    have hcm : Measurable fun p : E × HField => cis ((q : ℝ) * p.2 (distGen hWin j)) := by
      have hc : Continuous fun x : ℝ => cis ((q : ℝ) * x) := by unfold cis; fun_prop
      exact hc.measurable.comp ((LQGMetric.measurable_distOn_apply (distGen hWin j)).comp measurable_snd)
    have hci : Integrable (fun ω => cis ((q : ℝ) * N ω (distGen hWin j))) P :=
      integrable_cis (P := P) (((hm hN _).const_mul _)).aestronglyMeasurable
    have h1 := condExp_prod_ae_eq_integral_condDistrib (μ := P) hR hN.aemeasurable
      (f := fun p : E × HField => cis ((q : ℝ) * p.2 (distGen hWin j))) hcm.stronglyMeasurable hci
    have h2 := noise_char hGm hh hMm hmean hR hRG hW hA (distGen hWin j) (hgc _) (q : ℝ)
    filter_upwards [h1, h2] with ω a b
    rw [← b]
    exact a.symm
  · filter_upwards [hfib] with ω hω ψ
    have hO := hW (R ω)
    have hgen : ∀ j : ℕ × ℕ, ∫⁻ y, ENNReal.ofReal (y (distGen hWin j) ^ 2) ∂κ (R ω) =
        ENNReal.ofReal (gc (W (R ω)) (distGen hWin j) (distGen hWin j)) := fun j => by
      have hXm : Measurable fun y : HField => y (distGen hWin j) := LQGMetric.measurable_distOn_apply _
      refine lintegral_sq_of_char hXm (cov_nonneg hO.1 hO.2 _) fun t => ?_
      have c1 := continuous_char (κ := κ (R ω)) hXm.aemeasurable
      have c2 : Continuous fun t : ℝ =>
          charGaussian 0 (t ^ 2 * gc (W (R ω)) (distGen hWin j) (distGen hWin j)) := by
        unfold charGaussian; fun_prop
      exact congrFun (Rat.denseRange_cast.equalizer c1 c2 (funext fun q => hω j q)) t
    obtain ⟨j, hj⟩ := exists_seq_gen ψ
    have hlim : ∀ y : HField, Tendsto (fun n => ENNReal.ofReal (y (distGen hWin (j n)) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (y ψ ^ 2))) := fun y =>
      ENNReal.tendsto_ofReal (((y.continuous.tendsto ψ).comp hj).pow 2)
    have hv : Tendsto (fun n => ENNReal.ofReal (gc (W (R ω)) (distGen hWin (j n)) (distGen hWin (j n))))
        atTop (𝓝 (ENNReal.ofReal (gc (W (R ω)) ψ ψ))) :=
      ENNReal.tendsto_ofReal (cov_tendsto hO.1 hO.2 (tendsto_cov_gen hj hO.1 hO.2) ψ).1
    calc ∫⁻ y, ENNReal.ofReal (y ψ ^ 2) ∂κ (R ω)
        = ∫⁻ y, liminf (fun n => ENNReal.ofReal (y (distGen hWin (j n)) ^ 2)) atTop ∂κ (R ω) :=
          lintegral_congr fun y => (hlim y).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (y (distGen hWin (j n)) ^ 2) ∂κ (R ω)) atTop :=
          lintegral_liminf_le fun n =>
            ((LQGMetric.measurable_distOn_apply (distGen hWin (j n))).pow_const 2).ennreal_ofReal
      _ = ENNReal.ofReal (gc (W (R ω)) ψ ψ) := by
          simp_rw [hgen]
          exact hv.liminf_eq

section Chart

variable {F : Set E} {f : E → ℂ → ℂ} {ρ : ℝ}

/-- A smooth cutoff of the half disk, one near the origin. -/
def cutB (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : ℂ) := ⟨ρ * (9 / 25), ρ * (9 / 20), by positivity, by nlinarith⟩

theorem cutB_supp (hρ : 0 < ρ) : points hWin ∩ tsupport (cutB ρ hρ) ⊆ points (hCap ρ) := by
  intro z hz
  rw [show points (hCap ρ) = halfDisk ρ from N25_5Fin.coe_hCap ρ]
  refine ⟨hz.1, ?_⟩
  have h1 := hz.2
  rw [(cutB ρ hρ).tsupport_eq] at h1
  exact Metric.closedBall_subset_ball (show ρ * (9 / 20) < ρ by nlinarith) h1

/-- Multiplication by the cutoff. -/
def cut (ρ : ℝ) (hρ : 0 < ρ) : HTest →L[ℝ] Test (hCap ρ) :=
  N22_1.cutoff_test_to_window (U := hWin) (A := hCap ρ) (cutB ρ hρ).contDiff (cutB_supp hρ)

theorem cut_apply (hρ : 0 < ρ) (φ : HTest) (z : ℂ) : cut ρ hρ φ z = φ z * cutB ρ hρ z := rfl

/-- The noise read through the chart of the record. -/
def chartNoise (F : Set E) (f : E → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (p : E × HField) : HField :=
  if p.1 ∈ F then (pullAdd (hCap ρ) (f p.1) (fun _ => 0) p.2 : Fld (hCap ρ)).comp (cut ρ hρ) else 0

theorem measurable_chartNoise (hρ : 0 < ρ) (hF : MeasurableSet F)
    (hfd : ∀ r, DifferentiableOn ℂ (f r) (halfDisk ρ)) (hfi : ∀ r, InjOn (f r) (halfDisk ρ))
    (hfm : ∀ r, MapsTo (f r) (halfDisk ρ) IGBlueprint.H) (hfR : ∀ z ∈ halfDisk ρ, Measurable fun r => f r z) :
    Measurable (chartNoise F f ρ hρ) := by
  have e : points (hCap ρ) = halfDisk ρ := N25_5Fin.coe_hCap ρ
  have hpull : Measurable fun p : HField × E => pullAdd (hCap ρ) (f p.2) (fun _ => 0) p.1 :=
    N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := hCap ρ) f (fun _ _ => 0) (fun r => e ▸ hfd r)
      (fun r => e ▸ hfi r) (fun r => e ▸ hfm r) (fun z hz => hfR z (e ▸ hz))
      (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  refine Measurable.ite (measurable_fst hF) ?_ measurable_const
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  exact (N25_2.measurable_eval (cut ρ hρ φ)).comp (hpull.comp measurable_swap)

/-- **The noise read through a bank chart has variance of order `e³` near the bank.** -/
theorem cubeDecay_chartNoise (hρ : 0 < ρ) (hGm : G ≤ mΩ) (hh : Measurable h) (hMm : Measurable M)
    (hmean : GreenGiven P G h M A) (hR : Measurable R) (hRG : MeasurableSpace.comap R inferInstance ≤ G)
    (hW : ∀ r, IsOpen (W r) ∧ W r ⊆ IGBlueprint.H) (hA : ∀ᵐ ω ∂P, A ω = W (R ω))
    (hgc : ∀ φ : HTest, Measurable fun r => gc (W r) φ φ) (hF : MeasurableSet F)
    (hfd : ∀ r, DifferentiableOn ℂ (f r) (halfDisk ρ)) (hfi : ∀ r, InjOn (f r) (halfDisk ρ))
    (hfm : ∀ r, MapsTo (f r) (halfDisk ρ) IGBlueprint.H) (hfR : ∀ z ∈ halfDisk ρ, Measurable fun r => f r z)
    (hbank : ∀ r ∈ F, ∃ B : Window, W r ⊆ points B ∧ bankChart (points B) ρ (f r)) :
    CubeDecay P (fun ω => chartNoise F f ρ hρ (R ω, h ω - M ω)) := by
  have e : points (hCap ρ) = halfDisk ρ := N25_5Fin.coe_hCap ρ
  obtain ⟨κ, _, hdis, hsq⟩ := noise_sq hGm hh hMm hmean hR hRG hW hA hgc
  refine ⟨2 * Real.pi * ρ, ρ / 4, by positivity, by positivity, fun φ T t hT ht htρ hheight hsize => ?_⟩
  have hg : Measurable fun p : E × HField => ENNReal.ofReal (chartNoise F f ρ hρ p φ ^ 2) :=
    (((N25_2.measurable_eval φ).comp (measurable_chartNoise hρ hF hfd hfi hfm hfR)).pow_const 2).ennreal_ofReal
  refine (hdis _ hg).trans_le ?_
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (2 * Real.pi * ρ * T ^ 2 * t ^ 3)) ?_).trans_eq (by simp)
  filter_upwards [hsq] with ω hω
  by_cases hr : R ω ∈ F
  swap
  · simp [chartNoise, hr]
  obtain ⟨B, hWB, hb⟩ := hbank _ hr
  have hfd' : DifferentiableOn ℂ (f (R ω)) (points (hCap ρ)) := e ▸ hfd _
  have hfi' : InjOn (f (R ω)) (points (hCap ρ)) := e ▸ hfi _
  obtain ⟨Q, hQs, hQ, -, hQj⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hCap ρ) (f := f (R ω))
    (b := fun _ => 0) hfd' hfi' (e ▸ hfm _) continuousOn_const
  let χ := cut ρ hρ φ
  let K := tsupport (χ : ℂ → ℝ)
  have hK : IsCompact K := χ.hasCompactSupport
  have hKr : K ⊆ halfDisk ρ := e ▸ χ.tsupport_subset
  have hQK : tsupport (Q χ : ℂ → ℝ) ⊆ f (R ω) '' K := by
    refine closure_minimal (fun y hy => ?_) (hK.image_of_continuousOn ((hfd _).continuousOn.mono hKr)).isClosed
    obtain ⟨w, hw, rfl⟩ := hQs χ (subset_closure hy)
    refine ⟨w, subset_closure fun h0 => hy ?_, rfl⟩
    have h1 := hQj χ w hw
    rw [h0] at h1
    have h2 : deriv (f (R ω)) w ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn (hCap ρ).isOpen hfd' hfi' hw
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.2 h2))
  have hχ : ∀ w, χ w ≠ 0 → φ w ≠ 0 ∧ ‖w‖ < ρ * (9 / 20) := fun w hw => by
    change φ w * cutB ρ hρ w ≠ 0 at hw
    refine ⟨left_ne_zero_of_mul hw, ?_⟩
    have h1 : w ∈ Function.support (cutB ρ hρ) := right_ne_zero_of_mul hw
    rw [(cutB ρ hρ).support_eq, mem_ball_zero_iff] at h1
    exact h1
  have hKbox : K ⊆ N25_5BankRectangle.bankRect (-(ρ / 2)) (ρ / 2) t := by
    intro w hw
    have hwH : 0 < w.im := (hKr hw).1
    have hcl : K ⊆ {z : ℂ | |z.re| ≤ ρ * (9 / 20) ∧ z.im ≤ t} := by
      refine closure_minimal (fun z hz => ?_) ?_
      · obtain ⟨h1, h2⟩ := hχ z hz
        exact ⟨(Complex.abs_re_le_norm z).trans h2.le, hheight z h1⟩
      · exact (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
          (isClosed_le Complex.continuous_im continuous_const)
    obtain ⟨h1, h2⟩ := hcl hw
    rw [abs_le] at h1
    have h3 : -(ρ / 2) < w.re := by linarith [h1.1]
    have h4 : w.re ≤ ρ / 2 := by linarith [h1.2]
    exact ⟨⟨h3, h4⟩, hwH, h2⟩
  have hbox : N25_5BankRectangle.bankRect (-(ρ / 2)) (ρ / 2) t ⊆ Metric.ball 0 (ρ * (3 / 4)) := by
    intro w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
    change -(ρ / 2) < w.re at h1
    change w.re ≤ ρ / 2 at h2
    change 0 < w.im at h3
    change w.im ≤ t at h4
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
    have h5 : w.re * w.re ≤ (ρ / 2) * (ρ / 2) := by nlinarith
    have h6 : w.im * w.im ≤ (ρ / 4) * (ρ / 4) := mul_le_mul (h4.trans htρ) (h4.trans htρ) h3.le (by positivity)
    nlinarith
  have hpull : ∀ w ∈ K, |N25_5Fin.pull (f (R ω)) (Q χ) w| ≤ T := fun w hw => by
    have h1 : N25_5Fin.pull (f (R ω)) (Q χ) w = χ w := by
      rw [N25_5Fin.pull, mul_comm]
      exact hQj χ w (e.symm ▸ hKr hw)
    rw [h1]
    change |φ w * cutB ρ hρ w| ≤ T
    rw [abs_mul, abs_of_nonneg (cutB ρ hρ).nonneg]
    exact (mul_le_mul (hsize w) (cutB ρ hρ).le_one (cutB ρ hρ).nonneg hT).trans_eq (mul_one _)
  have hcov := N25_5Fin.greenCov_le (A := B) (B := ⟨W (R ω), (hW _).1⟩) hb hWB (Q χ) hK
    (a := -(ρ / 2)) (b := ρ / 2) (e := t) (s := ρ * (3 / 4)) (T := T) (by linarith) ht.le (by nlinarith)
    hKbox hbox hQK hpull 1
  rw [one_smul, one_pow, one_mul] at hcov
  have h0 : ∀ y : HField, chartNoise F f ρ hρ (R ω, y) φ = y (Q χ) := fun y => by
    have h1 : chartNoise F f ρ hρ (R ω, y) =
        (pullAdd (hCap ρ) (f (R ω)) (fun _ => 0) y : Fld (hCap ρ)).comp (cut ρ hρ) := ite_eq_left hr
    rw [h1]
    change pullAdd (hCap ρ) (f (R ω)) (fun _ => 0) y χ = _
    rw [hQ]
    simp
  simp_rw [h0]
  refine (hω (Q χ)).trans (ENNReal.ofReal_le_ofReal (hcov.trans_eq ?_))
  ring

/-- **The noise read through a bank chart is zero on the bank.** -/
theorem bank_noise (hρ : 0 < ρ) {Y : HField} {r : E} (hr : r ∈ F) {g : HField}
    (hY : Y = chartNoise F f ρ hρ (r, g)) (hg : N62_1Fin.Good Y) :
    boundaryValue (pullAdd (hCap ρ) (f r) (fun _ => 0) g : Fld (hCap ρ)) (Ioo (-(ρ / 4)) (ρ / 4)) 0 := by
  intro K hK hKH hKI Φ hΦ hc
  have e : points (hCap ρ) = halfDisk ρ := N25_5Fin.coe_hCap ρ
  obtain ⟨D, hD⟩ := hK.isBounded.exists_norm_le
  have hsm : ∀ᶠ n in atTop, ∀ z ∈ tsupport (thinTest (Φ n) n), z ∈ halfDisk ρ ∧ z ∈ Metric.closedBall 0 (ρ * (9 / 25)) := by
    have h0 : ∀ᶠ n in atTop, N59_2Fin.tn n * D < ρ / 4 := by
      have := N59_2Fin.tendsto_tn.mul_const D
      rw [zero_mul] at this
      exact this.eventually_lt_const (by positivity)
    filter_upwards [h0] with n hn z hz
    obtain ⟨w, hw, rfl⟩ := N59_2Fin.thin_tsupport hK (hΦ n) hz
    have h1 : w.re ∈ Ioo (-(ρ / 4)) (ρ / 4) := hKI ⟨w, hw, rfl⟩
    have h2 : (N59_2Fin.sq (N59_2Fin.tn n) w).re = w.re := N59_2Fin.sq_re _ _
    have h3 : (N59_2Fin.sq (N59_2Fin.tn n) w).im = N59_2Fin.tn n * w.im := N59_2Fin.sq_im _ _
    have h4 : 0 < N59_2Fin.tn n * w.im := mul_pos (N59_2Fin.tn_pos n) (hKH hw)
    have h5 : N59_2Fin.tn n * w.im ≤ ρ / 4 :=
      (mul_le_mul_of_nonneg_left ((Complex.im_le_norm w).trans (hD w hw)) (N59_2Fin.tn_pos n).le).trans hn.le
    have h6 : ‖N59_2Fin.sq (N59_2Fin.tn n) w‖ ≤ ρ * (9 / 25) := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply, h2, h3]
      have h7 : w.re * w.re ≤ (ρ / 4) * (ρ / 4) := by nlinarith [h1.1, h1.2]
      nlinarith [mul_le_mul h5 h5 h4.le (by positivity : 0 ≤ ρ / 4)]
    have h8 : 0 < (N59_2Fin.sq (N59_2Fin.tn n) w).im := by rw [h3]; exact h4
    refine ⟨⟨h8, ?_⟩, mem_closedBall_zero_iff.2 h6⟩
    rw [mem_ball_zero_iff]
    exact h6.trans_lt (by nlinarith)
  have h1 := N62_1Fin.bv_zero hg hK hKH hΦ hc
  refine ⟨?_, ?_⟩
  · filter_upwards [hsm] with n hn z hz
    exact e.symm ▸ (hn z hz).1
  simp only [zero_mul, sub_zero]
  refine h1.congr' ?_
  filter_upwards [hsm] with n hn
  have hH : tsupport (thinTest (Φ n) n) ⊆ points hWin := fun z hz => (hn z hz).1.1
  have hB : tsupport (thinTest (Φ n) n) ⊆ points (hCap ρ) := fun z hz => e.symm ▸ (hn z hz).1
  have hcut : cut ρ hρ (asTest hWin (thinTest (Φ n) n)) = asTest (hCap ρ) (thinTest (Φ n) n) := by
    refine DFunLike.ext _ _ fun z => ?_
    rw [cut_apply, N59_2Fin.asTest_thin hH, N59_2Fin.asTest_thin hB]
    by_cases hz : z ∈ tsupport (thinTest (Φ n) n)
    · rw [(cutB ρ hρ).one_of_mem_closedBall (hn z hz).2, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have h2 : Y = (pullAdd (hCap ρ) (f r) (fun _ => 0) g : Fld (hCap ρ)).comp (cut ρ hρ) :=
    hY.trans (ite_eq_left hr)
  rw [h2, ← hcut]
  rfl

end Chart

end IGBlueprint.PrintedIV
