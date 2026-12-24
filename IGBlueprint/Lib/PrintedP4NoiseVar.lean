import IGBlueprint.Lib.PrintedP4Decay
import IGBlueprint.Lib.N42_1FinFibLaw
import IGBlueprint.Lib.N21_2FinPull

/-!
# The noise given the pieces, pulled back by a chart which the pieces choose

`h - M` given a record `R` of the pieces has, along the record, at most the variance of the zero boundary field of a
set `W r`. If charts `f r` of the half plane into the half plane never increase the Green function above the half
plane's, the pulled back noise has no more variance than the zero boundary field.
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

/-- **The pulled back noise has no more variance than the zero boundary field.** -/
theorem sqBelow_pull (hGm : G ≤ mΩ) (hh : Measurable h) (hMm : Measurable M) (hmean : GreenGiven P G h M A)
    (hR : Measurable R) (hRG : MeasurableSpace.comap R inferInstance ≤ G)
    (hW : ∀ r, IsOpen (W r) ∧ W r ⊆ IGBlueprint.H) (hA : ∀ᵐ ω ∂P, A ω = W (R ω))
    (hgc : ∀ φ : HTest, Measurable fun r => gc (W r) φ φ)
    {f : E → ℂ → ℂ} (hfd : ∀ r, DifferentiableOn ℂ (f r) IGBlueprint.H) (hfi : ∀ r, InjOn (f r) IGBlueprint.H)
    (hfm : ∀ r, MapsTo (f r) IGBlueprint.H IGBlueprint.H)
    (hfR : ∀ z ∈ IGBlueprint.H, Measurable fun r => f r z)
    (hbd : ∀ (r : E) (φ : HTest), ∃ ψ : HTest, (∀ g : HField, pullAdd hWin (f r) (fun _ => 0) g φ = g ψ) ∧
      gc (W r) ψ ψ ≤ greenCov (points hWin) φ φ) :
    Measurable (fun ω => pullAdd hWin (f (R ω)) (fun _ => 0) (h ω - M ω)) ∧
      SqBelow P (fun ω => pullAdd hWin (f (R ω)) (fun _ => 0) (h ω - M ω)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  let N : Ω → HField := fun ω => h ω - M ω
  have hm : ∀ {k : Ω → HField}, Measurable k → ∀ ψ : HTest, Measurable fun ω => k ω ψ := fun hk ψ =>
    (LQGMetric.measurable_distOn_apply ψ).comp hk
  have hN : Measurable N := N25_2.measurable_fld_iff.2 fun ψ => (hm hh ψ).sub (hm hMm ψ)
  have hpull : Measurable fun p : HField × E => pullAdd hWin (f p.2) (fun _ => 0) p.1 :=
    N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) f (fun _ _ => 0) hfd hfi hfm hfR
      (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  refine ⟨hpull.comp (hN.prodMk hR), fun φ => ?_⟩
  let κ := condDistrib N R P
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
  have hsq : ∀ᵐ ω ∂P, ∀ ψ : HTest, ∫⁻ y, ENNReal.ofReal (y ψ ^ 2) ∂κ (R ω) ≤
      ENNReal.ofReal (gc (W (R ω)) ψ ψ) := by
    filter_upwards [hfib] with ω hω ψ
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
  have hg : Measurable fun p : E × HField =>
      ENNReal.ofReal (pullAdd hWin (f p.1) (fun _ => 0) p.2 φ ^ 2) :=
    (((LQGMetric.measurable_distOn_apply φ).comp (hpull.comp measurable_swap)).pow_const 2).ennreal_ofReal
  have e : (∫⁻ ω, ENNReal.ofReal (pullAdd hWin (f (R ω)) (fun _ => 0) (N ω) φ ^ 2) ∂P) =
      ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (pullAdd hWin (f (R ω)) (fun _ => 0) y φ ^ 2) ∂κ (R ω) ∂P := by
    rw [← lintegral_map (μ := P) (f := fun p : E × HField =>
      ENNReal.ofReal (pullAdd hWin (f p.1) (fun _ => 0) p.2 φ ^ 2)) (g := fun ω => (R ω, N ω)) hg (hR.prodMk hN),
      ← compProd_map_condDistrib hR.aemeasurable hN.aemeasurable, Measure.lintegral_compProd hg,
      lintegral_map (hg.lintegral_kernel_prod_right') hR]
  show (∫⁻ ω, ENNReal.ofReal (pullAdd hWin (f (R ω)) (fun _ => 0) (N ω) φ ^ 2) ∂P) ≤ _
  rw [e]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (greenCov (points hWin) φ φ)) ?_).trans_eq (by simp)
  filter_upwards [hsq] with ω hω
  obtain ⟨Q, hQ0, hQb⟩ := hbd (R ω) φ
  calc (∫⁻ y, ENNReal.ofReal (pullAdd hWin (f (R ω)) (fun _ => 0) y φ ^ 2) ∂κ (R ω))
      = ∫⁻ y, ENNReal.ofReal (y Q ^ 2) ∂κ (R ω) := lintegral_congr fun y => by rw [hQ0]
    _ ≤ ENNReal.ofReal (gc (W (R ω)) Q Q) := hω _
    _ ≤ ENNReal.ofReal (greenCov (points hWin) φ φ) := ENNReal.ofReal_le_ofReal hQb

end IGBlueprint.PrintedIV
