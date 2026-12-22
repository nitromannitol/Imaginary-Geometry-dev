import IGBlueprint.Lib.N29_7TerminalLimit
import IGBlueprint.Lib.N25_2FieldBasics
import InteractingSLE.GFF.LocalSets.PointVariance
import LQGMetric.Field.MarkovWeyl3
import LQGMetric.Field.Measurable
import LQGMetric.Field.HarmLocA

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric TopologicalSpace Laplacian
open scoped ENNReal Real Classical NNReal

/-! Node 29.7, terminal field: the conditional means converge locally
uniformly to a harmonic function. -/
namespace IGBlueprint.Lib.N29_7.Mean
open IGBlueprint IGBlueprint.Lib InteractingSLE.GFF LQGMetric

/-! ### Gaussian mixtures -/

theorem mixture_second {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y d s : Ω → ℝ} (hY : Measurable Y) (hd : Measurable d) (hs : Measurable s)
    (h : ∀ c : ℝ, ∫ x, cis (c * Y x) ∂μ
      = ∫ x, charGaussian (c * d x) (c ^ 2 * s x ^ 2) ∂μ) :
    ∫⁻ x, ENNReal.ofReal (Y x ^ 2) ∂μ = ∫⁻ x, ENNReal.ofReal (d x ^ 2 + s x ^ 2) ∂μ ∧
    (Integrable Y μ → ∫ x, Y x ∂μ = ∫ x, d x ∂μ) := by
  set γ : Measure ℝ := gaussianReal 0 1 with hγ
  set T : Ω × ℝ → ℝ := fun p => d p.1 + s p.1 * p.2 with hTdef
  have hT : Measurable T := (hd.comp measurable_fst).add ((hs.comp measurable_fst).mul measurable_snd)
  have hlaw : μ.map Y = (μ.prod γ).map T := by
    apply Measure.ext_of_charFun
    funext c
    have hcont : Continuous fun t : ℝ => Complex.exp ((c : ℂ) * (t : ℂ) * Complex.I) := by
      fun_prop
    rw [charFun_apply_real, charFun_apply_real,
      integral_map hY.aemeasurable hcont.aestronglyMeasurable,
      integral_map hT.aemeasurable hcont.aestronglyMeasurable]
    have hbd : Integrable (fun p : Ω × ℝ => Complex.exp ((c : ℂ) * (T p : ℂ) * Complex.I))
        (μ.prod γ) := by
      refine Integrable.of_bound (hcont.measurable.comp hT).aestronglyMeasurable 1
        (ae_of_all _ fun p => ?_)
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    rw [integral_prod _ hbd]
    have hin (x : Ω) : ∫ t, Complex.exp ((c : ℂ) * (T (x, t) : ℂ) * Complex.I) ∂γ
        = charGaussian (c * d x) (c ^ 2 * s x ^ 2) := by
      have he (t : ℝ) : Complex.exp ((c : ℂ) * (T (x, t) : ℂ) * Complex.I)
          = Complex.exp ((c : ℂ) * (d x : ℂ) * Complex.I)
            * Complex.exp (((c * s x : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [hTdef]
        push_cast
        ring
      simp_rw [he]
      rw [integral_const_mul, ← charFun_apply_real, hγ, charFun_gaussianReal, ← Complex.exp_add]
      unfold charGaussian
      congr 1
      push_cast
      ring
    simp_rw [hin]
    rw [← h c]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show Complex.exp ((c : ℂ) * (Y x : ℂ) * Complex.I) = cis (c * Y x)
    unfold cis
    push_cast
    rfl
  have h2 : MemLp (fun t : ℝ => t) 2 γ := by
    change MemLp id 2 γ
    rw [hγ]
    exact memLp_id_gaussianReal 2
  have h1 : Integrable (fun t : ℝ => t) γ := h2.integrable (by norm_num)
  have hmean : ∫ t, t ∂γ = 0 := by rw [hγ]; exact integral_id_gaussianReal
  have hsq : ∫ t, t ^ 2 ∂γ = 1 := by
    have hv := variance_of_integral_eq_zero (μ := γ) (X := fun t => t) aemeasurable_id hmean
    rw [← hv, hγ]
    change Var[id; gaussianReal 0 1] = 1
    rw [variance_id_gaussianReal]
    simp
  refine ⟨?_, fun hi => ?_⟩
  · have hm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2) := by fun_prop
    rw [← lintegral_map hm hY, hlaw, lintegral_map hm hT, lintegral_prod (fun z => ENNReal.ofReal (T z ^ 2)) (hm.comp hT).aemeasurable]
    refine lintegral_congr fun x => ?_
    have he : (fun t => T (x, t) ^ 2)
        = fun t => d x ^ 2 + (2 * d x * s x) * t + s x ^ 2 * t ^ 2 := by
      funext t; simp only [hTdef]; ring
    have i1 : Integrable (fun t => d x ^ 2 + (2 * d x * s x) * t) γ :=
      (integrable_const _).add (h1.const_mul _)
    have i2 : Integrable (fun t => s x ^ 2 * t ^ 2) γ := h2.integrable_sq.const_mul _
    have hint : Integrable (fun t => T (x, t) ^ 2) γ := by rw [he]; exact i1.add i2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => sq_nonneg _), he,
      integral_add i1 i2, integral_add (integrable_const _) (h1.const_mul _),
      integral_const, integral_const_mul, integral_const_mul, hmean, hsq]
    simp
  · have hiμ : Integrable (fun t : ℝ => t) (μ.map Y) :=
      (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).2 hi
    have hiT : Integrable T (μ.prod γ) := by
      rw [hlaw] at hiμ
      exact (integrable_map_measure aestronglyMeasurable_id hT.aemeasurable).1 hiμ
    have e1 : ∫ x, Y x ∂μ = ∫ t, t ∂(μ.map Y) :=
      (integral_map hY.aemeasurable aestronglyMeasurable_id).symm
    rw [e1, hlaw, integral_map (f := fun t : ℝ => t) hT.aemeasurable aestronglyMeasurable_id,
      integral_prod _ hiT]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∫ t, d x + s x * t ∂γ = d x
    rw [integral_add (integrable_const _) (h1.const_mul _), integral_const, integral_const_mul,
      hmean]
    simp

/-! ### The martingale bound -/

theorem norm_charGaussian (m v : ℝ) : ‖charGaussian m v‖ = Real.exp (-v / 2) := by
  unfold charGaussian
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

theorem cut_bound {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration ℕ mΩ) {S : Type} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν]
    (Y : Ω → S → ℝ) (d : ℕ → Ω → S → ℝ) (v : ℕ → S → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y))
    (hd : ∀ n, @Measurable (Ω × S) ℝ (@Prod.instMeasurableSpace Ω S (F n) _) _
      (Function.uncurry (d n)))
    (hv : ∀ n z x, 0 ≤ v n z x)
    (h : ∀ n z (c : ℝ), condExp (F n) P (fun x => cis (c * Y x z))
      =ᵐ[P] fun x => charGaussian (c * d n x z) (c ^ 2 * v n z x))
    (h0 : ∀ z x, d 0 x z = 0)
    {A : Set Ω} (hA : MeasurableSet[F 0] A) {L : ℝ}
    (hL : ∀ᵐ z ∂ν, ∀ᵐ x ∂P, x ∈ A → v 0 z x ≤ L) :
    ∀ᵐ x ∂P, x ∈ A →
      (∃ C : ℝ, ∀ n, ∫⁻ z, ENNReal.ofReal (d n x z ^ 2) ∂ν ≤ ENNReal.ofReal C) ∧
      ∀ᵐ z ∂ν, ∃ l, Tendsto (fun n => d n x z) atTop (𝓝 l) := by
  have hle (n : ℕ) : F n ≤ mΩ := F.le n
  have hAn (n : ℕ) : MeasurableSet[F n] A := F.mono (Nat.zero_le n) _ hA
  have hAm : MeasurableSet A := hle 0 _ hA
  have hYz (z : S) : Measurable fun x => Y x z := hY.comp (measurable_id.prodMk measurable_const)
  have hdF (n : ℕ) (z : S) : Measurable[F n] fun x => d n x z := by
    letI : MeasurableSpace Ω := F n
    exact (hd n).comp (measurable_id.prodMk measurable_const)
  have hdm (n : ℕ) : Measurable (Function.uncurry (d n)) :=
    (hd n).mono (by
      refine sup_le_sup (MeasurableSpace.comap_mono (hle n)) le_rfl) le_rfl
  -- the two moment identities on sets of the past
  have key (n : ℕ) (z : S) (E : Set Ω) (hE : MeasurableSet[F n] E) :
      ∫⁻ x in E, ENNReal.ofReal (Y x z ^ 2) ∂P
          = ∫⁻ x in E, ENNReal.ofReal (d n x z ^ 2 + v n z x) ∂P ∧
      (Integrable (fun x => Y x z) (P.restrict E) →
        ∫ x in E, Y x z ∂P = ∫ x in E, d n x z ∂P) := by
    set w : Ω → ℝ := fun x => -2 * Real.log ‖condExp (F n) P (fun x => cis (Y x z)) x‖ with hw
    have hwm : Measurable[F n] w :=
      (Real.measurable_log.comp stronglyMeasurable_condExp.norm.measurable).const_mul _
    have hwv : w =ᵐ[P] v n z := by
      filter_upwards [h n z 1] with x hx
      simp only [one_mul, one_pow] at hx
      simp only [hw, hx, norm_charGaussian, Real.log_exp]
      ring
    set s : Ω → ℝ := fun x => Real.sqrt (w x) with hs
    have hsm : Measurable s := (hwm.mono (hle n) le_rfl).sqrt
    have hsv : ∀ᵐ x ∂P, s x ^ 2 = v n z x := by
      filter_upwards [hwv] with x hx
      simp only [hs, hx, Real.sq_sqrt (hv n z x)]
    have hmix := mixture_second (μ := P.restrict E) (Y := fun x => Y x z) (d := fun x => d n x z)
      (s := s) (hYz z) ((hdF n z).mono (hle n) le_rfl) hsm (fun c => by
        have hi : Integrable (fun x => cis (c * Y x z)) P := by
          refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
          · exact (Complex.continuous_exp.measurable.comp
              ((Complex.continuous_ofReal.measurable.comp ((hYz z).const_mul c)).mul_const
                Complex.I)).aestronglyMeasurable
          · unfold cis
            rw [Complex.norm_exp_ofReal_mul_I]
        rw [← setIntegral_condExp (hle n) hi hE]
        refine setIntegral_congr_ae (hle n _ hE) ?_
        filter_upwards [h n z c, hsv] with x hx hx' _
        rw [hx, hx'])
    refine ⟨?_, hmix.2⟩
    rw [hmix.1]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hsv] with x hx
    rw [hx]
  have hdY (n : ℕ) (z : S) (E : Set Ω) (hE : MeasurableSet[F n] E) :
      ∫⁻ x in E, ENNReal.ofReal (d n x z ^ 2) ∂P ≤ ∫⁻ x in E, ENNReal.ofReal (Y x z ^ 2) ∂P := by
    rw [(key n z E hE).1]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hv n z x))
  have hY0 : ∀ᵐ z ∂ν, ∫⁻ x in A, ENNReal.ofReal (Y x z ^ 2) ∂P ≤ ENNReal.ofReal L := by
    filter_upwards [hL] with z hz
    rw [(key 0 z A hA).1]
    calc ∫⁻ x in A, ENNReal.ofReal (d 0 x z ^ 2 + v 0 z x) ∂P
        ≤ ∫⁻ _ in A, ENNReal.ofReal L ∂P := by
          refine setLIntegral_mono_ae aemeasurable_const ?_
          filter_upwards [hz] with x hx hxA
          apply ENNReal.ofReal_le_ofReal
          rw [h0]
          simpa using hx hxA
      _ = ENNReal.ofReal L * P A := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal L := mul_le_of_le_one_right' prob_le_one
  set Z : Ω → S → ℝ := fun x z => A.indicator (fun x => Y x z) x with hZ
  set a : ℕ → Ω → S → ℝ := fun n x z => A.indicator (fun x => d n x z) x with ha
  have hZm : Measurable (Function.uncurry Z) := by
    have e : Function.uncurry Z = (Prod.fst ⁻¹' A).indicator (Function.uncurry Y) := by
      funext p
      simp [hZ, Function.uncurry, indicator, mem_preimage]
    rw [e]
    exact hY.indicator (measurable_fst hAm)
  have ham (n : ℕ) : @Measurable (Ω × S) ℝ (@Prod.instMeasurableSpace Ω S (F n) _) _
      (Function.uncurry (a n)) := by
    letI : MeasurableSpace Ω := F n
    have e : Function.uncurry (a n) = (Prod.fst ⁻¹' A).indicator (Function.uncurry (d n)) := by
      funext p
      simp [ha, Function.uncurry, indicator, mem_preimage]
    rw [e]
    exact (hd n).indicator (measurable_fst (hAn n))
  have hZsq (z : S) (E : Set Ω) (hE : MeasurableSet E) :
      ∫⁻ x in E, ENNReal.ofReal (Z x z ^ 2) ∂P
        = ∫⁻ x in E ∩ A, ENNReal.ofReal (Y x z ^ 2) ∂P := by
    rw [inter_comm, ← Measure.restrict_restrict hAm, ← lintegral_indicator hAm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A <;> simp [hZ, hx]
  have hasq (n : ℕ) (z : S) (E : Set Ω) (hE : MeasurableSet E) :
      ∫⁻ x in E, ENNReal.ofReal (a n x z ^ 2) ∂P
        = ∫⁻ x in E ∩ A, ENNReal.ofReal (d n x z ^ 2) ∂P := by
    rw [inter_comm, ← Measure.restrict_restrict hAm, ← lintegral_indicator hAm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A <;> simp [ha, hx]
  have haZ (n : ℕ) (z : S) (E : Set Ω) (hE : MeasurableSet[F n] E) :
      ∫⁻ x in E, ENNReal.ofReal (a n x z ^ 2) ∂P ≤ ∫⁻ x in E, ENNReal.ofReal (Z x z ^ 2) ∂P := by
    rw [hasq n z E (hle n _ hE), hZsq z E (hle n _ hE)]
    exact hdY n z _ (hE.inter (hAn n))
  have hL2 (f : Ω → ℝ) (hf : Measurable f) (hfi : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≠ ⊤) :
      Integrable f P := by
    have hsq : Integrable (fun x => f x ^ 2) P :=
      (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x => sq_nonneg _)).1 hfi
    exact ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hsq).integrable (by norm_num)
  have hmart : ∀ᵐ z ∂ν, (∀ n, (fun x => a n x z) =ᵐ[P] condExp (F n) P (fun x => Z x z)) := by
    filter_upwards [hY0] with z hz
    intro n
    have hZi : ∫⁻ x, ENNReal.ofReal (Z x z ^ 2) ∂P ≠ ⊤ := by
      have := hZsq z univ MeasurableSet.univ
      rw [Measure.restrict_univ, univ_inter] at this
      rw [this]
      exact (hz.trans_lt ENNReal.ofReal_lt_top).ne
    have hai : ∫⁻ x, ENNReal.ofReal (a n x z ^ 2) ∂P ≠ ⊤ := by
      have := haZ n z univ MeasurableSet.univ
      rw [Measure.restrict_univ] at this
      exact ne_top_of_le_ne_top hZi this
    have hZz : Measurable fun x => Z x z := (hYz z).indicator hAm
    have haz : Measurable[F n] fun x => a n x z := (hdF n z).indicator (hAn n)
    have hZint : Integrable (fun x => Z x z) P := hL2 _ hZz hZi
    have haint : Integrable (fun x => a n x z) P := hL2 _ (haz.mono (hle n) le_rfl) hai
    refine ae_eq_condExp_of_forall_setIntegral_eq (hle n) hZint
      (fun _ _ _ => haint.integrableOn) (fun E hE _ => ?_)
      haz.stronglyMeasurable.aestronglyMeasurable
    have hEA : MeasurableSet[F n] (E ∩ A) := hE.inter (hAn n)
    have e1 : ∫ x in E, a n x z ∂P = ∫ x in E ∩ A, d n x z ∂P := by
      simp only [ha]
      exact setIntegral_indicator hAm
    have e2 : ∫ x in E, Z x z ∂P = ∫ x in E ∩ A, Y x z ∂P := by
      simp only [hZ]
      exact setIntegral_indicator hAm
    rw [e1, e2]
    refine ((key n z _ hEA).2 ?_).symm
    have : IntegrableOn (fun x => Z x z) (E ∩ A) P := hZint.integrableOn
    refine this.congr_fun (fun x hx => ?_) (hle n _ hEA)
    simp [hZ, hx.2]
  -- convergence at almost every point
  have hconv : ∀ᵐ x ∂P, ∀ᵐ z ∂ν, x ∈ A → ∃ l, Tendsto (fun n => d n x z) atTop (𝓝 l) := by
    have hmeas : MeasurableSet
        {p : Ω × S | p.1 ∈ A → ∃ l, Tendsto (fun n => d n p.1 p.2) atTop (𝓝 l)} := by
      have h2 : MeasurableSet {p : Ω × S | ∃ l, Tendsto (fun n => d n p.1 p.2) atTop (𝓝 l)} :=
        measurableSet_exists_tendsto fun n => hdm n
      exact (measurable_fst hAm).imp h2
    rw [Measure.ae_ae_comm hmeas]
    filter_upwards [hmart] with z hz
    have hz' := ae_all_iff.2 hz
    filter_upwards [hz', tendsto_ae_condExp (μ := P) (ℱ := F) (fun x => Z x z)] with x hx hc hxA
    refine ⟨_, hc.congr fun n => ?_⟩
    rw [← hx n]
    simp [ha, hxA]
  -- uniform square integral bound
  set W : Ω → ℝ≥0∞ := fun x => ∫⁻ z, ENNReal.ofReal (Z x z ^ 2) ∂ν with hW
  have hZ2 : Measurable fun p : Ω × S => ENNReal.ofReal (Z p.1 p.2 ^ 2) :=
    (hZm.pow_const 2).ennreal_ofReal
  have hWm : Measurable W := hZ2.lintegral_prod_right'
  have hWE (E : Set Ω) : ∫⁻ x in E, W x ∂P
      = ∫⁻ z, ∫⁻ x in E, ENNReal.ofReal (Z x z ^ 2) ∂P ∂ν :=
    lintegral_lintegral_swap hZ2.aemeasurable
  have hWfin : ∫⁻ x, W x ∂P ≠ ⊤ := by
    have := hWE univ
    rw [Measure.restrict_univ] at this
    rw [this]
    refine (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal L) ?_) ?_).ne
    · filter_upwards [hY0] with z hz
      have := hZsq z univ MeasurableSet.univ
      rw [Measure.restrict_univ, univ_inter] at this
      rw [this]
      exact hz
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hWae : ∀ᵐ x ∂P, W x < ⊤ := ae_lt_top hWm hWfin
  set w : Ω → ℝ := fun x => (W x).toReal with hwdef
  have hwi : Integrable w P := integrable_toReal_of_lintegral_ne_top hWm.aemeasurable hWfin
  have hbound (n : ℕ) : ∀ᵐ x ∂P, ∫⁻ z, ENNReal.ofReal (a n x z ^ 2) ∂ν
      ≤ ENNReal.ofReal (condExp (F n) P w x) := by
    set G : Ω → ℝ≥0∞ := fun x => ∫⁻ z, ENNReal.ofReal (a n x z ^ 2) ∂ν with hG
    have hGm : Measurable[F n] G := by
      letI : MeasurableSpace Ω := F n
      exact (((ham n).pow_const 2).ennreal_ofReal).lintegral_prod_right'
    have hGE (E : Set Ω) (hE : MeasurableSet[F n] E) :
        ∫⁻ x in E, G x ∂P ≤ ∫⁻ x in E, W x ∂P := by
      have hm2 : Measurable fun p : Ω × S => ENNReal.ofReal (a n p.1 p.2 ^ 2) := by
        have : Measurable (Function.uncurry (a n)) := (ham n).mono
          (sup_le_sup (MeasurableSpace.comap_mono (hle n)) le_rfl) le_rfl
        exact (this.pow_const 2).ennreal_ofReal
      rw [hWE, lintegral_lintegral_swap hm2.aemeasurable]
      exact lintegral_mono fun z => haZ n z E hE
    have hGfin : ∫⁻ x, G x ∂P ≠ ⊤ := by
      have := hGE univ MeasurableSet.univ
      rw [Measure.restrict_univ] at this
      exact ne_top_of_le_ne_top hWfin this
    have hGae : ∀ᵐ x ∂P, G x < ⊤ := ae_lt_top (hGm.mono (hle n) le_rfl) hGfin
    set g : Ω → ℝ := fun x => (G x).toReal with hgdef
    have hgi : Integrable g P :=
      integrable_toReal_of_lintegral_ne_top (hGm.mono (hle n) le_rfl).aemeasurable hGfin
    have hgm : Measurable[F n] g := hGm.ennreal_toReal
    have hgle : g ≤ᵐ[P] condExp (F n) P w := by
      refine ae_le_of_ae_le_trim (hm := hle n) ?_
      have hc : StronglyMeasurable[F n] (condExp (F n) P w) := stronglyMeasurable_condExp
      refine ae_le_of_forall_setIntegral_le (hgi.trim (hle n) hgm.stronglyMeasurable)
        (integrable_condExp.trim (hle n) hc) (fun E hE _ => ?_)
      rw [← setIntegral_trim (hle n) hgm.stronglyMeasurable hE,
        ← setIntegral_trim (hle n) hc hE, setIntegral_condExp (hle n) hwi hE]
      simp only [hgdef, hwdef]
      rw [integral_toReal (hGm.mono (hle n) le_rfl).aemeasurable (ae_restrict_of_ae hGae),
        integral_toReal hWm.aemeasurable (ae_restrict_of_ae hWae)]
      refine ENNReal.toReal_mono ?_ (hGE E hE)
      exact ne_top_of_le_ne_top hWfin (setLIntegral_le_lintegral _ _)
    filter_upwards [hgle, hGae] with x hx hfin
    change G x ≤ _
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal hx
  filter_upwards [hconv, ae_all_iff.2 hbound, tendsto_ae_condExp (μ := P) (ℱ := F) w]
    with x hc hb ht hxA
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := ht.bddAbove_range
    refine ⟨C, fun n => le_trans (le_of_eq (lintegral_congr fun z => ?_))
      ((hb n).trans (ENNReal.ofReal_le_ofReal (hC (mem_range_self n))))⟩
    simp [ha, hxA]
  · filter_upwards [hc] with z hz
    exact hz hxA

/-! ### The analytic limit -/

theorem harmonic_uniform_limit (w : ℂ) {r : ℝ} (hr : 0 < r) (g : ℕ → ℂ → ℝ)
    (hg : ∀ n, InnerProductSpace.HarmonicOnNhd (g n) (ball w (4 * r))) {C : ℝ}
    (hC : ∀ n, ∫⁻ z in closedBall w (3 * r), ENNReal.ofReal (g n z ^ 2) ≤ ENNReal.ofReal C)
    (hlim : ∀ᵐ z ∂volume.restrict (closedBall w (3 * r)),
      ∃ l, Tendsto (fun n => g n z) atTop (𝓝 l)) :
    ∃ f, TendstoUniformlyOn g f atTop (closedBall w r) ∧
      InnerProductSpace.HarmonicOnNhd f (ball w r) := by
  set K := closedBall w (3 * r) with hK
  set μ := volume.restrict K with hμ
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hKU : K ⊆ ball w (4 * r) := closedBall_subset_ball (by linarith)
  have hcont (n : ℕ) : ContinuousOn (g n) (ball w (4 * r)) := fun x hx =>
    (hg n x hx).1.continuousAt.continuousWithinAt
  have hsm (n : ℕ) : AEStronglyMeasurable (g n) μ :=
    ((hcont n).mono hKU).aestronglyMeasurable isClosed_closedBall.measurableSet
  have hgi (n : ℕ) : Integrable (g n) μ :=
    ((hcont n).mono hKU).integrableOn_compact (isCompact_closedBall _ _)
  have hg2 (n : ℕ) : Integrable (fun z => g n z ^ 2) μ :=
    (((hcont n).mono hKU).pow 2).integrableOn_compact (isCompact_closedBall _ _)
  set f0 : ℂ → ℝ := fun z => limUnder atTop fun n => g n z with hf0
  have hae : ∀ᵐ z ∂μ, Tendsto (fun n => g n z) atTop (𝓝 (f0 z)) := by
    filter_upwards [hlim] with z hz
    exact tendsto_nhds_limUnder hz
  have hf0m : AEStronglyMeasurable f0 μ := aestronglyMeasurable_of_tendsto_ae atTop hsm hae
  have hf02 : ∫⁻ z, ENNReal.ofReal (f0 z ^ 2) ∂μ ≤ ENNReal.ofReal C := by
    have he : ∫⁻ z, ENNReal.ofReal (f0 z ^ 2) ∂μ
        = ∫⁻ z, liminf (fun n => ENNReal.ofReal (g n z ^ 2)) atTop ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with z hz
      exact ((ENNReal.tendsto_ofReal (hz.pow 2)).liminf_eq).symm
    rw [he]
    refine le_trans (lintegral_liminf_le' fun n => ((hsm n).aemeasurable.pow_const 2).ennreal_ofReal) ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall hC)
  have hf0i2 : Integrable (fun z => f0 z ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf0m.pow 2) (ae_of_all _ fun x => sq_nonneg _)).1
      (hf02.trans_lt ENNReal.ofReal_lt_top).ne
  have hf0L : MemLp f0 2 μ := (memLp_two_iff_integrable_sq hf0m).2 hf0i2
  have hf0i : Integrable f0 μ := hf0L.integrable (by norm_num)
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hint (f : ℂ → ℝ) (hfm : AEStronglyMeasurable (fun z => f z ^ 2) μ)
      (hf : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ ≤ ENNReal.ofReal C) : ∫ z, f z ^ 2 ∂μ ≤ C' := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) hfm]
    refine ENNReal.toReal_le_of_le_ofReal hC'0 (hf.trans (ENNReal.ofReal_le_ofReal ?_))
    exact le_max_left _ _
  have hL1 : Tendsto (fun n => ∫ z, |g n z - f0 z| ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set R := 8 * C' / ε + 1 with hR
    have hR0 : 0 < R := by positivity
    have hmin (n : ℕ) : AEStronglyMeasurable (fun z => min |g n z - f0 z| R) μ :=
      ((continuous_abs.comp_aestronglyMeasurable ((hsm n).sub hf0m)).aemeasurable.min
        aemeasurable_const).aestronglyMeasurable
    have hmini (n : ℕ) : Integrable (fun z => min |g n z - f0 z| R) μ :=
      Integrable.of_bound (hmin n) R (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hR0.le)]
        exact min_le_right _ _)
    have hdct : Tendsto (fun n => ∫ z, min |g n z - f0 z| R ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => R) hmin (integrable_const _)
        (fun n => ae_of_all _ fun z => ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hR0.le)]
        exact min_le_right _ _
      · filter_upwards [hae] with z hz
        have h1 : Tendsto (fun n => |g n z - f0 z|) atTop (𝓝 0) := by
          simpa using (hz.sub_const (f0 z)).abs
        simpa [min_eq_left hR0.le] using h1.min (tendsto_const_nhds (x := R))
    rw [integral_zero] at hdct
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdct (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hsub2 : Integrable (fun z => (g n z - f0 z) ^ 2) μ :=
      (memLp_two_iff_integrable_sq ((hsm n).sub hf0m)).1
        (((memLp_two_iff_integrable_sq (hsm n)).2 (hg2 n)).sub hf0L)
    have h4 : ∫ z, (g n z - f0 z) ^ 2 ∂μ ≤ 4 * C' := by
      have hstep : ∫ z, (g n z - f0 z) ^ 2 ∂μ ≤ ∫ z, 2 * g n z ^ 2 + 2 * f0 z ^ 2 ∂μ := by
        refine integral_mono hsub2 (((hg2 n).const_mul 2).add (hf0i2.const_mul 2)) fun z => ?_
        nlinarith [sq_nonneg (g n z + f0 z)]
      rw [integral_add ((hg2 n).const_mul 2) (hf0i2.const_mul 2), integral_const_mul,
        integral_const_mul] at hstep
      have a1 := hint (g n) ((hsm n).pow 2) (hC n)
      have a2 := hint f0 (hf0m.pow 2) hf02
      linarith
    have hsplit : ∫ z, |g n z - f0 z| ∂μ
        ≤ ∫ z, min |g n z - f0 z| R ∂μ + (∫ z, (g n z - f0 z) ^ 2 ∂μ) / R := by
      rw [← integral_div, ← integral_add (hmini n) (hsub2.div_const R)]
      refine integral_mono ((hgi n).sub hf0i).abs ((hmini n).add (hsub2.div_const R)) fun z => ?_
      rcases le_total |g n z - f0 z| R with hc | hc
      · rw [min_eq_left hc]
        exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hR0.le)
      · rw [min_eq_right hc]
        refine le_add_of_nonneg_of_le hR0.le ?_
        rw [le_div_iff₀ hR0, ← sq_abs (g n z - f0 z), sq]
        exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    have hsmall : (∫ z, (g n z - f0 z) ^ 2 ∂μ) / R < ε / 2 := by
      rw [div_lt_iff₀ hR0]
      have : ε / 2 * R = 4 * C' + ε / 2 := by
        rw [hR]; field_simp; ring
      linarith
    have hm := hN n hn
    rw [Real.dist_eq, sub_zero] at hm
    have hm' := (le_abs_self _).trans_lt hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => abs_nonneg _)]
    linarith
  -- mean value against a bump
  set m := r ^ 2 * bumpMass with hm
  have hm0 : 0 < m := mul_pos (pow_pos hr 2) bumpMass_pos
  set M := expNegInvGlue 1 with hM
  have hM0 : 0 ≤ M := expNegInvGlue.nonneg _
  have hball (x : ℂ) (hx : x ∈ closedBall w r) : closedBall x r ⊆ K := by
    intro y hy
    rw [mem_closedBall] at hx hy
    rw [hK, mem_closedBall]
    linarith [dist_triangle y x w]
  have hbm (x : ℂ) : AEStronglyMeasurable (bumpFun x r) μ :=
    (contDiff_bumpFun x r).continuous.aestronglyMeasurable
  have hbb (x y : ℂ) : ‖bumpFun x r y‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (bumpFun_nonneg _ _ _)]
    exact bumpFun_le _ _ _
  have hprod (x : ℂ) (f : ℂ → ℝ) (hf : Integrable f μ) :
      Integrable (fun y => f y * bumpFun x r y) μ :=
    hf.mul_bdd (hbm x) (ae_of_all _ (hbb x))
  set f : ℂ → ℝ := fun x => (∫ y, f0 y * bumpFun x r y ∂μ) / m with hfdef
  have hmv (n : ℕ) (x : ℂ) (hx : x ∈ closedBall w r) :
      g n x = (∫ y, g n y * bumpFun x r y ∂μ) / m := by
    have h1 := integral_mul_bumpFun_of_harmonic isOpen_ball (hg n) hr ((hball x hx).trans hKU)
    have h2 : ∫ y, g n y * bumpFun x r y ∂μ = ∫ y, g n y * bumpFun x r y := by
      rw [hμ]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have : r ≤ dist y x := by
        by_contra hc
        exact hy (hball x hx (mem_closedBall.2 (not_le.1 hc).le))
      rw [bumpFun_eq_zero hr this, mul_zero]
    rw [h2, h1, ← hm, mul_div_cancel_right₀ _ hm0.ne']
  have hunif : TendstoUniformlyOn g f atTop (closedBall w r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hT : Tendsto (fun n => M / m * ∫ z, |g n z - f0 z| ∂μ) atTop (𝓝 0) := by
      simpa using hL1.const_mul (M / m)
    filter_upwards [hT.eventually (gt_mem_nhds hε)] with n hn x hx
    refine lt_of_le_of_lt ?_ hn
    rw [dist_comm, Real.dist_eq, hmv n x hx]
    simp only [hfdef]
    rw [div_sub_div_same, ← integral_sub (hprod x _ (hgi n)) (hprod x _ hf0i), abs_div,
      abs_of_pos hm0, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hm0.le
    rw [← integral_const_mul]
    refine le_trans (abs_integral_le_integral_abs) (integral_mono ?_ ?_ fun y => ?_)
    · exact ((hprod x _ (hgi n)).sub (hprod x _ hf0i)).abs
    · exact ((hgi n).sub hf0i).abs.const_mul M
    · rw [← sub_mul, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hbb x y)
        (abs_nonneg _)
  refine ⟨f, hunif, ?_⟩
  -- harmonicity of the limit, by Weyl's lemma
  set V : Opens ℂ := ⟨ball w r, isOpen_ball⟩ with hV
  have hsubV : ball w r ⊆ ball w (4 * r) := ball_subset_ball (by linarith)
  have hunifV : TendstoUniformlyOn g f atTop (ball w r) := hunif.mono ball_subset_closedBall
  have hfc : ContinuousOn f (ball w r) :=
    hunifV.continuousOn (Frequently.of_forall fun n => (hcont n).mono hsubV)
  have hfl : LocallyIntegrableOn f (points V) := hfc.locallyIntegrableOn isOpen_ball.measurableSet
  have hweak : ∀ ψ : MarkovZB.zsSub (V : Set ℂ),
      (regular V f) (MarkovHarm.cmTestOn ψ) = 0 := by
    intro ψ
    rw [N25_2.regular_apply hfl]
    have hψ : (ψ : ℂ → ℝ) ∈ QuantumZipper.zeroSpace (V : Set ℂ) := ψ.2
    set p : ℂ → ℝ := (ψ : ℂ → ℝ) with hp
    have hp2 : ContDiff ℝ 2 p := hψ.1.of_le (WithTop.coe_le_coe.2 le_top)
    have hpc : HasCompactSupport p := hψ.2.1
    have hpV : tsupport p ⊆ ball w r := hψ.2.2
    have hΔc : Continuous (Δ p) := by
      have : ContDiff ℝ 0 (Δ p) := by
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
        have h2 : Continuous (iteratedFDeriv ℝ 2 p) := hp2.continuous_iteratedFDeriv le_rfl
        rw [contDiff_zero]
        exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![1, 1]).continuous.comp
          h2).add ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ
            ![Complex.I, Complex.I]).continuous.comp h2)
      exact this.continuous
    have hΔ0 (z : ℂ) (hz : z ∉ tsupport p) : Δ p z = 0 := by
      have h0 : p =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      rw [(InnerProductSpace.laplacian_congr_nhds h0).eq_of_nhds]
      simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_zero_fun]
    set Q := tsupport p with hQ
    have hQc : IsCompact Q := hpc
    have hset (u : ℂ → ℝ) : ∫ z, u z * Δ p z = ∫ z in Q, u z * Δ p z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [hΔ0 z hz, mul_zero]).symm
    have hzero (n : ℕ) : ∫ z in Q, g n z * Δ p z = 0 := by
      rw [← hset]
      exact LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic isOpen_ball
        (fun z hz => hg n z (hsubV hz)) hp2 hpc hpV
    have hlimQ : Tendsto (fun n => ∫ z in Q, g n z * Δ p z) atTop (𝓝 (∫ z in Q, f z * Δ p z)) := by
      have hfin : IsFiniteMeasure (volume.restrict Q) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hQc.measure_lt_top⟩
      obtain ⟨B, hB⟩ := hQc.exists_bound_of_continuousOn (hfc.mono hpV)
      obtain ⟨B', hB'⟩ := hQc.exists_bound_of_continuousOn hΔc.continuousOn
      have hev : ∀ᶠ n in atTop, ∀ z ∈ Q, ‖g n z‖ ≤ B + 1 := by
        have := Metric.tendstoUniformlyOn_iff.1 (hunifV.mono hpV) 1 one_pos
        filter_upwards [this] with n hn z hz
        have h1 := hn z hz
        rw [dist_comm, dist_eq_norm] at h1
        calc ‖g n z‖ = ‖f z + (g n z - f z)‖ := by ring_nf
          _ ≤ ‖f z‖ + ‖g n z - f z‖ := norm_add_le _ _
          _ ≤ B + 1 := add_le_add (hB z hz) h1.le
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (B + 1) * B')
        (Eventually.of_forall fun n => ?_) ?_ (integrable_const _) ?_
      · exact ((((hcont n).mono (hpV.trans hsubV)).mul hΔc.continuousOn)).aestronglyMeasurable
          hQc.measurableSet
      · filter_upwards [hev] with n hn
        filter_upwards [ae_restrict_mem hQc.measurableSet] with z hz
        rw [norm_mul]
        exact mul_le_mul (hn z hz) (hB' z hz) (norm_nonneg _)
          ((norm_nonneg _).trans (hn z hz))
      · filter_upwards [ae_restrict_mem hQc.measurableSet] with z hz
        exact ((hunifV.mono hpV).tendsto_at hz).mul_const _
    have hfz : ∫ z, f z * Δ p z = 0 := by
      rw [hset]
      exact tendsto_nhds_unique hlimQ (by simp_rw [hzero]; exact tendsto_const_nhds)
    have he : (fun z => f z * (MarkovHarm.cmTestOn ψ) z)
        = fun z => -(2 * π)⁻¹ * (f z * Δ p z) := by
      funext z
      rw [MarkovHarm.cmTestOn_apply, cmTest_apply]
      change f z * (-(2 * π)⁻¹ * Δ p z) = _
      ring
    rw [he, integral_const_mul, hfz, mul_zero]
  obtain ⟨g', hg', he⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero (regular V f) hweak
  have hg'c : ContinuousOn g' (ball w r) := fun x hx =>
    (hg' x hx).1.continuousAt.continuousWithinAt
  have hg'l : LocallyIntegrableOn g' (ball w r) :=
    hg'c.locallyIntegrableOn isOpen_ball.measurableSet
  have heq : ∀ᵐ x ∂volume, x ∈ ball w r → f x - g' x = 0 := by
    refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_ball
      (hfl.sub hg'l) fun φ hφ hφc hφs => ?_
    let φt : TestOn V := ⟨φ, hφ, hφc, hφs⟩
    have h1 := (N25_2.regular_apply hfl φt).symm.trans (he φt)
    have hi (u : ℂ → ℝ) (hu : ContinuousOn u (ball w r)) :
        Integrable fun x => u x * φ x := by
      have h2 : IntegrableOn (fun x => u x * φ x) (tsupport φ) :=
        ((hu.mono hφs).mul hφ.continuous.continuousOn).integrableOn_compact hφc
      refine h2.integrable_of_forall_notMem_eq_zero fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    have e : (fun x => φ x • (f x - g' x)) = fun x => f x * φ x - g' x * φ x := by
      funext x; rw [smul_eq_mul]; ring
    rw [e, integral_sub (hi f hfc) (hi g' hg'c), sub_eq_zero]
    exact h1
  have heqOn : EqOn f g' (ball w r) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball hfc hg'c
    refine (ae_restrict_iff' isOpen_ball.measurableSet).2 ?_
    filter_upwards [heq] with x hx hxb
    exact sub_eq_zero.1 (hx hxb)
  intro x hx
  have hn : g' =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (heqOn hy).symm
  exact (InnerProductSpace.harmonicAt_congr_nhds hn).1 (hg' x hx)

end IGBlueprint.Lib.N29_7.Mean
