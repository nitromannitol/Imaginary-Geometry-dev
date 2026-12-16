import IGBlueprint.Lib.N2_2Act6

/-!
# Node 2.2, item 4: the cross moment at a protected stop

Integrating the pairings of the means at points (`integral_mean_mul_ilimF`) against the test, with two exchanges of
the order of integration, gives `E[C_σ I_σ(ψ)] = −E[Q_σ]` (`integral_cmT_mul_ilimF`): the points recombine into the
tested factor `∫ ψ θ_z = testPk = −g`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem integrable_abs_test (ψ : HTest) : Integrable (fun z => |ψ z|) :=
  (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).abs

section Prot

variable {ψ : HTest} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ}

theorem IsProt.abs_integrand_le (hp : IsProt P F q w X B ψ σ G δ R N) {ω : Ω} (hω : ω ∈ G) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u < σ ω) : |integrand P X ψ ω u| ≤ 2 / δ * ∫ z, |ψ z| := by
  have hg := hp.good ω hω
  rw [integrand, abs_neg, N2_2Act.testPk_eq ψ.tsupport_subset hg (hp.sub hω).1 hu0 hu,
    ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_abs_test ψ).const_mul _) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hz : z ∈ tsupport ψ
  · rw [mul_comm (2 / δ)]
    exact mul_le_mul_of_nonneg_left
      (N2_2Act.abs_kCoef_le ψ.tsupport_subset hg hp.pos hz hu0 hu.le) (abs_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- The bound of the cut products. -/
def kb (δ : ℝ) (ψ : HTest) : ℝ := 2 / δ * (∫ z, |ψ z|) * (2 / δ)

theorem IsProt.kb_nonneg (hp : IsProt P F q w X B ψ σ G δ R N) : 0 ≤ kb δ ψ := by
  have h1 : 0 ≤ 2 / δ := div_nonneg zero_le_two hp.pos.le
  exact mul_nonneg (mul_nonneg h1 (integral_nonneg fun _ => abs_nonneg _)) h1

/-- The cut product `1_S g θ_z`. -/
def cutT (P : Measure Ω) (X : Ω → Stage) (σ : Ω → ℝ≥0) (G : Set Ω) (ψ : HTest)
    (x : ℂ × (Ω × ℝ)) : ℝ :=
  (below (stopE σ) x.2.1 ∩ Ioi 0).indicator
    (fun u => integrand P X ψ x.2.1 u * thetaZ P X σ G x.1 x.2.1 u) x.2.2

/-- The dominating function. -/
def domT (δ : ℝ) (ψ : HTest) (N : ℝ) (p : Ω × ℝ) : ℝ :=
  kb δ ψ * (Ioc 0 (N.toNNReal : ℝ)).indicator (fun _ => (1 : ℝ)) p.2

theorem IsProt.abs_cutT_le (hp : IsProt P F q w X B ψ σ G δ R N) {z : ℂ} (hz : z ∈ tsupport ψ)
    (p : Ω × ℝ) : |cutT P X σ G ψ (z, p)| ≤ domT δ ψ N p := by
  obtain ⟨ω, u⟩ := p
  have hind : 0 ≤ (Ioc 0 (N.toNNReal : ℝ)).indicator (fun _ => (1 : ℝ)) u :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  simp only [cutT, domT]
  by_cases hS : u ∈ below (stopE σ) ω ∩ Ioi 0
  · rw [indicator_of_mem hS]
    by_cases hc : ω ∈ G ∧ ENNReal.ofReal u < (σ ω : ℝ≥0∞)
    · have hu := max_lt_of_ofReal_lt hc.2
      rw [max_eq_left (le_of_lt hS.2)] at hu
      have hN : u ∈ Ioc 0 (N.toNNReal : ℝ) :=
        ⟨hS.2, hu.le.trans (by exact_mod_cast hp.le_N hc.1)⟩
      rw [indicator_of_mem hN, mul_one, abs_mul, kb]
      exact mul_le_mul (hp.abs_integrand_le hc.1 (le_of_lt hS.2) hu) (hp.abs_thetaZ_le hz ω u)
        (abs_nonneg _) (mul_nonneg (div_nonneg zero_le_two hp.pos.le)
          (integral_nonneg fun _ => abs_nonneg _))
    · have : thetaZ P X σ G z ω u = 0 := by simp [thetaZ, hc]
      rw [this, mul_zero, abs_zero]
      exact mul_nonneg hp.kb_nonneg hind
  · rw [indicator_of_notMem hS, abs_zero]
    exact mul_nonneg hp.kb_nonneg hind

theorem IsProt.measurable_cutT (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) : Measurable (cutT P X σ G ψ) := by
  have hσm : Measurable (stopE σ) := hp.stopE_stop.measurable'
  have hGm : MeasurableSet G := (filt F P).le 0 G hp.meas
  have hSm : MeasurableSet {x : ℂ × (Ω × ℝ) | x.2.2 ∈ below (stopE σ) x.2.1 ∩ Ioi 0} :=
    (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
      (hσm.comp (measurable_fst.comp measurable_snd))).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
  have hg : Measurable fun x : ℂ × (Ω × ℝ) => integrand P X ψ x.2.1 x.2.2 :=
    (measurable_integrand_uncurry hC ψ).comp
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hcut : MeasurableSet {x : ℂ × (Ω × ℝ) | x.2.1 ∈ G ∧
      ENNReal.ofReal x.2.2 < ((σ x.2.1 : ℝ≥0) : ℝ≥0∞)} :=
    (measurable_fst.comp measurable_snd hGm).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
        (hσm.comp (measurable_fst.comp measurable_snd)))
  have hpk : Measurable fun x : ℂ × (Ω × ℝ) =>
      pkW (drvW X) (drvζ X) (goodSet P X) x.2.2 (x.1, x.2.1) :=
    (measurable_pkW_joint hC).comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hθ : Measurable fun x : ℂ × (Ω × ℝ) => thetaZ P X σ G x.1 x.2.1 x.2.2 := by
    unfold thetaZ
    exact Measurable.ite hcut hpk measurable_const
  have e : cutT P X σ G ψ = fun x => if x ∈ {x : ℂ × (Ω × ℝ) | x.2.2 ∈ below (stopE σ) x.2.1 ∩ Ioi 0}
      then integrand P X ψ x.2.1 x.2.2 * thetaZ P X σ G x.1 x.2.1 x.2.2 else 0 := by
    funext x
    simp only [cutT, indicator_apply, mem_setOf_eq]
  rw [e]
  exact Measurable.ite hSm (hg.mul hθ) measurable_const

theorem integrable_domT (hP : IsProbabilityMeasure P) (δ : ℝ) (ψ : HTest) (N : ℝ) :
    Integrable (domT δ ψ N) (P.prod volume) := by
  have h1 : Integrable (fun _ : Ω => kb δ ψ) P := integrable_const _
  have h2 : Integrable ((Ioc 0 (N.toNNReal : ℝ)).indicator fun _ => (1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  exact h1.mul_prod h2

/-- **Exchanging the points and the sample.** -/
theorem IsProt.integral_test_mul_eq (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) :
    ∫ z, ψ z * ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
        integrand P X ψ ω u * thetaZ P X σ G z ω u) ∂P =
      ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
        integrand P X ψ ω u * ∫ z, ψ z * thetaZ P X σ G z ω u) ∂P := by
  have hP : IsProbabilityMeasure P := hC.1
  have hσm : Measurable (stopE σ) := hp.stopE_stop.measurable'
  have hSm : ∀ ω, MeasurableSet (below (stopE σ) ω ∩ Ioi 0) := fun ω =>
    (measurableSet_below _ ω).inter measurableSet_Ioi
  have hTm := hp.measurable_cutT hC
  have hdom := integrable_domT hP δ ψ N
  -- integrability in the sample and time for a point of the support
  have hTint : ∀ z ∈ tsupport ψ, Integrable (fun p => cutT P X σ G ψ (z, p)) (P.prod volume) :=
    fun z hz => hdom.mono' (hTm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hp.abs_cutT_le hz p)
  -- the full integrand
  set Φ : ℂ × (Ω × ℝ) → ℝ := fun x => ψ x.1 * cutT P X σ G ψ x with hΦ
  have hΦm : Measurable Φ := (ψ.continuous.measurable.comp measurable_fst).mul hTm
  have hΦint : Integrable Φ ((volume : Measure ℂ).prod (P.prod volume)) := by
    refine ((integrable_abs_test ψ).mul_prod hdom).mono' hΦm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, hΦ, abs_mul]
    by_cases hz : x.1 ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_left (hp.abs_cutT_le hz x.2) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  -- step 1: the inner sample-time integrals
  have s1 : ∀ z, ψ z * ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
      integrand P X ψ ω u * thetaZ P X σ G z ω u) ∂P = ∫ p, Φ (z, p) ∂(P.prod volume) := by
    intro z
    by_cases hz : z ∈ tsupport ψ
    · rw [show ∫ p, Φ (z, p) ∂(P.prod volume) = ψ z * ∫ p, cutT P X σ G ψ (z, p) ∂(P.prod volume) by
        rw [← integral_const_mul]]
      congr 1
      rw [integral_prod _ (hTint z hz)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [← integral_indicator (hSm ω)]
      rfl
    · simp [hΦ, image_eq_zero_of_notMem_tsupport hz]
  -- step 2: exchange
  have s2 := integral_integral_swap (f := fun z p => Φ (z, p)) hΦint
  -- step 3: the inner point integrals
  have s3 : ∀ p : Ω × ℝ, ∫ z, Φ (z, p) = (below (stopE σ) p.1 ∩ Ioi 0).indicator
      (fun u => integrand P X ψ p.1 u * ∫ z, ψ z * thetaZ P X σ G z p.1 u) p.2 := by
    intro p
    by_cases hS : p.2 ∈ below (stopE σ) p.1 ∩ Ioi 0
    · rw [indicator_of_mem hS, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [hΦ, cutT, indicator_of_mem hS]
      ring
    · rw [indicator_of_notMem hS]
      simp [hΦ, cutT, indicator_of_notMem hS]
  have hrint : Integrable (fun p : Ω × ℝ => ∫ z, Φ (z, p)) (P.prod volume) :=
    hΦint.integral_prod_right
  calc ∫ z, ψ z * ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
        integrand P X ψ ω u * thetaZ P X σ G z ω u) ∂P
      = ∫ z, ∫ p, Φ (z, p) ∂(P.prod volume) := integral_congr_ae (ae_of_all _ s1)
    _ = ∫ p, (∫ z, Φ (z, p)) ∂(P.prod volume) := s2
    _ = ∫ ω, (∫ u, (∫ z, Φ (z, (ω, u)))) ∂P := integral_prod _ hrint
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only
        rw [← integral_indicator (hSm ω)]
        exact integral_congr_ae (ae_of_all _ fun u => s3 (ω, u))

end Prot

end IGBlueprint.Lib.N2_2Integrand
