import IGBlueprint.Lib.N21_3FinRead
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N20_0RecordMeas

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex ProbabilityTheory
open scoped Real

/-! # Node 21.3: the conditional mean is one function of the recovered ray

`mean_read`: if the ray of the second law is recovered from its driver, the conditional means of
the two prescriptions are the same function of the recovered ray. The first mean has the right
projection on the ray (`mean_eq` and totality) and the right second moment (`moment`). -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

/-- A real function whose level sets are events of `F` is a function of `F`. -/
theorem factor_abs {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} (F : Ω → E)
    {f : Ω → ℝ} (h : ∀ q : ℚ, ∃ B, MeasurableSet B ∧ ∀ᵐ x ∂μ, f x < q ↔ F x ∈ B) :
    ∃ g : E → ℝ, Measurable g ∧ ∀ᵐ x ∂μ, f x = g (F x) := by
  classical
  choose B hB he using h
  refine ⟨fun y => (⨅ q : ℚ, if y ∈ B q then ((q : ℝ) : EReal) else ⊤).toReal,
    (Measurable.iInf fun q => Measurable.ite (hB q) measurable_const measurable_const).ereal_toReal, ?_⟩
  filter_upwards [ae_all_iff.2 he] with x hx
  have e : (⨅ q : ℚ, if F x ∈ B q then ((q : ℝ) : EReal) else ⊤) = (f x : EReal) := by
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
      obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 ha
      refine (iInf_le _ q).trans ?_
      rw [ite_eq_left ((hx q).1 (by exact_mod_cast hq1))]
      exact hq2.le
    · split_ifs with hq
      · exact_mod_cast ((hx q).2 hq).le
      · exact le_top
  rw [e, EReal.toReal_coe]

theorem measurable_record_const (ρ T : ℝ) : Measurable fun e : PlaneRay => e.record ρ T := by
  have hU : ∀ t : ℝ, Measurable fun e : PlaneRay => e.U t := fun t =>
    (measurable_pi_apply t).comp N20_0.measurable_planeU
  have hX : ∀ t : ℝ, Measurable fun e : PlaneRay => e.X t := fun t =>
    (measurable_pi_apply t).comp N20_0.measurable_planeX
  have hη : ∀ t : ℝ, Measurable fun e : PlaneRay => e.η t := fun t =>
    (measurable_pi_apply t).comp N20_0.measurable_planeη
  have hw : Measurable fun e : PlaneRay => e.w T :=
    (Complex.measurable_arg.comp (continuous_cis.measurable.comp (hU T))).neg
  have hp : Measurable fun e : PlaneRay => e.past T := Measurable.of_eval fun s =>
    (continuous_cis.measurable.comp (hU _)).prodMk ((hX _).prodMk (hη _))
  exact measurable_const.prodMk (hp.prodMk ((measurable_reciprocal ρ).comp
    (hw.prodMk (hw.sub (hX T)))))

variable {p : Seed}

/-- The σ-algebra of the phase path. -/
@[instance_reducible] def pthS (p : Seed) : MeasurableSpace (PlanePair p) :=
  MeasurableSpace.comap (fun x : PlanePair p => Pth p x.1) inferInstance

/-- A function of the past is a function of the ray. -/
theorem exists_factor {K : Measure (PlanePair p)} {T : ℝ} {f : PlanePair p → ℝ}
    (hf : AEStronglyMeasurable[recFilt K p.ρ T] f K) :
    ∃ g : PlaneRay → ℝ, Measurable g ∧ ∀ᵐ x ∂K, f x = g x.1 := by
  obtain ⟨f', hf', he⟩ := hf
  obtain ⟨g, mg, hg⟩ := factor_abs (μ := K) (Prod.fst : PlanePair p → PlaneRay) (f := f') fun q => by
    have h1 : MeasurableSet[recFilt K p.ρ T] {x | f' x < q} := hf'.measurable measurableSet_Iio
    obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := known_of_readSigma K _ h1
    exact ⟨(fun e : PlaneRay => e.record p.ρ T) ⁻¹' C, measurable_record_const p.ρ T hC, hB⟩
  exact ⟨g, mg, by filter_upwards [he, hg] with x a b; rw [a, b]⟩

section Two

variable (hp : p.good) {J J' : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  (hJ' : PlanePrescription p J')
include hp hJ hJ'

theorem Sh.integrable {F : PlaneRay → ℝ} (h : Sh J J' F)
    (hi : Integrable (fun x : PlanePair p => F x.1) J') :
    Integrable (fun x : PlanePair p => F x.1) J := by
  obtain ⟨G, mG, h1, h2⟩ := h
  have h3 : Integrable G (J'.map fun x : PlanePair p => kapR x.1) :=
    (integrable_map_measure mG.aestronglyMeasurable (aemeasurable_kapR hp hJ')).2 (hi.congr h2)
  rw [← map_kapR_eq hp hJ hJ'] at h3
  exact ((integrable_map_measure mG.aestronglyMeasurable (aemeasurable_kapR hp hJ)).1 h3).congr
    (h1.mono fun x hx => hx.symm)

theorem Sh.Pth : Sh J J' (Pth p) := by
  by_cases hρ : p.ρ = 0
  · have h : ∀ {K : Measure (PlanePair p)}, PlanePrescription p K →
        ∀ᵐ x ∂K, N21_3Fin.Pth p x.1 =
          fun t => (((kapR x.1).U t / (2 * π) : ℝ) : UnitAddCircle) := fun hK => by
      filter_upwards [hK.2.2.1] with x he
      funext t
      show ((N21_3Fin.phv p t x.1 / (2 * π) : ℝ) : UnitAddCircle) = ((x.1.U t / (2 * π) : ℝ) : UnitAddCircle)
      unfold N21_3Fin.phv
      rw [hρ, zero_div, zero_mul, add_zero, rU_eq (goodRay_of_admissible he)]
    exact ⟨fun e t => ((e.U t / (2 * π) : ℝ) : UnitAddCircle), Measurable.of_eval fun t =>
      (AddCircle.measurable_mk' (a := (1 : ℝ))).comp
        (((measurable_pi_apply t).comp N20_0.measurable_planeU).div_const _), h hJ, h hJ'⟩
  · exact ⟨N21_3Fin.Pth p, measurable_Pth,
      (kapR_eq hp hJ (Or.inl hρ)).mono fun x hx => by rw [hx],
      (kapR_eq hp hJ' (Or.inl hρ)).mono fun x hx => by rw [hx]⟩

variable {T ρ : ℝ} (hρ : 0 < ρ) {φ ψ : PlaneTest}
  (hφ0 : mass φ = 0) (hφ : OffZero ρ φ) (hψ : IsCenter p T ψ) (hψρ : OffZero ρ ψ)
  {m m' : ℝ → PlanePair p → ℝ} (hm : JointData p J T ρ φ ψ m) (hm' : JointData p J' T ρ φ ψ m')
  (hc : ∀ᵐ x ∂J', kapR x.1 = x.1)
include hρ hφ0 hφ hψ hψρ hm hm'

theorem mean_event {A : Set CPath} (hA : MeasurableSet A) :
    ∫ x in (fun x : PlanePair p => Pth p x.1) ⁻¹' A, m T x ∂J =
      ∫ x in (fun x : PlanePair p => Pth p x.1) ⁻¹' A, m' T x ∂J' := by
  refine total_real (measurable_Pth.comp measurable_fst) (measurable_Pth.comp measurable_fst)
    (integrable_parts hp hJ hρ hφ0 hφ hψ hψρ hm le_rfl).1
    (integrable_parts hp hJ' hρ hφ0 hφ hψ hψρ hm' le_rfl).1 ?_ hA
  rintro _ ⟨S, k, rfl⟩
  obtain ⟨u, hu⟩ := S.bddAbove
  have h1 := adm_trig (p := p) S k (max u T) fun t ht => (hu ht).trans (le_max_left _ _)
  have h2 := mean_eq hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' (le_max_right _ _) h1
  simp only [mul_comm _ ((_ : ℝ) : ℂ)]
  exact h2

include hc

/-- **The conditional means are the same function of the recovered ray.** -/
theorem mean_read : ∃ Φ : PlaneRay → ℝ, Measurable Φ ∧ (∀ᵐ x ∂J, m T x = Φ (kapR x.1)) ∧
    ∀ᵐ x ∂J', m' T x = Φ (kapR x.1) := by
  have : IsProbabilityMeasure J := hJ.1
  have hre : AEStronglyMeasurable[recFilt J' p.ρ T] (m' T) J' := by
    obtain ⟨g, hg, he⟩ := aesm_mean hm'
    refine ⟨fun x => (g x).re, Complex.continuous_re.comp_stronglyMeasurable hg,
      he.mono fun x hx => ?_⟩
    beta_reduce; rw [← hx, Complex.ofReal_re]
  obtain ⟨Φ, mΦ, hΦ⟩ := exists_factor hre
  have h' : ∀ᵐ x ∂J', m' T x = Φ (kapR x.1) := by
    filter_upwards [hΦ, hc] with x a b; rw [a, b]
  refine ⟨Φ, mΦ, ?_, h'⟩
  have hsY : Sh J J' fun e => Φ (kapR e) := ⟨Φ, mΦ, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩
  have hsY2 : Sh J J' fun e => Φ (kapR e) ^ 2 := hsY.comp (measurable_id.pow_const 2)
  -- the second moments
  obtain ⟨a1, -, a3⟩ := moment hp hJ hρ hφ0 hφ hm le_rfl
  obtain ⟨b1, -, b3⟩ := moment hp hJ' hρ hφ0 hφ hm' le_rfl
  obtain ⟨a0, -⟩ := integrable_parts hp hJ hρ hφ0 hφ hψ hψρ hm le_rfl
  have hg : ∫ x : PlanePair p, gq x.1 T φ ∂J = ∫ x : PlanePair p, gq x.1 T φ ∂J' :=
    (Sh.gq hJ hJ' T φ).integral hp hJ hJ'
  have hY2' : Integrable (fun x : PlanePair p => Φ (kapR x.1) ^ 2) J' :=
    b1.congr (h'.mono fun x hx => by beta_reduce; rw [hx])
  have hY2 : Integrable (fun x : PlanePair p => Φ (kapR x.1) ^ 2) J :=
    hsY2.integrable hp hJ hJ' hY2'
  have hE2 : ∫ x, m T x ^ 2 ∂J = ∫ x : PlanePair p, Φ (kapR x.1) ^ 2 ∂J := by
    have h1 : ∫ x, m' T x ^ 2 ∂J' = ∫ x : PlanePair p, Φ (kapR x.1) ^ 2 ∂J' :=
      integral_congr_ae (h'.mono fun x hx => by beta_reduce; rw [hx])
    have h2 := hsY2.integral hp hJ hJ'
    linarith
  have hYm : AEStronglyMeasurable (fun x : PlanePair p => Φ (kapR x.1)) J :=
    (mΦ.comp_aemeasurable (aemeasurable_kapR hp hJ)).aestronglyMeasurable
  have hYL : MemLp (fun x : PlanePair p => Φ (kapR x.1)) 2 J := (memLp_two_iff_integrable_sq hYm).2 hY2
  have hmL : MemLp (m T) 2 J := (memLp_two_iff_integrable_sq a0.aestronglyMeasurable).2 a1
  have hYi : Integrable (fun x : PlanePair p => Φ (kapR x.1)) J := hYL.integrable (by norm_num)
  have hYmi : Integrable ((fun x : PlanePair p => Φ (kapR x.1)) * m T) J := hYL.integrable_mul hmL
  -- the projection on the phase path
  have hPm : Measurable fun x : PlanePair p => Pth p x.1 := measurable_Pth.comp measurable_fst
  have h𝒢 : pthS p ≤ (inferInstance : MeasurableSpace (PlanePair p)) := hPm.comap_le
  obtain ⟨g, mg, hgY⟩ := factor_abs (μ := J) (fun x : PlanePair p => Pth p x.1)
    (f := fun x => Φ (kapR x.1)) fun q => by
      obtain ⟨A, hA, h⟩ := kapR_event hp (mΦ (measurableSet_Iio (a := (q : ℝ))))
      exact ⟨A, hA, h J hJ⟩
  have hY𝒢 : AEStronglyMeasurable[pthS p] (fun x : PlanePair p => Φ (kapR x.1)) J :=
    ⟨fun x => g (Pth p x.1), (mg.comp (comap_measurable _)).stronglyMeasurable, hgY⟩
  have hce : (fun x : PlanePair p => Φ (kapR x.1)) =ᵐ[J] J[m T | pthS p] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢 a0 (fun _ _ _ => hYi.integrableOn) ?_ hY𝒢
    rintro _ ⟨A, hA, rfl⟩ -
    rw [mean_event hp hJ hJ' hρ hφ0 hφ hψ hψρ hm hm' hA,
      setIntegral_congr_ae (hPm hA) (h'.mono fun x hx _ => hx), ← integral_indicator (hPm hA),
      ← integral_indicator (hPm hA)]
    have hs : Sh J J' fun e => (Prod.fst ⁻¹' A).indicator (Prod.snd : CPath × ℝ → ℝ)
        (Pth p e, Φ (kapR e)) := ((Sh.Pth hp hJ hJ').prod hsY).comp
      (measurable_snd.indicator (measurable_fst hA))
    exact hs.integral hp hJ hJ'
  have hpull := condExp_mul_of_aestronglyMeasurable_left hY𝒢 hYmi a0
  have hcross : ∫ x : PlanePair p, Φ (kapR x.1) * m T x ∂J =
      ∫ x : PlanePair p, Φ (kapR x.1) ^ 2 ∂J := by
    refine (integral_condExp h𝒢 (f := (fun x : PlanePair p => Φ (kapR x.1)) * m T)).symm.trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hpull, hce] with x h1 h2
    rw [h1, Pi.mul_apply, ← h2, sq]
  have hz : ∫ x, (m T x - Φ (kapR x.1)) ^ 2 ∂J = 0 := by
    have e : (fun x : PlanePair p => (m T x - Φ (kapR x.1)) ^ 2) = fun x =>
        (m T x ^ 2 + Φ (kapR x.1) ^ 2) - 2 * (Φ (kapR x.1) * m T x) := by funext x; ring
    have hYmi' : Integrable (fun x : PlanePair p => 2 * (Φ (kapR x.1) * m T x)) J :=
      hYmi.const_mul 2
    have a12 : Integrable (fun x : PlanePair p => m T x ^ 2 + Φ (kapR x.1) ^ 2) J := a1.add hY2
    rw [e, integral_sub a12 hYmi', integral_add a1 hY2, integral_const_mul, hcross, hE2]
    ring
  have hzi : Integrable (fun x : PlanePair p => (m T x - Φ (kapR x.1)) ^ 2) J :=
    (hmL.sub hYL).integrable_sq
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hzi).1 hz
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

end Two

end IGBlueprint.Lib.N21_3Fin
