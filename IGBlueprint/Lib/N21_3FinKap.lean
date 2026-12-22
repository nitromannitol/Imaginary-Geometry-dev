import IGBlueprint.Lib.N21_3FinCanon
import IGBlueprint.Lib.N21_3FinLawV

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal Classical

/-! # Node 21.3: the ray read off its driver

`rec U` is the separator recovered from the driver. The ray `kapR e` (driver, recovered separator,
trace) depends only on the unmarked ray. Its law is the same for all prescriptions, and it is the
ray itself when the weight is nonzero or the ray is canonical. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N20_0

/-- The separator recovered from the driver. -/
def sepOf (U : ℝ → ℝ) (t : ℝ) : ℝ := xRec (fun s => (cis (U s), 0)) t

theorem measurable_sepOf : Measurable sepOf := by
  refine Measurable.of_eval fun t => (measurable_xRec t).comp (Measurable.of_eval fun s => ?_)
  exact (continuous_cis.measurable.comp (measurable_pi_apply s)).prodMk measurable_const

theorem sepOf_eq {U Y : ℝ → ℝ} (hU : Continuous U) (hY : ∀ c, PassiveFrom U Y c) :
    sepOf U = Y := by
  funext u
  refine recover_eq hY u (continuous_wfam _ u) fun n r hr => ?_
  simp only [wfam]
  rw [drv_eq hU (fun s => rfl), Real.coe_toNNReal _ hr.1]

/-- The ray read off its driver. -/
def kapR (e : PlaneRay) : PlaneRay := ⟨e.U, sepOf e.U, e.η⟩

theorem forget_kapR (e : PlaneRay) : (kapR e).forget = e.forget := rfl

theorem kapR_forget (e : PlaneRay) : kapR e.forget = kapR e := rfl

theorem continuous_of_passive {U Y : ℝ → ℝ} (h : ∀ c, PassiveFrom U Y c) : Continuous Y := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h1 : ContinuousOn Y (Ici (t - 1)) := by
    have h2 : Continuous fun u : ℝ≥0 => Y (t - 1 + u) := (h (t - 1)).1
    have h3 : ContinuousOn (fun v : ℝ => Y (t - 1 + (v - (t - 1)).toNNReal)) (Ici (t - 1)) :=
      (h2.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).continuousOn
    refine h3.congr fun v hv => ?_
    simp only
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hv), add_sub_cancel]
  exact h1.continuousAt (Ici_mem_nhds (by linarith))

/-- Measurability into an observed space. -/
theorem aemeasurable_observed {Ω β γ : Type} [MeasurableSpace Ω] [Nonempty β]
    [mγ : MeasurableSpace γ] {μ : Measure Ω} {T : β → γ} {f : Ω → β}
    (hf : AEMeasurable (fun ω => T (f ω)) μ) :
    @AEMeasurable Ω β (MeasurableSpace.comap T mγ) _ f μ := by
  classical
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null hf.ae_eq_mk
  let b : β := Classical.arbitrary β
  refine ⟨fun ω => if ω ∈ A then b else f ω, ?_, ?_⟩
  · refine measurable_iff_comap_le.2 ?_
    rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    have e : (fun ω => if ω ∈ A then b else f ω) ⁻¹' (T ⁻¹' S) =
        (A ∩ {_ω : Ω | T b ∈ S}) ∪ (Aᶜ ∩ hf.mk _ ⁻¹' S) := by
      ext ω
      by_cases h : ω ∈ A
      · simp [h]
      · have h2 : T (f ω) = hf.mk _ ω := by
          by_contra hne; exact h (hA hne)
        simp [h, h2]
    rw [e]
    exact (hAm.inter (MeasurableSet.const _)).union (hAm.compl.inter (hf.measurable_mk hS))
  · have : ∀ᵐ ω ∂μ, ω ∉ A := by rw [ae_iff]; simpa using hA0
    filter_upwards [this] with ω hω
    simp [hω]

/-- The observation of a plane ray. -/
def obsT (a : PlaneRay) :=
  (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))

/-- The observation of the ray as a functional of the driver. -/
def obsR (U : ℝ → ℝ) := (U, sepOf U, exteriorTipM U, true, true)

theorem measurable_obsR : Measurable obsR :=
  measurable_id.prodMk (measurable_sepOf.prodMk
    ((Measurable.of_eval fun t => measurable_exteriorTipM t).prodMk measurable_const))

section Law

variable {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
include hp hJ

/-- **The recovered separator is passive from every cut, for every weight.** -/
theorem ae_sep : ∀ᵐ x ∂J, ∀ c, PassiveFrom x.1.U (sepOf x.1.U) c := by
  have : IsProbabilityMeasure J := hJ.1
  have hc := cco_pos hp
  by_cases hρ : p.ρ = 0
  · have hB : ∀ n : ℕ, IsBrownianReal (entranceIncrement
        (fun t (x : PlanePair p) => Bp p t x.1) n) J := fun n => by
      have h := (noise_brownian hp hJ (-(n : ℝ))).1
      refine (congrArg (fun f => IsBrownianReal f J) (funext fun t => funext fun x => ?_)).mp h
      unfold entranceIncrement Bp; ring
    have h := ae_entranceGap_allCuts (P := J) (μ := p.μ) hp.1 hp.2
      (B := fun t (x : PlanePair p) => Bp p t x.1)
      (fun t => (measurable_Bp p t).comp measurable_fst) (fun x => continuous_Bp p x.1) hB
    filter_upwards [h, hJ.2.2.1] with x hx hadm
    have hU : Continuous x.1.U := (N21_3Fin.admissible_cont hadm).1.1
    set Y := entranceGap p.q p.ρ p.μ (fun t (x : PlanePair p) => Bp p t x.1) x with hY
    have hP : ∀ c, PassiveFrom x.1.U Y c := fun s => by
      obtain ⟨h1, h2, h3, h4⟩ := hx s
      refine ⟨h1, h2 0, fun t => ⟨h2 t, h3 t, ?_⟩⟩
      have h5 := h4 t
      have hN : entranceFuture (fun t (x : PlanePair p) => Bp p t x.1) s t x =
          dco p * (x.1.U (s + t) - x.1.U s) + p.b * t := by
        have hu : uco p = 0 := by unfold uco; rw [hρ]; simp
        unfold entranceFuture Bp
        beta_reduce
        rw [noiseN_eq hadm, noiseN_eq hadm, noiseN_eq hadm, centerValue_eq, centerValue_eq,
          centerValue_eq, hu]
        ring
      have hq := Real.sqrt_pos.2 hp.1
      have hq2 : Real.sqrt p.q ^ 2 = p.q := Real.sq_sqrt hp.1.le
      have hb : p.q * p.μ = -(Real.sqrt p.q * p.b) := by
        unfold Seed.μ; field_simp; rw [hq2]; ring
      have hd : Real.sqrt p.q * dco p = 1 := by
        unfold dco; rw [hρ]; field_simp; norm_num
      beta_reduce at h5 ⊢
      rw [hN, hb, hρ] at h5
      simp only [Real.sqrt_one, NNReal.coe_zero, add_zero]
      rw [h5]
      linear_combination -(x.1.U (s + t) - x.1.U s) * hd
    rw [sepOf_eq hU hP]; exact hP
  · have hk : kap p ≠ 0 := by
      have hq := Real.sqrt_pos.2 hp.1
      unfold kap uco
      positivity
    filter_upwards [ae_passive_charged hp hk hJ, hJ.2.2.1] with x hx hadm
    rw [sepOf_eq (N21_3Fin.admissible_cont hadm).1.1 hx]; exact hx

/-- The recovered ray is the ray in the charged and in the canonical case. -/
theorem kapR_eq (h : p.ρ ≠ 0 ∨ ∀ᵐ x ∂J, x.1.canonical) : ∀ᵐ x ∂J, kapR x.1 = x.1 := by
  have hc := cco_pos hp
  rcases h with hρ | hcan
  · have hk : kap p ≠ 0 := by
      have hq := Real.sqrt_pos.2 hp.1
      unfold kap uco
      positivity
    filter_upwards [ae_passive_charged hp hk hJ, hJ.2.2.1] with x hx hadm
    unfold kapR
    rw [sepOf_eq (N21_3Fin.admissible_cont hadm).1.1 hx]
  · filter_upwards [ae_sep hp hJ, hJ.2.2.1, hcan] with x hx hadm hcn
    have hU : Continuous x.1.U := (N21_3Fin.admissible_cont hadm).1.1
    have hYc : Continuous (sepOf x.1.U) := continuous_of_passive hx
    have h1 := canon_eq hU (X_mem hadm) (fun T => (hcn.2 T).2) hYc
      (fun t => passive_mem (hx t)) (fun s t hst => WP_of_passive hst (hx s))
    unfold kapR
    rw [← h1]

theorem obsT_kapR : ∀ᵐ x ∂J, obsT (kapR x.1) = obsR x.1.U := by
  filter_upwards [ae_sep hp hJ, hJ.2.2.1] with x hx hadm
  obtain ⟨⟨hU, hη⟩, -⟩ := N21_3Fin.admissible_cont hadm
  have hYc : Continuous (sepOf x.1.U) := continuous_of_passive hx
  have hg : x.1.generated := fun T => (hadm.2 T).1
  simp [obsT, obsR, kapR, hU, hη, hYc, exteriorTipM_eq_generated hg]

theorem aemeasurable_kapR : AEMeasurable (fun x : PlanePair p => kapR x.1) J := by
  refine aemeasurable_observed (T := obsT) ?_
  exact ⟨fun x => obsR x.1.U, measurable_obsR.comp (N20_0.measurable_planeU.comp measurable_fst),
    obsT_kapR hp hJ⟩

omit hJ in
/-- **The law of the recovered ray is the same for all prescriptions.** -/
theorem map_kapR_eq {J J' : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    (hJ' : PlanePrescription p J') :
    J.map (fun x : PlanePair p => kapR x.1) = J'.map (fun x : PlanePair p => kapR x.1) := by
  have hmU : Measurable fun x : PlanePair p => x.1.U := N20_0.measurable_planeU.comp measurable_fst
  ext H hH
  obtain ⟨S, hS, rfl⟩ : ∃ S, MeasurableSet S ∧ obsT ⁻¹' S = H := hH
  have key : ∀ {K : Measure (PlanePair p)}, PlanePrescription p K →
      K.map (fun x : PlanePair p => kapR x.1) (obsT ⁻¹' S) =
        (K.map (fun x : PlanePair p => x.1.U)) (obsR ⁻¹' S) := fun {K} hK => by
    have hH : MeasurableSet (obsT ⁻¹' S) := ⟨S, hS, rfl⟩
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_kapR hp hK) hH,
      Measure.map_apply hmU (measurable_obsR hS)]
    refine measure_congr ?_
    filter_upwards [obsT_kapR hp hK] with x hx
    exact congrArg (· ∈ S) hx
  rw [key hJ, key hJ', map_U_eq hp hJ hJ']

end Law

end IGBlueprint.Lib.N21_3Fin
