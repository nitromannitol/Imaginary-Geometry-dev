import MoT.S07GC
import MoT.S07GDef
import MoT.S07GB

/-! # S07G, file D: the noise of the reversed gap is a Brownian motion for the filtration of the marked driver -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0
open InteractingSLE (IsFilteredBrownianReal)
open scoped NNReal Real ENNReal

namespace MoT.S07G

open S07F RadTransfer

variable {k w : ℝ}

theorem Good.contR {a : PlaneRay} (h : Good a) : Continuous (revX a) := h.contX.comp continuous_neg

theorem Good.intR {a : PlaneRay} (h : Good a) (s t : ℝ) :
    IntervalIntegrable (fun u => Real.cot (revX a u / 2)) volume s t := by
  have := (IntervalIntegrable.iff_comp_neg (f := fun u => Real.cot (a.X u / 2)) (a := -s) (b := -t)).1 (h.int _ _)
  simpa only [neg_neg, revX] using this

theorem measurable_cis : Measurable cis := by unfold cis; fun_prop

/-- The marked driver up to the reverse time `t`, from the phase at `t` and the gap up to `t`. -/
def readDriver (w t : ℝ) (z : ℂ × (ℝ → ℝ)) (s : Ici (-t)) : ℂ × ℝ :=
  ((z.1 * cis (z.2 t * (1 - (w - 2) / (w - 2 + 2)) + cotI (fun r : ℝ≥0 => z.2 (t - r)) (s.1 + t).toNNReal - z.2 (-s.1)))⁻¹,
    z.2 (-s.1))

theorem measurable_readDriver (w t : ℝ) : Measurable (readDriver w t) := by
  refine Measurable.of_eval fun s => ?_
  have h2 (u : ℝ) : Measurable fun z : ℂ × (ℝ → ℝ) => z.2 u := (measurable_pi_apply u).comp measurable_snd
  have h3 : Measurable fun z : ℂ × (ℝ → ℝ) => fun r : ℝ≥0 => z.2 (t - r) := Measurable.of_eval fun r => h2 _
  exact (measurable_fst.mul (measurable_cis.comp ((((h2 t).mul_const _).add ((measurable_cotI _).comp h3)).sub
    (h2 _)))).inv.prodMk (h2 _)

/-- **The marked driver up to `t` is a function of the phase at `t` and the gap up to `t`.** -/
theorem readDriver_eq {a : PlaneRay} (h : Good a) (t : ℝ) :
    readDriver w t (a.phase (w - 2) (-t), stopAt t (revX a)) = fun s : Ici (-t) => (cis (a.w s), a.X s) := by
  funext s
  have hs : -t ≤ s.1 := s.2
  have h1 : stopAt t (revX a) (-s.1) = a.X s.1 := by
    simp only [stopAt, revX, min_eq_left (show -s.1 ≤ t by linarith), neg_neg]
  have h2 : stopAt t (revX a) t = a.X (-t) := by simp [stopAt, revX]
  have h3 : (fun r : ℝ≥0 => stopAt t (revX a) (t - r)) = startAt (-t) a.X := by
    funext r
    have : t - (r : ℝ) ≤ t := by linarith [NNReal.coe_nonneg r]
    simp only [stopAt, revX, startAt, min_eq_left this]
    congr 1; ring
  have h4 : cotI (startAt (-t) a.X) (s.1 + t).toNNReal = a.V s.1 - a.V (-t) := by
    rw [cotI_startAt h.contX, Real.coe_toNNReal _ (by linarith), h.force]
    congr 1; ring
  have h5 : cis (a.w s.1) = (cis (a.U s.1))⁻¹ := by
    rw [PlaneRay.w, show ∀ x : ℝ, cis (-x) = (cis x)⁻¹ from fun x => by simp [cis, Complex.exp_neg], cis_fracTurn_view]
  refine Prod.ext ?_ h1
  simp only [readDriver, h1, h2, h3, h4, h5, PlaneRay.phase, cis_mul_cis, PlaneRay.V]
  congr 2
  ring

/-- The noise of the reversed gap after `t₀`. -/
def rawB (k w t₀ : ℝ) (s : ℝ≥0) (a : PlaneRay) : ℝ := noise k w (startAt t₀ (revX a)) s

theorem measurable_noisePath (k w t : ℝ) : Measurable fun a : PlaneRay => noise k w (startAt t (revX a)) :=
  (measurable_noise k w).comp ((measurable_startAt t).comp measurable_revX)

theorem measurable_phasePast (w t : ℝ) : Measurable fun a : PlaneRay => (a.phase (w - 2) (-t), stopAt t (revX a)) :=
  (measurable_fst.comp (measurable_plane_phase_gap (w - 2) (-t))).prodMk ((measurable_stopAt t).comp measurable_revX)

/-- The law of the noise. -/
theorem map_noisePath (hk : 0 < k) (hw : 0 < w) (t : ℝ) :
    (wpLaw k (w - 2) 0).map (fun a => noise k w (startAt t (revX a))) = wienP := by
  have := (planeLaw hk hw).1
  have hp := measurable_phasePast w t
  have : IsProbabilityMeasure ((wpLaw k (w - 2) 0).map fun a => (a.phase (w - 2) (-t), stopAt t (revX a))) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have h := congrArg (Measure.map Prod.snd) (phase_past_noise hk hw t)
  rw [Measure.map_map measurable_snd (hp.prodMk (measurable_noisePath k w t)), Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- **The noise after `t` is independent of `𝒟_t`.** -/
theorem indep_drivenBy (hk : 0 < k) (hw : 0 < w) (t : ℝ) :
    Indep (MeasurableSpace.comap (fun a : PlaneRay => noise k w (startAt t (revX a))) inferInstance) (Anc7.drivenBy t)
      (wpLaw k (w - 2) 0) := by
  have := (planeLaw hk hw).1
  have h1 : IndepFun (fun a : PlaneRay => (a.phase (w - 2) (-t), stopAt t (revX a)))
      (fun a : PlaneRay => noise k w (startAt t (revX a))) (wpLaw k (w - 2) 0) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_phasePast w t).aemeasurable (measurable_noisePath k w t).aemeasurable,
      map_noisePath hk hw]
    exact phase_past_noise hk hw t
  have h2 := h1.symm.comp measurable_id (measurable_readDriver w t)
  have h3 := h2.congr (Filter.EventuallyEq.refl _ _) (g' := fun a : PlaneRay => fun s : Ici (-t) => (cis (a.w s), a.X s))
    ((ae_good hk hw).mono fun a ha => readDriver_eq ha t)
  exact (IndepFun_iff_Indep _ _ _).1 h3

theorem adapted_rawB (k w t₀ : ℝ) (s : ℝ≥0) : Measurable[Anc7.drivenBy (t₀ + s)] (rawB k w t₀ s) := by
  let D (a : PlaneRay) (r : Ici (-(t₀ + s : ℝ))) : ℂ × ℝ := (cis (a.w r), a.X r)
  have hr (u : ℝ≥0) : -(t₀ + s : ℝ) ≤ -(t₀ + (min u s : ℝ≥0)) := by
    have : ((min u s : ℝ≥0) : ℝ) ≤ s := NNReal.coe_le_coe.2 (min_le_right _ _)
    linarith
  let F (z : Ici (-(t₀ + s : ℝ)) → ℂ × ℝ) (u : ℝ≥0) : ℝ := (z ⟨_, hr u⟩).2
  have hF : Measurable F := Measurable.of_eval fun u => measurable_snd.comp (measurable_pi_apply _)
  have hm : Measurable fun z => noise k w (F z) s := (measurable_pi_apply s).comp ((measurable_noise k w).comp hF)
  have e : rawB k w t₀ s = (fun z => noise k w (F z) s) ∘ D := by
    funext a
    rw [rawB, ← noise_cutAt]
    rfl
  rw [e]
  exact hm.comp (comap_measurable D)

/-- **The noise is a Brownian motion of the marked driver**, on the space of rays. -/
theorem filtered_rawB (hk : 0 < k) (hw : 0 < w) (t₀ : ℝ) :
    IsBrownianReal (rawB k w t₀) (wpLaw k (w - 2) 0) ∧ (∀ s : ℝ≥0, Measurable[Anc7.drivenBy (t₀ + s)] (rawB k w t₀ s)) ∧
      ∀ s t : ℝ≥0, s ≤ t → Indep (MeasurableSpace.comap (fun a => rawB k w t₀ t a - rawB k w t₀ s a) inferInstance)
        (Anc7.drivenBy (t₀ + s)) (wpLaw k (w - 2) 0) := by
  refine ⟨⟨⟨fun I => ?_⟩, ?_⟩, adapted_rawB k w t₀, fun s t hst => ?_⟩
  · have hI : Measurable fun p : ℝ≥0 → ℝ => (I.restrict p : I → ℝ) := Measurable.of_eval fun i => measurable_pi_apply _
    have h1 := (wien_bm.toIsPreBrownianReal.hasLaw I).map_eq
    have h2 := congrArg (Measure.map fun p : ℝ≥0 → ℝ => (I.restrict p : I → ℝ)) (map_noisePath hk hw t₀)
    rw [Measure.map_map hI (measurable_noisePath k w t₀), wienP, Measure.map_map hI measurable_canonPath] at h2
    exact ⟨(hI.comp (measurable_noisePath k w t₀)).aemeasurable, h2.trans h1⟩
  · filter_upwards [ae_good hk hw] with a ha
    exact continuous_noise_startAt ha.contR ha.intR k w t₀
  · obtain ⟨u, rfl⟩ := exists_add_of_le hst
    have h2 : IndepFun (fun a : PlaneRay => rawB k w t₀ (s + u) a - rawB k w t₀ s a)
        (fun a : PlaneRay => fun r : Ici (-(t₀ + s : ℝ)) => (cis (a.w r), a.X r)) (wpLaw k (w - 2) 0) := by
      refine (((IndepFun_iff_Indep _ _ _).2 (indep_drivenBy hk hw (t₀ + s))).comp (measurable_pi_apply u) measurable_id).congr
        ?_ (Filter.EventuallyEq.refl _ _)
      filter_upwards [ae_good hk hw] with a ha
      exact (noise_startAt_add ha.contR ha.intR k w t₀ s u).symm
    exact (IndepFun_iff_Indep _ _ _).1 h2

/-- The same for a random ray on another space. -/
theorem filtered_comp (hk : 0 < k) (hw : 0 < w) (t₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PlaneRay} (ha : Measurable a) (hP : P.map a = wpLaw k (w - 2) 0) :
    IsFilteredBrownianReal (drivenFrom ha t₀) (fun s ω => rawB k w t₀ s (a ω)) P := by
  obtain ⟨h1, h2, h3⟩ := filtered_rawB hk hw t₀
  have hm (s : ℝ≥0) : Measurable (rawB k w t₀ s) := (h2 s).mono (drivenBy_le _) le_rfl
  refine ⟨⟨⟨fun I => ?_⟩, ae_of_ae_map ha.aemeasurable (hP.symm ▸ h1.cont)⟩, fun s => (h2 s).comp (comap_measurable a),
    fun s t hst => ?_⟩
  · have hI : Measurable fun a : PlaneRay => (I.restrict (rawB k w t₀ · a) : I → ℝ) := Measurable.of_eval fun i => hm _
    have h := (h1.toIsPreBrownianReal.hasLaw I).map_eq
    rw [← hP, Measure.map_map hI ha] at h
    exact ⟨(hI.comp ha).aemeasurable, h⟩
  · rw [Indep_iff]
    rintro _ _ ⟨S, hS, rfl⟩ ⟨A, hA, rfl⟩
    have hS' : MeasurableSet ((fun a => rawB k w t₀ t a - rawB k w t₀ s a) ⁻¹' S) := ((hm t).sub (hm s)) hS
    have hA' := drivenBy_le _ _ hA
    have h := (Indep_iff _ _ _).1 (h3 s t hst) _ A ⟨S, hS, rfl⟩ hA
    rw [← hP, Measure.map_apply ha (hS'.inter hA'), Measure.map_apply ha hS', Measure.map_apply ha hA'] at h
    exact h

end MoT.S07G
