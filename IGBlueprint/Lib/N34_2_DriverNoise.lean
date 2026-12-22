import IGBlueprint.S24Window
import IGBlueprint.S21Radial

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

/-- The retained radial history, clipped once more. -/
def clipPast (s : ℝ≥0) (q : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) :
    (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ :=
  (fun u => q.1 (min s u), fun i u => q.2.1 i (min s u),
    if q.2.2 ≤ (s : ℝ≥0∞) then q.2.2 else ⊤)

theorem measurable_clipPast (s : ℝ≥0) : Measurable (clipPast s) := by
  refine (Measurable.of_eval fun u => (measurable_pi_apply _).comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun u =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk ?_)
  exact Measurable.ite (measurableSet_le measurable_snd.snd measurable_const)
    measurable_snd.snd measurable_const

theorem past_clip (r : Radial) {s t : ℝ≥0} (hst : s ≤ t) : r.past s = clipPast s (r.past t) := by
  have hm (u : ℝ≥0) : min t (min s u) = min s u :=
    min_eq_right ((min_le_left s u).trans hst)
  have hst' : (s : ℝ≥0∞) ≤ (t : ℝ≥0∞) := ENNReal.coe_le_coe.2 hst
  refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun i => funext fun u => ?_) ?_)
  · change r.W (min s u) = r.W (min t (min s u))
    rw [hm]
  · change r.V i (min s u) = r.V i (min t (min s u))
    rw [hm]
  · change (if r.life ≤ (s : ℝ≥0∞) then r.life else ⊤) =
      if (if r.life ≤ (t : ℝ≥0∞) then r.life else ⊤) ≤ (s : ℝ≥0∞) then
        (if r.life ≤ (t : ℝ≥0∞) then r.life else ⊤) else ⊤
    by_cases hl : r.life ≤ (t : ℝ≥0∞)
    · rw [if_pos hl]
    · have hls : ¬ r.life ≤ (s : ℝ≥0∞) := fun h => hl (h.trans hst')
      rw [if_neg hl, if_neg hls, if_neg (by simp)]

theorem measurable_past (t : ℝ≥0) : Measurable fun r : Radial => r.past t := by
  have hm := IGBlueprint.Lib.RadTransfer.measurable_obs
  have hW : Measurable fun r : Radial => r.W := hm.fst
  have hV : Measurable fun r : Radial => r.V := hm.snd.fst
  have hL : Measurable fun r : Radial => r.life := hm.snd.snd.fst
  refine (Measurable.of_eval fun u => (measurable_pi_apply _).comp hW).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun u =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp hV)).prodMk ?_)
  exact Measurable.ite (measurableSet_le hL measurable_const) hL measurable_const

/-- The driver read from the angles of a disk pair. -/
def driver (p : Seed) (t : ℝ≥0) (x : DiskPair) : ℝ :=
  (x.1.W t - x.1.W 0 + p.ρ/2*(x.1.V 0 t - x.1.V 0 0))/Real.sqrt p.q - p.b*t

/-- The driver read from the retained history. -/
def driverRead (p : Seed) (t : ℝ≥0) (q : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) : ℝ :=
  (q.1 t - q.1 0 + p.ρ/2*(q.2.1 0 t - q.2.1 0 0))/Real.sqrt p.q - p.b*t

theorem driver_eq_read (p : Seed) (t : ℝ≥0) (x : DiskPair) :
    driver p t x = driverRead p t (x.1.past t) := by
  unfold driver driverRead Radial.past
  have h0 : min t (0 : ℝ≥0) = 0 := min_eq_right bot_le
  simp only [min_self, h0]

theorem measurable_driverRead (p : Seed) (t : ℝ≥0) : Measurable (driverRead p t) := by
  have h1 (u : ℝ≥0) : Measurable fun q : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => q.1 u :=
    (measurable_pi_apply u).comp measurable_fst
  have h2 (u : ℝ≥0) : Measurable fun q : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => q.2.1 0 u :=
    (measurable_pi_apply u).comp ((measurable_pi_apply 0).comp measurable_snd.fst)
  exact ((((h1 t).sub (h1 0)).add (((h2 t).sub (h2 0)).const_mul _)).div_const _).sub_const _

/-- 34.2, card 21 from the increment transforms of card 20. -/
theorem noise_of_center (p : Seed) (M : Measure DiskPair) [IsProbabilityMeasure M]
    (hcont : ∀ᵐ x ∂M, Continuous x.1.W ∧ Continuous (x.1.V 0))
    (h20 : ∀ (s t : ℝ≥0), s ≤ t → ∀ u : ℝ,
      condExp (observed (fun x : DiskPair => x.1.past s)) M
          (fun x => cis (u * (driver p t x - driver p s x))) =ᵐ[M]
        fun _ => charGaussian 0 (u^2*((t:ℝ)-s))) :
    ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair),
      Adapted F (fun t x => x.1.past t) ∧
      InteractingSLE.IsFilteredBrownianReal F (driver p) M := by
  have hpast (t : ℝ≥0) : Measurable fun x : DiskPair => x.1.past t :=
    (measurable_past t).comp measurable_fst
  have hle (t : ℝ≥0) : observed (fun x : DiskPair => x.1.past t) ≤
      (inferInstance : MeasurableSpace DiskPair) := (hpast t).comap_le
  have hmono : Monotone fun t : ℝ≥0 => observed (fun x : DiskPair => x.1.past t) := by
    intro s t hst
    have he : (fun x : DiskPair => x.1.past s) = clipPast s ∘ fun x : DiskPair => x.1.past t :=
      funext fun x => past_clip x.1 hst
    change MeasurableSpace.comap (fun x : DiskPair => x.1.past s) inferInstance ≤
      MeasurableSpace.comap (fun x : DiskPair => x.1.past t) inferInstance
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_clipPast s).comap_le
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair) :=
    ⟨fun t => observed (fun x : DiskPair => x.1.past t), hmono, hle⟩
  have hFad : Adapted F (fun t x => x.1.past t) := fun t =>
    Measurable.of_comap_le le_rfl
  have hBF (t : ℝ≥0) : Measurable[F t] (driver p t) := by
    have he : driver p t = driverRead p t ∘ fun x : DiskPair => x.1.past t :=
      funext fun x => driver_eq_read p t x
    rw [he]
    exact (measurable_driverRead p t).comp (hFad t)
  have hBm (t : ℝ≥0) : Measurable (driver p t) := (hBF t).mono (F.le t) le_rfl
  have hB0 (x : DiskPair) : driver p 0 x = 0 := by
    unfold driver
    simp
  -- the law of an increment on an event of the past
  have hrestr (s t : ℝ≥0) (hst : s ≤ t) (D : Set DiskPair) (hD : MeasurableSet[F s] D) :
      (M.restrict D).map (fun x => driver p t x - driver p s x) =
        M D • gaussianReal 0 (t - s) := by
    have hΔ : Measurable fun x => driver p t x - driver p s x := (hBm t).sub (hBm s)
    haveI : IsFiniteMeasure (M D • gaussianReal 0 (t - s)) :=
      Measure.smul_finite _ (measure_ne_top M D)
    refine Measure.ext_of_charFun (funext fun u => ?_)
    have hcis : Integrable (fun x => cis (u * (driver p t x - driver p s x))) M := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
      · refine (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp (hΔ.const_mul u)).mul_const
            Complex.I)).aestronglyMeasurable
      · unfold cis
        rw [Complex.norm_exp_ofReal_mul_I]
    have h1 : charFun ((M.restrict D).map (fun x => driver p t x - driver p s x)) u =
        ∫ x in D, cis (u * (driver p t x - driver p s x)) ∂M := by
      rw [charFun_apply_real, integral_map hΔ.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      unfold cis
      push_cast
      rfl
    have h2 : (∫ x in D, cis (u * (driver p t x - driver p s x)) ∂M) =
        (M D).toReal • charGaussian 0 (u^2*((t:ℝ)-s)) := by
      rw [← setIntegral_condExp (F.le s) hcis hD,
        setIntegral_congr_ae (F.le s D hD) ((h20 s t hst u).mono fun x hx _ => hx),
        setIntegral_const]
      rfl
    have h3 : charFun (M D • gaussianReal 0 (t - s)) u =
        (M D).toReal • charFun (gaussianReal 0 (t - s)) u := by
      rw [charFun_apply_real, charFun_apply_real, integral_smul_measure]
    rw [h1, h2, h3, charFun_gaussianReal]
    congr 1
    unfold charGaussian
    rw [NNReal.coe_sub hst]
    congr 1
    push_cast
    ring
  have hlaw (s t : ℝ≥0) (hst : s ≤ t) :
      M.map (fun x => driver p t x - driver p s x) = gaussianReal 0 (t - s) := by
    have := hrestr s t hst univ MeasurableSet.univ
    rwa [Measure.restrict_univ, measure_univ, one_smul] at this
  have hrect (s t : ℝ≥0) (hst : s ≤ t) (C : Set ℝ) (hC : MeasurableSet C) (D : Set DiskPair)
      (hD : MeasurableSet[F s] D) :
      M ((fun x => driver p t x - driver p s x) ⁻¹' C ∩ D) =
        M ((fun x => driver p t x - driver p s x) ⁻¹' C) * M D := by
    have hΔ : Measurable fun x => driver p t x - driver p s x := (hBm t).sub (hBm s)
    have h1 := congrArg (fun μ : Measure ℝ => μ C) (hrestr s t hst D hD)
    have h2 := congrArg (fun μ : Measure ℝ => μ C) (hlaw s t hst)
    simp only [Measure.map_apply hΔ hC, Measure.restrict_apply (hΔ hC), Measure.smul_apply,
      smul_eq_mul] at h1 h2
    rw [h1, h2, mul_comm]
  have hindep (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => driver p t ω - driver p s ω) inferInstance)
        (F s) M := by
    rw [Indep_iff]
    rintro _ D ⟨C, hC, rfl⟩ hD
    exact hrect s t hst C hC D hD
  have hinc : HasIndepIncrements (driver p) M := by
    intro n τ hτ
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S
    induction S using Finset.induction_on_max with
    | empty =>
      intro sets _
      simp
    | insert a S ha ih =>
      intro sets hsets
      have haS : a ∉ S := fun h => (ha a h).false
      have hpastset : MeasurableSet[F (τ a.castSucc)]
          (⋂ i ∈ S, (fun ω => driver p (τ i.succ) ω - driver p (τ i.castSucc) ω) ⁻¹' sets i) := by
        refine S.measurableSet_biInter fun i hi => ?_
        have hia : i < a := ha i hi
        have h1 : τ i.succ ≤ τ a.castSucc := hτ (Fin.succ_le_castSucc_iff.2 hia)
        have h2 : τ i.castSucc ≤ τ a.castSucc :=
          hτ (Fin.castSucc_le_castSucc_iff.2 hia.le)
        have hm : Measurable[F (τ a.castSucc)]
            (fun ω => driver p (τ i.succ) ω - driver p (τ i.castSucc) ω) :=
          ((hBF _).mono (F.mono h1) le_rfl).sub ((hBF _).mono (F.mono h2) le_rfl)
        exact hm (hsets i (Finset.mem_insert_of_mem hi))
      rw [Finset.set_biInter_insert, Finset.prod_insert haS,
        hrect (τ a.castSucc) (τ a.succ) (hτ a.castSucc_lt_succ.le) (sets a)
          (hsets a (Finset.mem_insert_self _ _)) _ hpastset,
        ih fun i hi => hsets i (Finset.mem_insert_of_mem hi)]
  have hpre : IsPreBrownianReal (driver p) M := by
    refine HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t => ?_) hinc
    refine ⟨(hBm t).aemeasurable, ?_⟩
    have h := hlaw 0 t bot_le
    simpa only [hB0, sub_zero, tsub_zero] using h
  have hbm : IsBrownianReal (driver p) M := by
    refine ⟨hpre, hcont.mono fun x hx => ?_⟩
    have h1 : Continuous fun t : ℝ≥0 => x.1.W t := hx.1
    have h2 : Continuous fun t : ℝ≥0 => x.1.V 0 t := hx.2
    change Continuous fun t : ℝ≥0 =>
      (x.1.W t - x.1.W 0 + p.ρ/2*(x.1.V 0 t - x.1.V 0 0))/Real.sqrt p.q - p.b*t
    exact (((h1.sub continuous_const).add
      (continuous_const.mul (h2.sub continuous_const))).div_const _).sub
      (continuous_const.mul NNReal.continuous_coe)
  exact ⟨F, hFad, ⟨hbm, hBF, hindep⟩⟩

end IGBlueprint.Lib.N34_2
