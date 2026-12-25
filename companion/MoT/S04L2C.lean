import MoT.S04L2B

/-!
# L2, part C: the glued path has the law `R^{v,d}`

For `d > 0` this is Williams' decomposition from the library (`QuantumZipper`), with `R^{v,d}` as the path after its last zero (L1 (d)). For `d = 0`
let `d ↓ 0` with the same Brownian motions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L2

open S04L1 QuantumZipper.Williams

/-- A measure on the path space is determined by the law of the function `t ↦ w t`. -/
theorem eq_of_map_coe {μ ν : Measure HalfPath}
    (h : μ.map (fun (w : HalfPath) (t : ℝ≥0) => w t) = ν.map fun (w : HalfPath) (t : ℝ≥0) => w t) : μ = ν := by
  have hm : Measurable fun (w : HalfPath) (t : ℝ≥0) => w t := measurable_pi_iff.2 measurable_evalP
  have he : (ContinuousMap.measurableSpace : MeasurableSpace HalfPath) ≤
      MeasurableSpace.comap (fun (w : HalfPath) (t : ℝ≥0) => w t) MeasurableSpace.pi := by
    set m := MeasurableSpace.comap (fun (w : HalfPath) (t : ℝ≥0) => w t) MeasurableSpace.pi
    have : @Measurable HalfPath HalfPath m ContinuousMap.measurableSpace id :=
      (@ContinuousMap.measurable_iff_eval ℝ≥0 ℝ _ _ _ _ _ _ _ _ HalfPath m id).2 fun t =>
        (measurable_pi_apply t).comp (comap_measurable _)
    exact fun s hs => this hs
  ext s hs
  obtain ⟨t, ht, rfl⟩ := he s hs
  rw [← Measure.map_apply hm ht, h, Measure.map_apply hm ht]

/-- A Brownian motion read through a measure preserving map. -/
theorem isBrownianReal_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {f : Ω' → Ω} (hf : MeasurePreserving f P' P) :
    IsBrownianReal (fun t ω => B t (f ω)) P' :=
  { hasLaw := fun I => (hB.hasLaw I).comp ⟨hf.measurable.aemeasurable, hf.map_eq⟩
    cont := hf.quasiMeasurePreserving.ae hB.cont }

/-- The path after its last zero. -/
def aftP (y : HalfPath) : HalfPath := shiftPath (Lev.lastVisit y 0) y

theorem measurable_aftP : Measurable aftP := by
  have h : aftP = fun y : HalfPath => fwdT 0 (Lev.lastVisit y 0, y) := by
    funext y; ext u
    exact (sub_zero _).symm
  rw [h]
  exact (continuous_fwdT 0).measurable.comp ((measurable_lastVisit 0).prodMk measurable_id)

theorem aftP_zero {y : HalfPath} (hy : y 0 = 0) : aftP y 0 = 0 := by
  show y (Lev.lastVisit y 0 + 0) = 0
  rw [add_zero]
  by_cases hb : BddAbove {t | y t = 0}
  · exact (isClosed_singleton.preimage y.continuous).csSup_mem ⟨0, hy⟩ hb
  · rw [Lev.lastVisit, csSup_of_not_bddAbove hb, csSup_empty]; exact hy

/-- The glued path of the library is `glueP`. -/
theorem glued_eq {v d b : ℝ} {w w' : HalfPath} (hw : w 0 = 0) (hw' : w' 0 = 0) (u : ℝ≥0) :
    glued b (fun t => √v * w t + -d * t) (fun t => √v * w' t + d * t) u =
      glueP (drP v b (-d, w), aftP (drP v 0 (d, w'))) u := by
  have hT : hitLevel (fun t => √v * w t + -d * t) (-b) = Lev.hitZero (drP v b (-d, w)) := by
    show sInf {t : ℝ≥0 | √v * w t + -d * t = -b} = sInf {t : ℝ≥0 | b + √v * w t + -d * t = 0}
    congr 1; ext t
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hY : (fun t : ℝ≥0 => √v * w' t + d * t) = drP v 0 (d, w') := by
    funext t; show _ = 0 + √v * w' t + d * t; ring
  have h0 : aftP (drP v 0 (d, w')) 0 = 0 := aftP_zero (by simp [drP, hw'])
  have hx0 : drP v b (-d, w) 0 = b := by simp [drP, hw]
  have hG : glueP (drP v b (-d, w), aftP (drP v 0 (d, w'))) u =
      drP v b (-d, w) (Lev.hitZero (drP v b (-d, w)) - u) + aftP (drP v 0 (d, w')) (u - Lev.hitZero (drP v b (-d, w))) := rfl
  rw [hG, glued, revHit, hT, hY]
  set T := Lev.hitZero (drP v b (-d, w))
  split_ifs with h
  · rw [tsub_eq_zero_of_le h, h0]
    show √v * w (T - u) + -d * ((T - u : ℝ≥0) : ℝ) + b = b + √v * w (T - u) + -d * ((T - u : ℝ≥0) : ℝ) + 0
    ring
  · rw [tsub_eq_zero_of_le (not_le.1 h).le, hx0, postLast, sub_zero]
    rfl

/-- **The glued path has the law `R^{v,d}`, for `d > 0`** (Williams). -/
theorem map_glueP_pos {v d b : ℝ} (hv : 0 < v) (hd : 0 < d) (hb : 0 < b) :
    ((Lev.driftLaw v (-d) b).prod (Lev.condPosLaw v d)).map glueP = Lev.condPosLaw v d := by
  have hσ : 0 < √v := Real.sqrt_pos.2 hv
  have hm : Measurable fun (w : HalfPath) (t : ℝ≥0) => w t := measurable_pi_iff.2 measurable_evalP
  have hA : Measurable fun w' => aftP (drP v 0 (d, w')) := measurable_aftP.comp (measurable_drP v 0 d)
  have hR : Lev.condPosLaw v d = Lev.wiener.map fun w' => aftP (drP v 0 (d, w')) := by
    rw [← map_after_lastZero hv hd, driftLaw_eq]
    exact Measure.map_map measurable_aftP (measurable_drP v 0 d)
  have hW := williamsDriftDecomposition_holds d (√v) b hd hσ hb (Lev.wiener.prod Lev.wiener)
    (fun t p => p.1 t) (fun t p => p.2 t) (isBrownianReal_comp isBrownianReal_wienerP measurePreserving_fst)
    (isBrownianReal_comp isBrownianReal_wienerP measurePreserving_snd) (indepFun_prod hm hm)
  have h1 : ∀ᵐ p ∂Lev.wiener.prod Lev.wiener, (p.1 : HalfPath) 0 = 0 := measurePreserving_fst.quasiMeasurePreserving.ae ae_zero
  have h2 : ∀ᵐ p ∂Lev.wiener.prod Lev.wiener, (p.2 : HalfPath) 0 = 0 := measurePreserving_snd.quasiMeasurePreserving.ae ae_zero
  apply eq_of_map_coe
  have hL : ((Lev.driftLaw v (-d) b).prod (Lev.condPosLaw v d)).map glueP =
      (Lev.wiener.prod Lev.wiener).map fun p => glueP (drP v b (-d, p.1), aftP (drP v 0 (d, p.2))) := by
    rw [hR, driftLaw_eq, Measure.map_prod_map _ _ (measurable_drP v b (-d)) hA,
      Measure.map_map measurable_glueP ((measurable_drP v b (-d)).prodMap hA)]
    rfl
  have hR' : Lev.condPosLaw v d = (Lev.wiener.prod Lev.wiener).map fun p => aftP (drP v 0 (d, p.2)) := by
    rw [hR, ← (measurePreserving_snd (μ := Lev.wiener) (ν := Lev.wiener)).map_eq, Measure.map_map hA measurable_snd]
    rw [(measurePreserving_snd (μ := Lev.wiener) (ν := Lev.wiener)).map_eq]
    rfl
  have hG : Measurable fun p : HalfPath × HalfPath => glueP (drP v b (-d, p.1), aftP (drP v 0 (d, p.2))) :=
    measurable_glueP.comp (((measurable_drP v b (-d)).comp measurable_fst).prodMk (hA.comp measurable_snd))
  have hA' : Measurable fun p : HalfPath × HalfPath => aftP (drP v 0 (d, p.2)) := hA.comp measurable_snd
  rw [hL, hR', Measure.map_map hm hG, Measure.map_map hm hA']
  refine (Measure.map_congr ?_).trans (hW.trans (Measure.map_congr (ae_of_all _ fun p => ?_)))
  · filter_upwards [h1, h2] with p hp1 hp2
    funext u
    exact ((zp_eq_glued (σ := √v) (μ := d) hb p.1.continuous hp1 u rfl rfl).trans (glued_eq hp1 hp2 u)).symm
  · funext u
    refine (yh_eq_postLast (σ := √v) (μ := d) (fun t => p.2 t) u rfl).trans ?_
    have hY : (fun t : ℝ≥0 => √v * p.2 t + d * t) = drP v 0 (d, p.2) := by
      funext t; show _ = 0 + √v * p.2 t + d * t; ring
    rw [hY, postLast, sub_zero]
    rfl

/-- The base space of all Brownian motions. -/
abbrev base : Measure (HalfPath × HalfPath × HalfPath × HalfPath) := Lev.wiener.prod (Lev.wiener.prod (Lev.wiener.prod Lev.wiener))

/-- **The glued path has the law `R^{v,d}`, for `d ≥ 0`.** -/
theorem map_glueP {v d b : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hb : 0 < b) :
    ((Lev.driftLaw v (-d) b).prod (Lev.condPosLaw v d)).map glueP = Lev.condPosLaw v d := by
  rcases hd.eq_or_lt with rfl | hd
  swap
  · exact map_glueP_pos hv hd hb
  have hΦm : ∀ e : ℝ, Measurable fun p : HalfPath × HalfPath × HalfPath × HalfPath => glueP (drP v b (-e, p.1), cpP v (e, p.2)) :=
    fun e => measurable_glueP.comp (((measurable_drP v b (-e)).comp measurable_fst).prodMk ((measurable_cpP v e).comp measurable_snd))
  have hΨm : ∀ e : ℝ, Measurable fun p : HalfPath × HalfPath × HalfPath × HalfPath => cpP v (e, p.2) :=
    fun e => (measurable_cpP v e).comp measurable_snd
  have hL : ∀ e : ℝ, ((Lev.driftLaw v (-e) b).prod (Lev.condPosLaw v e)).map glueP =
      base.map fun p => glueP (drP v b (-e, p.1), cpP v (e, p.2)) := by
    intro e
    rw [condPosLaw_eq, driftLaw_eq, Measure.map_prod_map _ _ (measurable_drP v b (-e)) (measurable_cpP v e),
      Measure.map_map measurable_glueP ((measurable_drP v b (-e)).prodMap (measurable_cpP v e))]
    rfl
  have hR : ∀ e : ℝ, Lev.condPosLaw v e = base.map fun p => cpP v (e, p.2) := by
    intro e
    have h := Measure.map_map (μ := base) (measurable_cpP v e) measurable_snd
    rw [(measurePreserving_snd (μ := Lev.wiener) (ν := Lev.wiener.prod (Lev.wiener.prod Lev.wiener))).map_eq] at h
    rw [condPosLaw_eq]
    exact h
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [hL, hR]
  have : IsProbabilityMeasure (base.map fun p => glueP (drP v b (-0, p.1), cpP v (0, p.2))) := by rw [← hL]; infer_instance
  have : IsProbabilityMeasure (base.map fun p => cpP v (0, p.2)) := by rw [← hR]; infer_instance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map (hΦm 0).aemeasurable f.continuous.aestronglyMeasurable, integral_map (hΨm 0).aemeasurable f.continuous.aestronglyMeasurable]
  have hlim : ∀ {F : ℝ → HalfPath × HalfPath × HalfPath × HalfPath → HalfPath}, (∀ e, Measurable (F e)) →
      (∀ᵐ p ∂base, Tendsto (fun n => F (e n) p) atTop (𝓝 (F 0 p))) →
      Tendsto (fun n => ∫ p, f (F (e n) p) ∂base) atTop (𝓝 (∫ p, f (F 0 p) ∂base)) := by
    intro F hF h
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => (f.continuous.measurable.comp (hF _)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun p => f.norm_coe_le_norm _) ?_
    filter_upwards [h] with p hp
    exact (f.continuous.tendsto _).comp hp
  have hcp : ∀ q, Tendsto (fun n => cpP v (e n, q)) atTop (𝓝 (cpP v (0, q))) := fun q =>
    ((continuous_cpP v).tendsto (0, q)).comp (he0.prodMk_nhds tendsto_const_nhds)
  have hdr : ∀ w, Tendsto (fun n => drP v b (-e n, w)) atTop (𝓝 (drP v b (-0, w))) := fun w =>
    ((continuous_drP v b).tendsto (-0, w)).comp (he0.neg.prodMk_nhds tendsto_const_nhds)
  have h1 := hlim hΨm (ae_of_all _ fun p => hcp p.2)
  have hz : ∀ᵐ p ∂base, (p.1 0 = 0) ∧ ∃ t : ℝ≥0, b + √v * p.1 t = 0 :=
    (measurePreserving_fst (μ := Lev.wiener) (ν := Lev.wiener.prod (Lev.wiener.prod Lev.wiener))).quasiMeasurePreserving.ae
      (ae_zero.and (ae_exists_zero hv hb))
  have h2 := hlim hΦm (by
    filter_upwards [hz] with p ⟨hp0, t, ht⟩
    refine (continuous_glueT.tendsto (Lev.hitZero (drP v b (-0, p.1)), drP v b (-0, p.1), cpP v (0, p.2))).comp
      (Tendsto.prodMk_nhds ?_ ((hdr p.1).prodMk_nhds (hcp p.2)))
    refine tendsto_hitZero (d := e) (fun n t => ?_) (fun n => (he n).le) he0 ?_ ⟨t, ?_⟩
    · show b + √v * p.1 t + -e n * t = b + √v * p.1 t + -0 * t - e n * t
      ring
    · show 0 < b + √v * p.1 0 + -0 * ((0 : ℝ≥0) : ℝ)
      simpa [hp0] using hb
    · show b + √v * p.1 t + -0 * (t : ℝ) = 0
      simpa using ht)
  refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
  have h := map_glueP_pos hv (he n) hb
  rw [hL, hR] at h
  rw [← integral_map (hΦm _).aemeasurable f.continuous.aestronglyMeasurable, h,
    integral_map (hΨm _).aemeasurable f.continuous.aestronglyMeasurable]

end MoT.S04L2
