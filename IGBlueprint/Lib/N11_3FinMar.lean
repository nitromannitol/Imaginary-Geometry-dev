import IGBlueprint.Lib.N11_3FinRes
import IGBlueprint.Lib.N11_3FinDefs
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.StrongMarkovLive

/-! # Node 11.3: the two marginals of the law of the records

`Th`: the law of the records of the auxiliary chord, on the allowed paths. Its image under `frontOf` is comparable to the
law of the front (`marg_front`), its first marginal is below a multiple of the base measure and has a lower density on the
open routes (`marg_base`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint

variable {D : BoxData} {N : ℕ} {H k δ B : ℝ} {a : ChordData}

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem meas_match : MeasurableSet {p : Curve × Curve | p.1.start = p.2.finish} :=
  measurableSet_eq_fun (N1_1.measurable_start.comp measurable_fst) (N1_1.measurable_finish.comp measurable_snd)

end

/-- The law of the records on the allowed paths. -/
def Th (k : ℝ) (D : BoxData) (a : ChordData) : Measure BoxRecord :=
  ((a.law k).restrict (Fwd D)).map (recd D)

theorem ae_ends (hk : ordinary k) (ha : a.good) (hl : a.w.legal) : ∀ᵐ z ∂a.law k, z.start = a.launch ∧ z.finish = a.goal := by
  have hw := ha.1
  have hfm : AEMeasurable (fun c : Curve => c.map a.f) (chordal k a.w) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact ha.2.1.2 (ae_trace_half hk hw)
  have hm : MeasurableSet {z : Curve | z.start = a.launch ∧ z.finish = a.goal} :=
    (meas_start (A := {a.launch}) isClosed_singleton).inter (meas_finish (A := {a.goal}) isClosed_singleton)
  refine (ae_map_iff (p := fun z : Curve => z.start = a.launch ∧ z.finish = a.goal) hfm hm).2 ?_
  filter_upwards [ae_fine_path hk hw] with c ⟨b, hb, e, h⟩
  obtain ⟨γ, ρ, σ, p⟩ := N11_1FinFin.exists_par hb.reg.gen hb.reg.pos
  have hc : c = Curve.ofFun γ := e.symm.trans p.path
  have hmp : c.map a.f = Curve.ofFun (a.f ∘ γ) := by
    rw [hc]; exact N11_1FinFin.map_path p.cont (ha.2.1.2.mono (by rintro _ ⟨v, hv, rfl⟩; exact p.shut v hv))
  have hfin : γ 1 = pole := by
    have h1 : b.path.finish = pole := StrongMarkov.path_finish' hb.reg.gen (h hl)
    rwa [p.path, (ends_ofFun p.cont).2] at h1
  obtain ⟨h1, h2⟩ := ends_ofFun (ha.2.1.2.comp p.cont p.shut)
  rw [hmp]
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · show a.f (γ 0) = _; rw [p.start hb.reg.gen]; rfl
  · show a.f (γ 1) = _; rw [hfin]; rfl

theorem th_finite (hk : ordinary k) (hD : D.valid N H) (ha : a.good) : IsFiniteMeasure (Th k D a) := by
  have := law_prob hk ha
  unfold Th; infer_instance

theorem th_admitted (hk : ordinary k) (hD : D.valid N H) (ha : a.good) (hl : a.w.legal) (hg : a.goal = D.fixed.launch) :
    ∀ᵐ x ∂Th k D a, D.admitted x := by
  have h1 : ∀ᵐ z ∂(a.law k).restrict (Fwd D), D.admitted (recd D z) := by
    filter_upwards [ae_restrict_mem (meas_Fwd hD), ae_restrict_of_ae (ae_ends hk ha hl)] with z h1 h2
    exact recd_admitted hD h1 (h2.2.trans hg)
  -- the set is measurable
  have hE := hD.1
  have hm : MeasurableSet {x : BoxRecord | D.admitted x} := by
    have m1 : Measurable fun x : BoxRecord => x.2.1.rev := meas_rev.comp (measurable_fst.comp measurable_snd)
    have m2 : Measurable fun x : BoxRecord => x.2.2 := measurable_snd.comp measurable_snd
    have hs : MeasurableSet {x : BoxRecord | x.2.2.start = x.1.finish} := (m2.prodMk measurable_fst) meas_match
    exact ((meas_frontOf) (front_arcs hD).meas).inter ((measurableSet_eq_fun ((meas_crossing hE).comp meas_frontOf) measurable_fst).inter
      ((measurableSet_eq_fun ((meas_toV hE).comp meas_frontOf) m1).inter (hs.inter
        ((m2 (meas_finish (A := {D.fixed.launch}) isClosed_singleton)).inter (m2 (meas_follows hD.2.2.2.2.1))))))
  exact (ae_map_iff (meas_recd hD).aemeasurable hm).2 h1

/-- **The law of the front.** -/
theorem marg_front {p : ℝ} (hp : 0 < p) (hk : ordinary k) (hD : D.valid N H) (ha : a.good) (hl : a.w.legal)
    {q : Curve → ℝ≥0∞} (hq : ∀ S, MeasurableSet S → ∫⁻ y in S, q y ∂((a.law k).map fun c => c.through D.box.w) ≤
        a.law k {z | z.through D.box.w ∈ S ∧ D.small.follows (z.after (z.through D.box.w))})
    (hlow : ∀ᵐ y ∂((a.law k).map fun c => c.through D.box.w), y.finish ∈ D.box.w → y.start ∉ D.box.w →
      D.small.beyond a (fun _ => 0) δ y → ENNReal.ofReal p ≤ q y)
    (hb : ∀ c, D.front c → a.launch = c.start → D.small.beyond a (fun _ => 0) δ c) :
    Near |Real.log p| ((Th k D a).map BoxData.frontOf) (arcs k a D.box.w {c | D.front c}) := by
  have hE := hD.1
  have hΦ := front_arcs hD
  have hT := meas_toW hE
  have eT : ∀ S, MeasurableSet S → (Th k D a).map BoxData.frontOf S = a.law k (D.box.toW ⁻¹' S ∩ Fwd D) := fun S hS => by
    unfold Th
    rw [Measure.map_map meas_frontOf (meas_recd hD), Measure.map_apply (meas_frontOf.comp (meas_recd hD)) hS,
      Measure.restrict_apply ((meas_frontOf.comp (meas_recd hD)) hS)]
    congr 2
    ext z
    show BoxData.frontOf (recd D z) ∈ S ↔ _
    rw [frontOf_recd hD]; rfl
  have eA : ∀ S, MeasurableSet S → arcs k a D.box.w {c | D.front c} S = (a.law k).map D.box.toW (S ∩ {c | D.front c}) := fun S hS => by
    unfold arcs; rw [Measure.restrict_apply hS]; rfl
  refine .of_le (fun S hS => ?_) fun S hS => ?_
  · rw [eT S hS, eA S hS, Measure.map_apply hT (hS.inter hΦ.meas)]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp |Real.log p|) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (abs_nonneg _))
    refine le_trans ?_ (le_mul_of_one_le_left zero_le h1)
    exact measure_mono fun z hz => ⟨hz.1, hz.2.1⟩
  · rw [eT S hS, eA S hS]
    have hS' := hS.inter hΦ.meas
    have hst : ∀ᵐ y ∂(a.law k).map D.box.toW, y.start = a.launch := by
      refine (ae_map_iff (p := fun y : Curve => y.start = a.launch) hT.aemeasurable
        (meas_start (A := {a.launch}) isClosed_singleton)).2 ?_
      filter_upwards [ae_ends hk ha hl] with z hz
      exact (fromW_start hE z).2.2.trans hz.1
    have h1 : ENNReal.ofReal p * (a.law k).map D.box.toW (S ∩ {c | D.front c}) ≤ a.law k (D.box.toW ⁻¹' S ∩ Fwd D) := by
      calc ENNReal.ofReal p * (a.law k).map D.box.toW (S ∩ {c | D.front c})
          = ∫⁻ _ in S ∩ {c | D.front c}, ENNReal.ofReal p ∂(a.law k).map D.box.toW := by rw [setLIntegral_const]
        _ ≤ ∫⁻ y in S ∩ {c | D.front c}, q y ∂(a.law k).map D.box.toW := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hS', ae_restrict_of_ae hlow, ae_restrict_of_ae hst] with y h1 h2 h3
            exact h2 (hΦ.fin _ h1.2) (hΦ.st _ h1.2) (hb y h1.2 h3.symm)
        _ ≤ a.law k (D.box.toW ⁻¹' S ∩ Fwd D) := (hq _ hS').trans (measure_mono fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩)
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp |Real.log p|) * ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 : ℝ) = Real.exp (-Real.log p) * p := by rw [Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_abs _)) hp.le
    calc (a.law k).map D.box.toW (S ∩ {c | D.front c})
        ≤ (ENNReal.ofReal (Real.exp |Real.log p|) * ENNReal.ofReal p) * (a.law k).map D.box.toW (S ∩ {c | D.front c}) :=
          le_mul_of_one_le_left zero_le h2
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right h1 _

/-- The first marginal of the records on a set. -/
theorem th_fst (hD : D.valid N H) {S : Set Curve} (hS : MeasurableSet S) :
    (Th k D a).map Prod.fst S = ((a.law k).restrict (Fwd D)) (D.box.crossing ⁻¹' S) := by
  unfold Th
  rw [Measure.map_map measurable_fst (meas_recd hD), Measure.map_apply (measurable_fst.comp (meas_recd hD)) hS]
  rfl

/-- The same set for the reversed path. -/
theorem rev_fst (hD : D.valid N H) {S : Set Curve} (hS : MeasurableSet S) (L : Measure Curve) :
    ((L.map Curve.rev).restrict (Fwd D)) (D.box.crossing ⁻¹' S) =
      L {y | y ∈ Bwd D ∧ D.segment (y.through D.box.v) ∈ S} := by
  have h1 := (meas_crossing hD.1) hS
  rw [Measure.restrict_apply h1, Measure.map_apply meas_rev (h1.inter (meas_Fwd hD))]
  congr 1
  ext y
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨h4, h5⟩ := fwd_bwd hD h3
    rw [N14_1.rev_rev_curve] at h4 h5
    refine ⟨h4, ?_⟩
    rw [h5]; exact h2
  · rintro ⟨h2, h3⟩
    have h4 : y.rev ∈ Fwd D := bwd_fwd hD (by rw [N14_1.rev_rev_curve]; exact h2)
    obtain ⟨-, h5⟩ := fwd_bwd hD h4
    rw [N14_1.rev_rev_curve] at h5
    refine ⟨?_, h4⟩
    show D.box.crossing y.rev ∈ S
    rw [← h5]; exact h3

/-- **The law of the crossing.** -/
theorem marg_base (hk : ordinary k) (hD : D.valid N H) {M₁ M₂ : ℝ}
    (h1 : Near M₁ ((a.law k).restrict (Fwd D)) (((a.reverse.law k).map Curve.rev).restrict (Fwd D)))
    (h2 : Near M₂ (arcs k D.fixed D.box.v {c | D.rear c}) (arcs k a.reverse D.box.v {c | D.rear c})) :
    (Th k D a).map Prod.fst ≤ ENNReal.ofReal (Real.exp (M₁ + M₂)) • D.base k ∧
    ∀ q : Curve → ℝ≥0∞, Measurable q → (∀ S, MeasurableSet S → ∫⁻ y in S, q y ∂((a.reverse.law k).map fun c => c.through D.box.v) ≤
        a.reverse.law k {z | z.through D.box.v ∈ S ∧ D.outer.follows (z.after (z.through D.box.v))}) →
      ∀ S, MeasurableSet S → ∫⁻ u in D.segment ⁻¹' S, q u ∂(arcs k D.fixed D.box.v {c | D.rear c}) ≤
        ENNReal.ofReal (Real.exp (M₁ + M₂)) * (Th k D a).map Prod.fst S := by
  have hE := hD.1
  have hΨ := rear_arcs hD
  have hsm := meas_segment hD
  have hthr : Measurable fun c : Curve => c.through D.box.v := N37_3.measurable_through (v_closed hE)
  have hee : ENNReal.ofReal (Real.exp (M₁ + M₂)) = ENNReal.ofReal (Real.exp M₁) * ENNReal.ofReal (Real.exp M₂) := by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  constructor
  · refine Measure.le_iff.2 fun S hS => ?_
    have hS' := hsm hS
    rw [th_fst hD hS, Measure.smul_apply, smul_eq_mul, hee, mul_assoc]
    refine (h1.apply _).trans (mul_le_mul_right ?_ _)
    rw [rev_fst hD hS]
    calc a.reverse.law k {y | y ∈ Bwd D ∧ D.segment (y.through D.box.v) ∈ S}
        ≤ arcs k a.reverse D.box.v {c | D.rear c} (D.segment ⁻¹' S) := by
          unfold arcs
          rw [Measure.restrict_apply hS', Measure.map_apply hthr (hS'.inter hΨ.meas)]
          exact measure_mono fun y hy => ⟨hy.2, hy.1.1⟩
      _ ≤ _ := h2.symm.apply _
      _ = _ := by
          congr 1
          exact (Measure.map_apply hsm hS).symm
  · intro q hq hqq S hS
    have hS' := hsm hS
    rw [th_fst hD hS, hee, mul_comm (ENNReal.ofReal (Real.exp M₁)), mul_assoc]
    calc ∫⁻ u in D.segment ⁻¹' S, q u ∂(arcs k D.fixed D.box.v {c | D.rear c})
        ≤ ENNReal.ofReal (Real.exp M₂) * ∫⁻ u in D.segment ⁻¹' S, q u ∂(arcs k a.reverse D.box.v {c | D.rear c}) := by
          rw [← smul_eq_mul, ← lintegral_smul_measure, ← Measure.restrict_smul]
          exact lintegral_mono' (Measure.restrict_mono subset_rfl h2.1) le_rfl
      _ ≤ _ := by
          refine mul_le_mul_right ?_ _
          refine le_trans ?_ (h1.symm.apply _)
          rw [rev_fst hD hS]
          unfold arcs
          rw [Measure.restrict_restrict hS']
          refine (hqq _ (hS'.inter hΨ.meas)).trans (measure_mono fun y hy => ?_)
          exact ⟨⟨hy.1.2, hy.2⟩, hy.1.1⟩

end IGBlueprint.Lib.N11_3Fin
