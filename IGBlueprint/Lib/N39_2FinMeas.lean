import IGBlueprint.Lib.N39_2FinTest
import IGBlueprint.Lib.CurveMeas

/-!
# Node 39.2: measurable sets of forks and the thinning of an event

`measurable_trF`: the moved fork is Borel in the move and the fork. `meas_near`: the forks near a point. `exists_thin`: if `μ ≪ ν`,
an event of positive `μ`-measure contains one on which `μ` is at most a multiple of `ν`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **The thinning.** -/
theorem exists_thin {X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν)
    {G : Set X} (hG : MeasurableSet G) (h0 : 0 < μ G) :
    ∃ G' ⊆ G, MeasurableSet G' ∧ 0 < μ G' ∧ ∃ K : ℝ, 0 < K ∧ ∀ N, MeasurableSet N → μ (G' ∩ N) ≤ ENNReal.ofReal K * ν N := by
  have hm := Measure.measurable_rnDeriv μ ν
  let S : ℕ → Set X := fun n => {x | μ.rnDeriv ν x ≤ n}
  have hS : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le hm measurable_const
  have hfin : ∀ᵐ x ∂μ, x ∈ ⋃ n, S n := by
    refine h.ae_le ?_
    filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx.ne
    exact mem_iUnion.2 ⟨n, hn.le⟩
  have h1 : 0 < μ (⋃ n, G ∩ S n) := by
    rw [← inter_iUnion]
    refine h0.trans_le (le_of_eq (measure_congr ?_))
    filter_upwards [hfin] with x hx
    exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  obtain ⟨n, hn⟩ : ∃ n, 0 < μ (G ∩ S n) := by
    by_contra hc
    exact h1.ne' (measure_iUnion_null fun n => le_antisymm (not_lt.1 fun h => hc ⟨n, h⟩) bot_le)
  refine ⟨G ∩ S n, inter_subset_left, hG.inter (hS n), hn, n + 1, by positivity, fun N hN => ?_⟩
  have h2 : μ (S n ∩ N) ≤ n * ν N := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν h]
    rw [withDensity_apply _ ((hS n).inter hN)]
    calc ∫⁻ x in S n ∩ N, μ.rnDeriv ν x ∂ν ≤ ∫⁻ _ in S n ∩ N, (n : ℝ≥0∞) ∂ν :=
          setLIntegral_mono measurable_const fun x hx => hx.1
      _ = n * ν (S n ∩ N) := by rw [setLIntegral_const]
      _ ≤ n * ν N := by gcongr; exact inter_subset_right
  refine (measure_mono (inter_subset_inter_left N inter_subset_right)).trans (h2.trans ?_)
  gcongr
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  exact_mod_cast n.le_succ

theorem continuous_act : Continuous fun p : ℂ × Sph => translate p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, x⟩
  induction x using OnePoint.rec with
  | coe z =>
    have ho : IsOpenEmbedding (Prod.map id pt : ℂ × ℂ → ℂ × Sph) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    have h1 : ContinuousAt ((fun p : ℂ × Sph => translate p.1 p.2) ∘ (Prod.map id pt : ℂ × ℂ → ℂ × Sph)) (a, z) := by
      have : Continuous fun p : ℂ × ℂ => pt (p.2 + p.1) := OnePoint.continuous_coe.comp (by fun_prop)
      exact this.continuousAt
    exact ho.continuousAt_iff.1 h1
  | infty =>
    intro U hU
    change U ∈ 𝓝 (OnePoint.infty : Sph) at hU
    obtain ⟨V, hVU, hVo, hV⟩ := mem_nhds_iff.1 hU
    obtain ⟨-, hK⟩ := (OnePoint.isOpen_iff_of_mem hV).1 hVo
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hW : (pt '' closedBall (0 : ℂ) (R + ‖a‖ + 1))ᶜ ∈ 𝓝 (OnePoint.infty : Sph) :=
      (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).mem_nhds
        (by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw)
    refine mem_map.2 ?_
    filter_upwards [prod_mem_nhds (ball_mem_nhds a one_pos) hW] with p hp
    obtain ⟨b, x⟩ := p
    obtain ⟨hb, hx⟩ := hp
    change translate b x ∈ U
    refine hVU ?_
    induction x using OnePoint.rec with
    | infty => exact hV
    | coe w =>
      by_contra hc
      have h1 := hR (w + b) hc
      refine hx ⟨w, ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      have h2 : ‖b‖ ≤ ‖a‖ + 1 := by
        have h3 := norm_le_norm_add_norm_sub a b
        have h4 : dist b a < 1 := hb
        rw [dist_eq_norm, norm_sub_rev] at h4
        linarith
      have h5 := norm_sub_le (w + b) b
      rw [add_sub_cancel_right] at h5
      linarith

section Curves

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- The raw curve moved by `a`. -/
def rawTr (a : ℂ) (f : RawCurve) : RawCurve := ⟨fun s => translate a (f s), (cont_tr a).comp f.continuous⟩

theorem map_eq_rawTr (c : Curve) (a : ℂ) : c.map (translate a) = Curve.ofRaw (rawTr a c.rep) := by
  change Curve.ofFun (translate a ∘ c.run) = _
  unfold Curve.ofFun
  congr 1
  ext s
  rw [N1_2.ofFun_spec ((cont_tr a).comp_continuousOn (N1_2.continuousOn_run c)) s]
  change translate a (c.run s) = translate a (c.rep s)
  rw [CurveMeas.run_rep c s.2]

theorem measurable_map_tr : Measurable fun x : ℂ × Curve => x.2.map (translate x.1) := by
  have h1 : Continuous fun x : ℂ × RawCurve => rawTr x.1 x.2 := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_act.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have e : (fun x : ℂ × Curve => x.2.map (translate x.1)) =
      (fun y : ℂ × RawCurve => Curve.ofRaw (rawTr y.1 y.2)) ∘ (fun x : ℂ × Curve => (x.1, x.2.rep)) :=
    funext fun x => map_eq_rawTr x.2 x.1
  rw [e]
  exact (CurveBorel.continuous_ofRaw.comp h1).measurable.comp
    (measurable_fst.prodMk (CurveRepMeasurable.measurable_rep.comp measurable_snd))

/-- The curves which come near a point. -/
theorem meas_near_curve (y : ℂ) (t : ℝ) : MeasurableSet {c : Curve | ∃ v ∈ c.finiteTrace, ‖y - v‖ < t} := by
  have hK : IsClosed (pt '' ball y t)ᶜ := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl
  have h1 : MeasurableSet {c : Curve | c.trace ⊆ (pt '' ball y t)ᶜ} := (N17_2Chart.isClosed_traceIn hK).measurableSet
  convert h1.compl using 1
  ext c
  constructor
  · rintro ⟨v, hv, h⟩ h2
    exact h2 hv ⟨v, by rw [mem_ball, dist_comm, dist_eq_norm]; exact h, rfl⟩
  · intro h
    obtain ⟨x, hx, h2⟩ := not_subset.1 h
    obtain ⟨v, hv, rfl⟩ := not_not.1 h2
    exact ⟨v, hx, by rw [mem_ball, dist_comm, dist_eq_norm] at hv; exact hv⟩

end Curves

theorem measurable_trF : Measurable fun x : ℂ × Fork => trF x.1 x.2 :=
  Measurable.of_eval fun i => measurable_map_tr.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- The records whose fork comes near a point. -/
def nearR (y : ℂ) (t : ℝ) : Set TrialRecord := {x | ∃ Y : Fork, x.2 = some Y ∧ ∃ v ∈ Y.union, ‖y - v‖ < t}

theorem meas_nearR (y : ℂ) (t : ℝ) : MeasurableSet (nearR y t) := by
  have h1 : MeasurableSet {Y : Fork | ∃ v ∈ Y.union, ‖y - v‖ < t} := by
    have e : {Y : Fork | ∃ v ∈ Y.union, ‖y - v‖ < t} = ⋃ i : Fin 2, (fun Y : Fork => Y i) ⁻¹'
        {c : Curve | ∃ v ∈ c.finiteTrace, ‖y - v‖ < t} := by
      ext Y
      simp only [mem_iUnion, Fin.exists_fin_two]
      constructor
      · rintro ⟨v, hv | hv, h⟩
        · exact Or.inl ⟨v, hv, h⟩
        · exact Or.inr ⟨v, hv, h⟩
      · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
        · exact ⟨v, Or.inl hv, h⟩
        · exact ⟨v, Or.inr hv, h⟩
    rw [e]
    exact MeasurableSet.iUnion fun i => measurable_pi_apply i (meas_near_curve y t)
  convert measurable_snd (meas_some_image h1) using 1
  ext x
  constructor
  · rintro ⟨Y, h, h2⟩; exact ⟨Y, h2, h.symm⟩
  · rintro ⟨Y, h2, h⟩; exact ⟨Y, h.symm, h2⟩

end IGBlueprint.Lib.N39_2Fin
