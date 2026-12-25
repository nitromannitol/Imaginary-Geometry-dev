import MoTWeld.AddContinuous

/-!
# A free field has circle averages and an area measure, as a limit along all radii

* `patch_glue`, `area_window`, `area_glue`: passage to a smaller window, and gluing over a countable cover.
* `dom_circle`: Statement 76.1 on one ball, where the field is a free field plus a continuous function.
* `circleAll`: the statement for every law of fields which are locally a free field plus a continuous function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1Fin MoT.Anc MoT.S03A2
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.AllRadii

variable {U V : Window} {h : Fld U}

/-- Circles read on the small window are circles of the large one. -/
theorem patch_glue {W : ℕ → Window} (hW : ∀ i, W i ≤ U) (hUW : points U ⊆ ⋃ i, points (W i))
    (H : ∀ i, CirclePatch (restrictField (W i) h) (points (W i))) : CirclePatch h (points U) := by
  -- near one point
  have loc : ∀ z₀ ∈ points U, ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧
      ContinuousOn (fun p : ℂ × ℝ => quantumCircle h p.1 p.2) (Metric.closedBall z₀ ρ ×ˢ Ioo 0 δ) ∧
      ∀ z ∈ Metric.closedBall z₀ ρ, ∀ r ∈ Ioo 0 δ, Metric.closedBall z r ⊆ points U ∧
        Tendsto (fun n => h (circleTest (U := U) z r n)) atTop (𝓝 (quantumCircle h z r)) := by
    intro z₀ hz₀
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hUW hz₀)
    obtain ⟨ρ, hρ, hρW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((W i).isOpen.mem_nhds hi)
    have hK := isCompact_closedBall z₀ ρ
    obtain ⟨δ, hδ, h1, h2⟩ := H i _ hρW hK
    obtain ⟨δ', hδ', h3⟩ := fit_two (U := W i) hK hρW
    have hq : ∀ z ∈ Metric.closedBall z₀ ρ, ∀ r ∈ Ioo 0 (min δ δ'),
        quantumCircle h z r = quantumCircle (restrictField (W i) h) z r := fun z hz r hr =>
      (qc_window (hW i) h hr.1 (h3 z hz r (hr.2.trans_le (min_le_right _ _)))).symm
    refine ⟨ρ, hρ, min δ δ', lt_min hδ hδ', ?_, fun z hz r hr => ?_⟩
    · exact (h1.mono fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans_le (min_le_left _ _)⟩).congr fun p hp => hq p.1 hp.1 p.2 hp.2
    · have h4 := h2 z hz r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
      refine ⟨h4.1.trans (hW i), ?_⟩
      rw [hq z hz r hr]
      exact h4.2.congr' (circleTest_window (hW i) h hr.1 (h3 z hz r (hr.2.trans_le (min_le_right _ _))))
  intro K hKU hK
  choose! ρ hρ δ hδ hc ht using loc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun z => Metric.ball z (ρ z)) fun z hz => Metric.ball_mem_nhds z (hρ z (hKU hz))
  obtain ⟨η, hη, hηt⟩ : ∃ η : ℝ, 0 < η ∧ ∀ z ∈ t, η ≤ δ z := by
    rcases t.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, by simp [h0]⟩
    · exact ⟨t.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun z hz => hδ z (hKU (htK z hz)), fun z hz => Finset.inf'_le _ hz⟩
  refine ⟨η, hη, fun p hp => ?_, fun z hz r hr => ?_⟩
  · obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (hcov hp.1)
    refine ((hc z (hKU (htK z hz))).continuousAt (prod_mem_nhds ?_ ?_)).continuousWithinAt
    · exact mem_of_superset (Metric.isOpen_ball.mem_nhds hpz) Metric.ball_subset_closedBall
    · exact Ioo_mem_nhds hp.2.1 (hp.2.2.trans_le (hηt z hz))
  · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hcov hz)
    exact ht w (hKU (htK w hw)) z (Metric.ball_subset_closedBall hzw) r ⟨hr.1, hr.2.trans_le (hηt w hw)⟩

/-- The approximants on two windows agree on compact sets, for small radii. -/
theorem area_window (γ : ℝ) (hVU : V ≤ U) (h : Fld U) {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ points V) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (localArea γ (restrictField V h) ε).restrict K = (localArea γ h ε).restrict K := by
  obtain ⟨δ, hδ, h1⟩ := fit_two (U := V) hK hKV
  refine eventually_small ⟨δ, hδ, fun ε hε => ?_⟩
  have h2 : ∀ z ∈ K, Metric.closedBall z ε ⊆ points V := fun z hz =>
    (Metric.closedBall_subset_closedBall (by linarith [hε.1])).trans (h1 z hz ε hε.2)
  have k1 : K ⊆ {z | Metric.closedBall z ε ⊆ points V} := h2
  have k2 : K ⊆ {z | Metric.closedBall z ε ⊆ points U} := fun z hz => (h2 z hz).trans hVU
  rw [localArea_eq, localArea_eq, apx_restrict (A := fun ε => {z | Metric.closedBall z ε ⊆ points V}) hK k1,
    apx_restrict (A := fun ε => {z | Metric.closedBall z ε ⊆ points U}) hK k2]
  refine withDensity_congr_ae ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun z hz => ?_))
  simp only [qc_window hVU h hε.1 (h1 z hz ε hε.2)]

theorem area_fin (γ : ℝ) (H : CirclePatch h (points U)) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), localArea γ h ε K < ⊤ := by
  filter_upwards [(patch_ev H hKU hK).1, (patch_ev H hKU hK).2] with ε h1 h2
  rw [localArea_eq]
  exact apx_fin hK h2 h1

theorem area_glue {γ : ℝ} {W : ℕ → Window} (hW : ∀ i, W i ≤ U) (hUW : points U ⊆ ⋃ i, points (W i))
    (hp : CirclePatch h (points U)) {μ : ℕ → Measure ℂ} (H : ∀ i, AreaLimit γ (restrictField (W i) h) (μ i)) :
    AreaLimit γ h (glued (fun i => points (W i)) μ) := by
  refine vagueLocal_iff.2 fun e he => ?_
  refine Vg.glue (fun i => (W i).isOpen) hW hUW (fun K hK hKU => he.eventually (area_fin γ hp hK hKU)) fun i => ?_
  exact (vagueLocal_iff.1 (H i) e he).congr fun K hK hKV => he.eventually (area_window γ (hW i) h hK hKV)

/-- A limit along all radii is the chosen dyadic limit. -/
theorem areaLimit_eq {γ : ℝ} (hp : CirclePatch h (points U)) {μ : Measure ℂ} (H : AreaLimit γ h μ) : areaLimit γ h = μ :=
  dyadicMeasure_eq U.isOpen ⟨H.1, H.2.1, fun _ hB hBc => tendsto_dyadic.eventually (area_fin γ hp hBc hB),
    fun f h1 h2 h3 => (H.2.2 f h1 h2 h3).comp tendsto_dyadic⟩

/-- One ball. -/
theorem dom_circle {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {z : ℂ} {r : ℝ} {μ : Measure (Fld (ballW z r))} (H : DomGFF (ballW z r) μ) :
    ∀ᵐ h ∂μ, CirclePatch h (points (ballW z r)) ∧ ∃ ν, AreaLimit γ h ν := by
  have : LocallyCompactSpace (points (ballW z r)) := (ballW z r).isOpen.locallyCompactSpace
  have hb : Bornology.IsBounded (points (ballW z r)) := Metric.isBounded_ball
  refine dom_event (A := points (ballW z r)) (E := id) (Good := fun h => CirclePatch h (points (ballW z r)) ∧ ∃ ν, AreaLimit γ h ν)
    (ballW z r).isOpen.measurableSet subset_rfl subset_closure measurable_id
    (fun h u hu ⟨h1, ν, h2⟩ => ?_) (fun Ω _ P Z hZ => ?_) (S03S2.domGFF_iff.1 H)
  · obtain ⟨k1, k2⟩ := areaAdd γ hγ _ h ν u hu h1 h2
    exact ⟨k1, _, k2⟩
  · have hz := (S03S2.gff_iff_zb.1 hZ).2
    have h1 := (IGBlueprint.n76_1 γ hγ).2.1 (ballW z r) (ballW z r).isOpen hb
    rw [show gffLaw (ballW z r) 0 = P.map Z from
      (Lib.N25_2.map_eq_gffLaw_zero (LQGMetric.zbAdmissible_of_isBounded hb) hz).symm] at h1
    filter_upwards [ae_of_ae_map hz.measurable.aemeasurable h1] with ω hω
    exact ⟨hω.1, _, hω.2.1⟩

/-- **Circle averages and area along all radii**, for almost every field which is locally a free field plus a continuous function. -/
theorem circleAll :
    ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ →
    ∀ᵐ h ∂μ, CirclePatch h (points U) ∧ AreaLimit γ h (qArea γ h) := by
  intro γ hγ U μ hμ
  have hq := (anc_3_1 hγ).2.2.2.2.1 U μ hμ
  obtain ⟨z, r, hz, hc, hd⟩ := hμ
  have hW : ∀ i, ballW (z i) (r i) ≤ U := fun i => Metric.ball_subset_closedBall.trans (hz i)
  have h1 : ∀ i, ∀ᵐ h ∂μ, CirclePatch (restrictField (ballW (z i) (r i)) h) (points (ballW (z i) (r i))) ∧
      ∃ ν, AreaLimit γ (restrictField (ballW (z i) (r i)) h) ν := fun i =>
    ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable (dom_circle hγ (hd i))
  filter_upwards [ae_all_iff.2 h1, hq] with h hh hqh
  choose ν hν using fun i => (hh i).2
  have hp : CirclePatch h (points U) := patch_glue hW hc fun i => (hh i).1
  have hl := area_glue hW hc hp hν
  refine ⟨hp, ?_⟩
  rw [hqh, areaLimit_eq hp hl]
  exact hl

end MoT.Weld.AllRadii
