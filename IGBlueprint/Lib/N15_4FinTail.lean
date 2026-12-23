import IGBlueprint.Lib.N15_4FinStop
import IGBlueprint.Lib.N15_4FinPatch
import IGBlueprint.Lib.N5_4FinLand

/-!
# Node 15.4: after the first visit of `J` the chord avoids a compact real set

**`land_avoid_pos`**: for `0 < k < 4` and a legal word, if the chord visits the compact set `J ∌ 0`
with its part up to the visit in `F` with positive probability, then with positive probability it
does so and has no point of the compact real set `Z` (disjoint from `J`) after the first visit.

By the strong Markov property the part after the visit is the image of a legal chord under a chart
continuous up to the boundary (`chart_pos`); the points of `Z` have boundary parameters in a band
`β₁ ≤ |x| ≤ β₂`, which a legal chord avoids with positive probability (`avoid_pos`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N5_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

theorem continuous_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem isClosed_realPt {Z : Set ℝ} (hZ : IsCompact Z) : IsClosed (realPt '' Z) :=
  (hZ.image continuous_realPt).isClosed

theorem pole_notMem_realPt (Z : Set ℝ) : pole ∉ realPt '' Z := by
  rintro ⟨x, -, h⟩
  exact OnePoint.coe_ne_infty _ h

theorem tendsto_realPt : Tendsto realPt (cocompact ℝ) (𝓝 pole) := by
  have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (cocompact ℝ) (cocompact ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact
  have h2 : Tendsto ((↑) : ℂ → Sph) (coclosedCompact ℂ) (𝓝 OnePoint.infty) :=
    OnePoint.tendsto_coe_infty
  rw [coclosedCompact_eq_cocompact] at h2
  exact h2.comp h1

/-- Real points read as `Z` by a boundary chart lie in a band. -/
theorem band_of_chart {f : SphereMap} (hf : ContinuousOn f (closure half)) {Z : Set ℝ}
    (hZ : IsCompact Z) (h0 : f (pt 0) ∉ realPt '' Z) (hp : f pole = pole) :
    ∃ β₁ β₂, 0 < β₁ ∧ β₁ ≤ β₂ ∧ ∀ x : ℝ, f (realPt x) ∈ realPt '' Z → x ∈ band β₁ β₂ := by
  have hZo : IsOpen (realPt '' Z)ᶜ := (isClosed_realPt hZ).isOpen_compl
  have hg : Continuous fun x : ℝ => f (realPt x) :=
    hf.comp_continuous continuous_realPt N9_8.realPt_mem_closure_half
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, f (realPt x) ∈ (realPt '' Z)ᶜ :=
    hg.continuousAt.eventually (hZo.mem_nhds (by
      show f (realPt 0) ∉ _
      rwa [show realPt 0 = pt 0 by simp [realPt]]))
  obtain ⟨β₁, hβ₁, hb1⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 : ∀ᶠ x : ℝ in cocompact ℝ, f (realPt x) ∈ (realPt '' Z)ᶜ := by
    have h3 : Tendsto realPt (cocompact ℝ) (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2
        ⟨tendsto_realPt, Eventually.of_forall N9_8.realPt_mem_closure_half⟩
    have h4 : Tendsto (fun x => f (realPt x)) (cocompact ℝ) (𝓝 (f pole)) :=
      (hf pole N4_5.pole_mem_closure_half).tendsto.comp h3
    rw [hp] at h4
    exact h4.eventually (hZo.mem_nhds (pole_notMem_realPt Z))
  obtain ⟨C, hC, hCs⟩ := Filter.mem_cocompact.1 h2
  obtain ⟨M, hM⟩ := hC.isBounded.exists_norm_le
  refine ⟨β₁, max β₁ M, hβ₁, le_max_left _ _, fun x hx => ⟨?_, ?_⟩⟩
  · by_contra h
    exact hb1 (y := x) (by rw [Real.dist_eq, sub_zero]; exact not_le.1 h) hx
  · by_contra h
    refine hCs (a := x) (fun hxC => h ?_) hx
    exact (hM x hxC).trans (le_max_right _ _)

theorem finish_map_on {f : SphereMap} (hf : ContinuousOn f (closure half)) {c : Curve}
    (hc : c.trace ⊆ closure half) : (c.map f).finish = f c.finish := by
  rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf, N4_3Rep.finish_ofRaw,
    N17_2Chart.comp_apply]
  exact congrArg f (N17_2Chart.run_coe c 1).symm

/-- **The image of a legal chord under a boundary chart avoids a compact real set with positive
probability.** -/
theorem chart_pos {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) {f : SphereMap}
    {U : Set Sph} {y : Sph} (hU : U ⊆ half) (hf : ChordChart f U y pole) {Z : Set ℝ}
    (hZ : IsCompact Z) (hy : y ∉ realPt '' Z) :
    0 < chordal k w
      {d | (d.map f).finish = pole ∧ Disjoint (d.map f).trace (realPt '' Z)} := by
  obtain ⟨⟨hun, hcont⟩, h0, hp⟩ := hf
  obtain ⟨β₁, β₂, hβ, hββ, hb⟩ := band_of_chart hcont hZ (by rwa [h0]) hp
  refine (avoid_pos hk hw hβ hββ).trans_le (measure_mono fun d hd => ?_)
  obtain ⟨⟨-, -, hfin, htr, -⟩, hdis⟩ := hd
  refine ⟨?_, ?_⟩
  · rw [finish_map_on hcont htr, show d.finish = pole from hfin, hp]
  · rw [N19_2.trace_map_eq htr hcont, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hqZ
    rcases N5_2Fin.closure_half_cases' (htr hq) with h | rfl | ⟨x, rfl⟩
    · obtain ⟨z, hz, hze⟩ := hU (hun.2.2.1.mapsTo h)
      obtain ⟨x, -, hx⟩ := hqZ
      have e : z = (x : ℂ) := OnePoint.coe_injective (hze.trans hx.symm)
      have hz' : 0 < z.im := hz
      rw [e, Complex.ofReal_im] at hz'
      exact lt_irrefl _ hz'
    · rw [hp] at hqZ
      exact pole_notMem_realPt Z hqZ
    · exact disjoint_left.1 hdis hq (mem_image_of_mem _ (hb x hqZ))

theorem finish_cut {K : Set Sph} (hK : IsClosed K) {c : Curve} (hc : c ∈ (setStop K).hits) :
    ((setStop K).cut c).finish ∈ K := by
  show (c.part 0 (c.firstTime K)).finish ∈ K
  rw [part_eq_scale c (ft_mem K c), N4_3Rep.finish_ofRaw]
  show c.rep (scaleI _ 1) ∈ K
  rw [scaleI_one]
  exact rep_ft hK hc

/-- The visit of `J` within `F`, after which `Z` is avoided. -/
def Past (J : Set ℝ) (F : Set ℂ) (Z : Set ℝ) (c : Curve) : Prop :=
  ∃ T ∈ Ioo (0 : ℝ) 1, c.run T ∈ realPt '' J ∧ (∀ t ∈ Icc 0 T, c.run t ∈ pt '' F) ∧
    ∀ t ∈ Icc T 1, c.run t ∉ realPt '' Z

/-- **After the first visit of `J` the chord avoids `Z` with positive probability.** -/
theorem land_avoid_pos {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) {J Z : Set ℝ} {F : Set ℂ}
    (hJ : IsCompact J) (hJ0 : (0 : ℝ) ∉ J) (hF : IsCompact F) (hZ : IsCompact Z)
    (hJZ : Disjoint J Z) (h : 0 < chordal k w (Land J F)) :
    0 < chordal k w {c | N4_5I.Good c ∧ Past J F Z c} := by
  have hk0 := hk.1
  set K := realPt '' J with hKdef
  have hK : IsClosed K := isClosed_realPt hJ
  have h0K : pt 0 ∉ K := by
    rintro ⟨x, hx, he⟩
    have e : (x : ℂ) = 0 := OnePoint.coe_injective he
    rw [Complex.ofReal_eq_zero] at e
    exact hJ0 (e ▸ hx)
  have hKZ : Disjoint K (realPt '' Z) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    have e : (x' : ℂ) = x := OnePoint.coe_injective he
    exact disjoint_left.1 hJZ hx (Complex.ofReal_injective e ▸ hx')
  set S := setStop K with hSdef
  have hS : S.Valid := setStop_valid hK
  have hc0 : c0 ∉ S.hits := by
    rintro ⟨t, ht⟩
    have : c0.rep t = pt 0 := by
      have hr := (N17_2Chart.run_coe c0 t).symm
      have hm : c0.run t ∈ c0.trace := mem_image_of_mem _ t.2
      have htr : c0.trace = (fun _ : ℝ => pt 0) '' I := N5_2.trace_ofFun continuousOn_const
      rw [htr] at hm
      obtain ⟨_, _, he⟩ := hm
      rw [hr, ← he]
    rw [this] at ht
    exact h0K ht
  have hgood := ae_goodSt hk0 hw.1 hL hR
  have hlegal := ae_legal_all hk0 hw (hgood.mono fun a ha => ha.2.1)
    (hgood.mono fun a ha => ha.2.2.1)
  set B : Set Curve := {d | d.finish = pole ∧ Disjoint d.trace (realPt '' Z)} with hBdef
  have hB : MeasurableSet B := by
    refine (measurable_run 1 (measurableSet_singleton pole)).inter ?_
    exact N6_3Fin.measurableSet_miss (isClosed_realPt hZ)
  obtain ⟨κ, ⟨hF', -, hκm, -, hrect⟩, hκ⟩ := restart_live hk0 hw.1 hS hgood hc0
    (Λ := fun y => chordal k (segWord w y))
    (by
      filter_upwards [hgood, ae_wordM hk0 hw.1 hL hR] with a ha hm hp
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha) (hitE_lt_top hS ha hp).ne
      show chordal k (a.reword w (hitE S a).toNNReal) = chordal k (segWord w (S.cut a.path))
      rw [reword_eq_segWord w ha hm hpos, segment_hitE hS ha hp])
    (R := fun _ f ν' => 0 < ν' {d | d.map f ∈ B})
    (by
      filter_upwards [hgood, ae_wordM hk0 hw.1 hL hR, hlegal] with a ha hm hl hp
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha) (hitE_lt_top hS ha hp).ne
      have hseg := segment_hitE hS ha hp
      obtain ⟨U, hU, hch⟩ := segChart_chord ha hpos
      rw [hseg] at hU hch
      have hleg : (segWord w (S.cut a.path)).legal := by
        rw [← hseg, ← reword_eq_segWord w ha hm hpos]; exact hl _
      have hUh : U ⊆ half := by
        obtain ⟨z, -, rfl⟩ := hU
        exact (connectedComponentIn_subset _ _).trans sdiff_subset
      exact chart_pos hk hleg hUh hch hZ
        (disjoint_left.1 hKZ (finish_cut hK hp.1)))
  set μ := chordal k w with hμ
  set A : Set Curve := {y | y.trace ⊆ pt '' F} with hAdef
  have hFc : IsClosed (pt '' F) := (hF.image OnePoint.continuous_coe).isClosed
  have hA : MeasurableSet A := (N17_2Chart.isClosed_traceIn hFc).measurableSet
  have hrd := N5_2Fin.ready_of_cum hw.1 fun s => hw.2 s 0 le_rfl
  have hG := N4_5I.C3a k w ⟨hk.1, hk.2.le⟩ hrd hw
  have hκpos : ∀ᵐ c ∂μ.restrict S.live, 0 < κ (S.cut c) B := by
    filter_upwards [ae_of_ae_map hF' hκ] with c hc
    obtain ⟨U, f, ν', -, -, h1, h2, h3⟩ := hc
    rw [← h3]
    exact h1.trans_le (Measure.le_map_apply h2 B)
  have hland : 0 < (μ.restrict S.live) (S.cut ⁻¹' A) := by
    rw [Measure.restrict_apply (hS.2.1 hA)]
    by_contra hn
    have hn' := nonpos_iff_eq_zero.1 (not_lt.1 hn)
    refine h.ne' (measure_mono_null (t := (S.cut ⁻¹' A ∩ S.live) ∪ {c | ¬N4_5I.Good c})
      (fun c hc => ?_) (measure_union_null hn' hG))
    by_cases hgc : N4_5I.Good c
    · left
      obtain ⟨t, ht, hu⟩ := hc
      have hhit : c ∈ S.hits := ⟨t, ht⟩
      have hTI := ft_mem K c
      have hcA : S.cut c ∈ A := by
        show (c.part 0 (c.firstTime K)).trace ⊆ _
        rw [N15_1.trace_part c le_rfl hTI.1 hTI.2]
        rintro _ ⟨u, hu', rfl⟩
        have hu1 : u ∈ I := ⟨hu'.1, hu'.2.trans hTI.2⟩
        rw [show c.run u = c.rep ⟨u, hu1⟩ from N17_2Chart.run_coe c ⟨u, hu1⟩]
        exact hu ⟨u, hu1⟩ (hu'.2.trans (ft_le ht))
      refine ⟨hcA, hhit, fun he => ?_⟩
      have hcA' : (S.cut c).trace ⊆ pt '' F := hcA
      rw [he] at hcA'
      obtain ⟨z, -, hz⟩ := hcA' (show c.run 1 ∈ c.trace from mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)
      rw [hgc.2.2.1] at hz
      exact OnePoint.coe_ne_infty z hz
    · exact Or.inr hgc
  have hev : 0 < (μ.restrict S.live) {c | S.cut c ∈ A ∧ S.tail c ∈ B} := by
    rw [hrect A B hA hB]
    by_contra hn
    have hn' := nonpos_iff_eq_zero.1 (not_lt.1 hn)
    have hm : AEMeasurable (fun c => κ (S.cut c) B) ((μ.restrict S.live).restrict (S.cut ⁻¹' A)) :=
      (((Measure.measurable_coe hB).comp_aemeasurable hκm).comp_aemeasurable hF').restrict
    have h1 := (lintegral_eq_zero_iff' hm).1 hn'
    have h2 : ∀ᵐ c ∂(μ.restrict S.live).restrict (S.cut ⁻¹' A), False := by
      filter_upwards [h1, ae_restrict_of_ae hκpos] with c h1 h2
      exact h2.ne' h1
    rw [ae_iff] at h2
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h2
    exact hland.ne' h2
  rw [Measure.restrict_apply' (measurableSet_live hS)] at hev
  by_contra hn
  have hn' := nonpos_iff_eq_zero.1 (not_lt.1 hn)
  refine hev.ne' (measure_mono_null (fun c hc => ?_) (measure_union_null hn' hG))
  by_cases hgc : N4_5I.Good c
  · left
    refine ⟨hgc, ?_⟩
    obtain ⟨⟨hcA, hcB⟩, hhit, -⟩ := hc
    have hTI := ft_mem K c
    have hTK : c.run (c.firstTime K) ∈ K := by
      rw [show c.run _ = c.rep ⟨_, hTI⟩ from N17_2Chart.run_coe c ⟨_, hTI⟩]
      exact rep_ft hK hhit
    have hLc : 0 < Lc c := Lc_pos_of_ne (by
      show c.run 0 ≠ c.run 1
      rw [hgc.2.1, hgc.2.2.1]
      exact OnePoint.coe_ne_infty _)
    refine ⟨c.firstTime K, ⟨lt_of_le_of_ne hTI.1 fun he => ?_, lt_of_le_of_ne hTI.2 fun he => ?_⟩,
      hTK, fun t ht => ?_, fun t ht hZt => ?_⟩
    · rw [← he, hgc.2.1] at hTK
      exact h0K hTK
    · rw [he, hgc.2.2.1] at hTK
      exact pole_notMem_realPt J hTK
    · refine hcA ?_
      show c.run t ∈ (c.part 0 (c.firstTime K)).trace
      rw [N15_1.trace_part c le_rfl hTI.1 hTI.2]
      exact mem_image_of_mem _ ht
    · refine disjoint_left.1 hcB.2 ?_ hZt
      show c.run t ∈ (c.after (c.part 0 (c.firstTime K))).trace
      rw [N1_1.after_part c hTI hLc, N15_1.trace_part c hTI.1 hTI.2 le_rfl]
      exact mem_image_of_mem _ ht
  · exact Or.inr hgc

end IGBlueprint.Lib.N15_4Fin
