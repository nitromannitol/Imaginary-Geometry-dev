import IGBlueprint.Lib.N15_4FinTail
import IGBlueprint.Lib.N61_1L
import QuantumZipper.Proofs.Thm18.G4CMeasLusin

/-!
# Node 6.5: changing a chord after its first visit of a closed set

* `exists_same`: if `D` charges every fibre class of a Borel map `Φ` that `E` charges, then almost
  every point of `E` has a partner in `D` with the same value of `Φ`, off a given null set.
* `chord_move`: almost every chord which visits the closed set `K` has a partner, off a given null
  set, with the same part up to the first visit of `K` and without points of the compact real set
  `Z` afterwards.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N15_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- **Partners in the fibre.** -/
theorem exists_same {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure Ω} [IsFiniteMeasure μ] {Φ : Ω → X} (hΦ : Measurable Φ)
    {D E : Set Ω} (hD : MeasurableSet D)
    (h : ∀ B, MeasurableSet B → μ (Φ ⁻¹' B ∩ D) = 0 → μ (Φ ⁻¹' B ∩ E) = 0)
    {N : Set Ω} (hN : μ N = 0) :
    ∀ᵐ ω ∂μ, ω ∈ E → ∃ ω' ∈ D, ω' ∉ N ∧ Φ ω' = Φ ω := by
  let _ := upgradeStandardBorel X
  set N' := toMeasurable μ N
  have hN' : μ N' = 0 := by rw [measure_toMeasurable, hN]
  set A : Set X := Φ '' (D \ N')
  have hA : AnalyticSet A :=
    (hD.diff (measurableSet_toMeasurable μ N)).analyticSet_image hΦ
  have : IsFiniteMeasure (μ.map Φ) := inferInstance
  have hAn : NullMeasurableSet Aᶜ (μ.map Φ) :=
    (QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hA (μ.map Φ)).compl
  obtain ⟨B, hBA, hB, hBe⟩ := hAn.exists_measurable_subset_ae_eq
  have h1 : μ (Φ ⁻¹' B ∩ D) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hN'
    by_contra hn
    exact hBA hω.1 ⟨ω, ⟨hω.2, hn⟩, rfl⟩
  have h2 := h B hB h1
  have h3 : (μ.map Φ) (Aᶜ \ B) = 0 := ae_le_set.1 hBe.symm.le
  have h4 : μ (Φ ⁻¹' (Aᶜ \ B)) = 0 := Measure.preimage_null_of_map_null hΦ.aemeasurable h3
  have h5 : μ (Φ ⁻¹' B ∩ E ∪ Φ ⁻¹' (Aᶜ \ B)) = 0 := measure_union_null h2 h4
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with ω hω hE
  have hA' : Φ ω ∈ A := by
    by_contra hn
    by_cases hb : Φ ω ∈ B
    · exact hω (Or.inl ⟨hb, hE⟩)
    · exact hω (Or.inr ⟨hn, hb⟩)
  obtain ⟨ω', ⟨hD', hn'⟩, he⟩ := hA'
  exact ⟨ω', hD', fun h => hn' (subset_toMeasurable μ N h), he⟩

variable {k : ℝ} {w : Word}

/-- Almost every stage of a legal word is good. -/
theorem ae_goodSt_legal (hk : 0 < k) (hw : w.legal) : ∀ᵐ a ∂stageLaw k w, a ∈ GoodSt := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  obtain ⟨e, X, hrun, -, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hEv⟩, hfrz⟩ := id hrun
  have hlife := N61_1.life_eq_top_of_legal hw hrun
  have hM : ∀ᵐ a ∂stageLaw k w, a ∈ goodM := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ goodM) hXm.aemeasurable measurableSet_goodM]
    filter_upwards [hfrz, hlife, hEv.2.2.2.2.2] with ω h1 h2 hp
    exact mem_goodM ⟨h1.2, h2, ⟨h1.1.1, h1.1.2.1⟩, hp.1⟩
  filter_upwards [hM] with a ha using goodM_sub ha

/-- Almost every stage of a legal word reads its images. -/
theorem ae_wordM_legal (hk : 0 < k) (hw : w.legal) : ∀ᵐ a ∂stageLaw k w, a ∈ wordM w := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  obtain ⟨e, X, hrun, -, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hEv⟩, hfrz⟩ := id hrun
  have hlife := N61_1.life_eq_top_of_legal hw hrun
  rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ wordM w) hXm.aemeasurable
    (measurableSet_wordM w)]
  filter_upwards [hfrz, hlife, hEv.2.2.2.2.2] with ω h1 h2 hp
  intro q
  set t : ℝ≥0 := (q : ℝ).toNNReal
  have hζ : ENNReal.ofReal (t : ℝ) < (Drive.life ∘ Stage.toDrive ∘ X) ω := by
    show ENNReal.ofReal (t : ℝ) < (X ω).life
    rw [h2]
    exact ENNReal.ofReal_lt_top
  have hWc : ContinuousOn (X ω).W (Iic t) := h1.1.1.continuousOn
  rw [InteractingSLE.Theorem14.GW2Bh.imgStateRead_eq _ _ hWc]
  unfold imgSt InteractingSLE.Theorem14.GW2Sdg.imgState
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · exact InteractingSLE.Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp hζ le_rfl i
  · exact InteractingSLE.Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp hζ le_rfl j

theorem c0_notMem {K : Set Sph} (h0K : pt 0 ∉ K) : c0 ∉ (setStop K).hits := by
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

/-- The part after the first visit of `K` has no point of `Z`. -/
def Off (K : Set Sph) (S : Set Sph) (c : Curve) : Prop :=
  c.firstTime K < 1 ∧ Disjoint (c.part (c.firstTime K) 1).trace S

theorem firstTime_lt {K : Set Sph} (hK : IsClosed K) {c : Curve} (hp : c.finish ∉ K)
    (h : c ∈ (setStop K).hits) : c.firstTime K < 1 := by
  refine lt_of_le_of_ne (ft_mem K c).2 fun he => hp ?_
  have h1 := rep_ft hK h
  rw [← N1_2.run_eq_rep] at h1
  have h2 : c.run (c.firstTime K) ∈ K := h1
  rw [he] at h2
  exact h2

theorem hits_of_lt {K : Set Sph} (hK : IsClosed K) {c : Curve} (h : c.firstTime K < 1) :
    c ∈ (setStop K).hits := by
  rcases (N37_3.firstTime_le_iff hK c (c.firstTime K)).1 le_rfl with h1 | ⟨t, -, ht⟩
  · exact absurd h1 (not_le.2 h)
  · exact ⟨t, ht⟩

theorem measurableSet_off {K S : Set Sph} (hK : IsClosed K) (hS : IsClosed S) :
    MeasurableSet {c | Off K S c} := by
  have hf := N2_9.measurable_firstTime hK
  have hp : Measurable fun c : Curve => c.part (c.firstTime K) 1 :=
    CurveMeas.measurable_part.comp (measurable_id.prodMk (hf.prodMk measurable_const))
  exact (measurableSet_lt hf measurable_const).inter (hp (N6_3Fin.measurableSet_miss hS))

/-- Every class of initial parts charged at the visit of `K` is charged without points of `Z`
afterwards. -/
theorem chord_after (hk : flowing k) (hw : w.legal) {K : Set Sph} (hK : IsClosed K)
    (h0K : pt 0 ∉ K) (hpK : pole ∉ K) {Z : Set ℝ} (hZ : IsCompact Z)
    (hKZ : Disjoint K (realPt '' Z)) {A : Set Curve} (hA : MeasurableSet A)
    (h : chordal k w ((fun c => c.through K) ⁻¹' A ∩ {c | Off K (realPt '' Z) c}) = 0) :
    chordal k w ((fun c => c.through K) ⁻¹' A ∩ (setStop K).hits) = 0 := by
  have hk0 := hk.1
  set S := setStop K with hSdef
  have hS : S.Valid := setStop_valid hK
  have hc0 : c0 ∉ S.hits := c0_notMem h0K
  have hgood := ae_goodSt_legal hk0 hw
  have hlegal := ae_legal_all hk0 hw (hgood.mono fun a ha => ha.2.1)
    (hgood.mono fun a ha => ha.2.2.1)
  set B : Set Curve := {d | d.finish = pole ∧ Disjoint d.trace (realPt '' Z)} with hBdef
  have hB : MeasurableSet B := by
    refine (measurable_run 1 (measurableSet_singleton pole)).inter ?_
    exact N6_3Fin.measurableSet_miss (isClosed_realPt hZ)
  obtain ⟨κ, ⟨hF', -, hκm, -, hrect⟩, hκ⟩ := restart_live hk0 hw.1 hS hgood hc0
    (Λ := fun y => chordal k (segWord w y))
    (by
      filter_upwards [hgood, ae_wordM_legal hk0 hw] with a ha hm hp
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha) (hitE_lt_top hS ha hp).ne
      show chordal k (a.reword w (hitE S a).toNNReal) = chordal k (segWord w (S.cut a.path))
      rw [reword_eq_segWord w ha hm hpos, segment_hitE hS ha hp])
    (R := fun _ f ν' => 0 < ν' {d | d.map f ∈ B})
    (by
      filter_upwards [hgood, ae_wordM_legal hk0 hw, hlegal] with a ha hm hl hp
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
  have hrd := N5_2Fin.ready_of_cum hw.1 fun s => hw.2 s 0 le_rfl
  have hG := N4_5I.C3a k w ⟨hk.1, hk.2.le⟩ hrd hw
  have hκpos : ∀ᵐ c ∂μ.restrict S.live, 0 < κ (S.cut c) B := by
    filter_upwards [ae_of_ae_map hF' hκ] with c hc
    obtain ⟨U, f, ν', -, -, h1, h2, h3⟩ := hc
    rw [← h3]
    exact h1.trans_le (Measure.le_map_apply h2 B)
  -- facts on good chords
  have hfact : ∀ c, N4_5I.Good c → c ∈ S.hits → c.firstTime K < 1 ∧
      S.tail c = c.part (c.firstTime K) 1 ∧ c ∈ S.live := by
    intro c hgc hhit
    have hlt := firstTime_lt hK (by rw [show c.finish = pole from hgc.2.2.1]; exact hpK) hhit
    have hTI := ft_mem K c
    have hLc : 0 < Lc c := Lc_pos_of_ne (by
      show c.run 0 ≠ c.run 1
      rw [hgc.2.1, hgc.2.2.1]
      exact OnePoint.coe_ne_infty _)
    refine ⟨hlt, ?_, hhit, fun he => ?_⟩
    · show c.after (c.part 0 (c.firstTime K)) = _
      exact after_part hLc hTI
    · have h1 : (S.cut c).finish = c.run (c.firstTime K) := by
        show (c.part 0 (c.firstTime K)).finish = _
        rw [part_eq_scale c hTI, N4_3Rep.finish_ofRaw]
        show c.rep (scaleI _ 1) = _
        rw [scaleI_one, N17_2Chart.run_coe c ⟨_, hTI⟩]
      rw [he, show c.finish = pole from hgc.2.2.1,
        show c.run _ = c.rep ⟨_, hTI⟩ from N17_2Chart.run_coe c ⟨_, hTI⟩] at h1
      exact hpK (h1 ▸ rep_ft hK hhit)
  have hev : (μ.restrict S.live) {c | S.cut c ∈ A ∧ S.tail c ∈ B} = 0 := by
    rw [Measure.restrict_apply' (measurableSet_live hS)]
    refine measure_mono_null (t := (((fun c => c.through K) ⁻¹' A ∩
      {c | Off K (realPt '' Z) c}) ∪ {c | ¬N4_5I.Good c})) (fun c hc => ?_)
      (measure_union_null h hG)
    by_cases hgc : N4_5I.Good c
    · obtain ⟨⟨hcA, hcB⟩, hhit, -⟩ := hc
      obtain ⟨h1, h2, -⟩ := hfact c hgc hhit
      exact Or.inl ⟨hcA, h1, h2 ▸ hcB.2⟩
    · exact Or.inr hgc
  have hzero : (μ.restrict S.live) (S.cut ⁻¹' A) = 0 := by
    rw [hrect A B hA hB] at hev
    have hm : AEMeasurable (fun c => κ (S.cut c) B) ((μ.restrict S.live).restrict (S.cut ⁻¹' A)) :=
      (((Measure.measurable_coe hB).comp_aemeasurable hκm).comp_aemeasurable hF').restrict
    have h1 := (lintegral_eq_zero_iff' hm).1 hev
    have h2 : ∀ᵐ c ∂(μ.restrict S.live).restrict (S.cut ⁻¹' A), False := by
      filter_upwards [h1, ae_restrict_of_ae hκpos] with c h1 h2
      exact h2.ne' h1
    rw [ae_iff] at h2
    simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using h2
  rw [Measure.restrict_apply' (measurableSet_live hS)] at hzero
  refine measure_mono_null (fun c hc => ?_) (measure_union_null hzero hG)
  by_cases hgc : N4_5I.Good c
  · exact Or.inl ⟨hc.1, (hfact c hgc hc.2).2.2⟩
  · exact Or.inr hgc

/-- **Changing a chord after its first visit of `K`.** -/
theorem chord_move (hk : flowing k) (hw : w.legal) {K : Set Sph} (hK : IsClosed K)
    (h0K : pt 0 ∉ K) (hpK : pole ∉ K) {Z : Set ℝ} (hZ : IsCompact Z)
    (hKZ : Disjoint K (realPt '' Z)) {N : Set Curve} (hN : chordal k w N = 0) :
    ∀ᵐ c ∂chordal k w, c ∈ (setStop K).hits →
      ∃ c', Off K (realPt '' Z) c' ∧ c' ∉ N ∧ c'.through K = c.through K := by
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  exact exists_same (N2_9.measurable_through hK)
    (measurableSet_off hK (isClosed_realPt hZ))
    (fun B hB h => chord_after hk hw hK h0K hpK hZ hKZ hB h) hN

end IGBlueprint.Lib.N6_5Fin
