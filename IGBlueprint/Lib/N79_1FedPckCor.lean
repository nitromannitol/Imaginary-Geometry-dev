import IGBlueprint.Lib.N79_1FedPckNex

/-!
# Node 79.1, the pocket theorem: both corners for the field, constant data

`ae_corner`: almost surely, for each bounded pocket `p` of the line `c` from `v` and each neighbourhood `U` of its entry or of its exit, the line from some base point `e i` of
`p` meets the open arc of `p`, first there, and stays in `U` until then.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N62_6Fin
open IGBlueprint.Lib.N62_6Fin.Qk

variable {p : Pocket} {c : Curve} {k c₀ φ v : ℝ} {ι : Type} {e : ι → ℝ}

/-- Some line of the family meets `c` in `F`, from a base point which `c` does not separate from `q`. -/
def NexD (e : ι → ℝ) (k c₀ φ v q : ℝ) (F : Set Sph) (c : Curve) (h : HField) : Prop :=
  ∃ i, Fre (e i - v) (q - v) c ∧ Nea (e i - v) F c (graphPath k ((two c₀ c₀).word k (e i) φ) (shiftField (e i - v) h))

theorem measurableSet_nexD [Countable ι] (hk : 0 < k) (q : ℝ) {F : Set Sph} (hF : IsClosed F) :
    MeasurableSet {z : Curve × HField | NexD e k c₀ φ v q F z.1 z.2} := by
  have h : {z : Curve × HField | NexD e k c₀ φ v q F z.1 z.2} = ⋃ i, {z | Fre (e i - v) (q - v) z.1} ∩
      {z | Nea (e i - v) F z.1 (graphPath k ((two c₀ c₀).word k (e i) φ) (shiftField (e i - v) z.2))} := by
    ext z; simp only [mem_iUnion]; rfl
  rw [h]
  refine MeasurableSet.iUnion fun i => (measurable_fst (measurableSet_fre _ _)).inter ?_
  have hG := (N15_6.fieldGraph_graphPath hk (N5_2.word_ordered (two c₀ c₀) k (e i) φ)).1
  exact (measurable_fst.prodMk (hG.comp ((measurable_shiftField (e i - v)).comp measurable_snd))) (measurableSet_nea (e i - v) hF)

/-- The corner condition for one point and one set. -/
def Cnr (v q : ℝ) (F : Set Sph) (c : Curve) : Prop :=
  ∃ p : Pocket, p.ofChord c ∧ p.last < 1 ∧ realPt (q - v) ∈ p.base ∧ (F ∈ 𝓝 (c.run p.first) ∨ F ∈ 𝓝 (c.run p.last))

theorem ae_nexD [Countable ι] (he : DenseRange e) (hk : flowing k) (h41 : Local41 k) (hC : |c₀ + φ * chi k| < lam k) (v q : ℝ) {F : Set Sph} (hF : IsClosed F) :
    ∀ᵐ z ∂paired k ((two c₀ c₀).word k v φ), Cnr v q F z.1 → NexD e k c₀ φ v q F z.1 z.2 := by
  have hk0 := hk.1
  have hd := two_valid c₀ c₀
  have hwu := N5_2.ready_of_legal (legal_two hk0 hC v)
  have hD : IsProbabilityMeasure (two c₀ c₀).law := N42_1Fin.prob_law hk hd
  have Φ : ∀ i, Fam k ((two c₀ c₀).word k (e i) φ) := fun i => (nonempty_fam h41 (N5_2.ready_of_legal (legal_two hk0 hC (e i)))).some
  obtain ⟨hl1, hl2⟩ := law_line hk hd v φ
  have hπ : IsProbabilityMeasure (paired k ((two c₀ c₀).word k v φ)) := by
    rw [← hl2]; exact (Measure.isProbabilityMeasure_map_iff hl1).2 inferInstance
  have hgood : ∀ᵐ z ∂paired k ((two c₀ c₀).word k v φ), ∀ i, (Φ i).good (shiftField (e i - v) z.2) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := (Φ i).ae_good hk0 (N5_2.word_ordered (two c₀ c₀) k (e i) φ)
    have hshift : (((two c₀ c₀).word k v φ).field k).map (shiftField (e i - v)) = ((two c₀ c₀).word k (e i) φ).field k := by
      rw [← (law_mvf hk hd v φ).2, ← (law_mvf hk hd (e i) φ).2,
        AEMeasurable.map_map_of_aemeasurable (measurable_shiftField _).aemeasurable (law_mvf hk hd v φ).1]
      exact congrArg (fun f => (two c₀ c₀).law.map f) (funext fun h => (mvf_shift k v (e i) φ h).symm)
    rw [← hshift] at h1
    have h2 := ae_of_ae_map (measurable_shiftField _).aemeasurable h1
    rw [← N37_3.paired_snd hk0 hwu.1] at h2
    exact ae_of_ae_map measurable_snd.aemeasurable h2
  obtain ⟨K, hK, hKf⟩ := N4_5ConditionalAll.C2 ⟨hk0, hk.2.le⟩ hwu
  have hKg := ae_kernel_pair hK hgood
  have hSm := measurableSet_nexD (e := e) (c₀ := c₀) (φ := φ) (v := v) hk0 q hF
  refine ae_of_given_on (F := Prod.fst) (G := Prod.snd) hK hSm (A := Cnr v q F) ?_
  filter_upwards [hKf, hKg, hK.2.2.2.1] with c h1 h2 h3
  rintro ⟨p, hp, hl, hq, hFp | hFp⟩
  · have := h3
    have hm : MeasurableSet {h | (c, h) ∈ {z : Curve × HField | NexD e k c₀ φ v q F z.1 z.2}} := measurable_prodMk_left hSm
    refine (mem_ae_iff_prob_eq_one hm).2 (le_antisymm prob_le_one (le_of_forall_lt fun δ hδ => ?_))
    obtain ⟨i, hb, hi⟩ := near_entry hk h41 hC hp hl h1 he Φ (ae_all_iff.1 h2) hFp hδ
    exact hi.trans_le (measure_mono fun h hh => ⟨i, base_free hp hb hq, hh⟩)
  · have := h3
    filter_upwards [near_exit hk h41 hC hp hl h1 he Φ (ae_all_iff.1 h2) hFp] with h ⟨i, hb, hi⟩
    exact ⟨i, base_free hp hb hq, hi⟩

theorem ae_nearD [Countable ι] (he : DenseRange e) (hk : flowing k) (hC : |c₀ + φ * chi k| < lam k) (v : ℝ) {𝓕 : Set (Set Sph)} (h𝓕 : 𝓕.Countable)
    (hcl : ∀ F ∈ 𝓕, IsClosed F) :
    ∀ᵐ h ∂(two c₀ c₀).law, ∀ q : ℚ, ∀ F ∈ 𝓕, Cnr v q F (chd (two c₀ c₀) k v φ h) →
      ∃ i, Fre (e i - v) (q - v) (chd (two c₀ c₀) k v φ h) ∧ Nea (e i - v) F (chd (two c₀ c₀) k v φ h) (chd (two c₀ c₀) k (e i) φ h) := by
  have h41 : Local41 k := (N4_1Final.n4_1 k hk.1).1
  obtain ⟨hl1, hl2⟩ := law_line hk (two_valid c₀ c₀) v φ
  refine ae_all_iff.2 fun q => (ae_ball_iff h𝓕).2 fun F hF => ?_
  have h1 := ae_nexD he hk h41 hC v q (hcl F hF)
  rw [← hl2] at h1
  filter_upwards [ae_of_ae_map hl1 h1] with h h2 hE
  obtain ⟨i, h3, h4⟩ := h2 hE
  refine ⟨i, h3, ?_⟩
  rw [← mvf_shift] at h4
  exact h4

/-- **The lines first meet `c` off the real line**, for all roots of the family (5.2). -/
theorem ae_hitsD [Countable ι] (hk : flowing k) (hC : |c₀ + φ * chi k| < lam k) (v : ℝ) :
    ∀ᵐ h ∂(two c₀ c₀).law, ∀ (i : ι) (p : Pocket), p.ofChord (chd (two c₀ c₀) k v φ h) → p.last < 1 → realPt (e i - v) ∈ p.base →
      Hits (e i - v) (flk p.side 0) (chd (two c₀ c₀) k v φ h) (chd (two c₀ c₀) k (e i) φ h) := by
  have hd := two_valid c₀ c₀
  have hD : IsProbabilityMeasure (two c₀ c₀).law := N42_1Fin.prob_law hk hd
  have hl := legal_two hk.1 hC v
  have hT : ∀ᵐ h ∂(two c₀ c₀).law, Tame (chd (two c₀ c₀) k v φ h) := by
    have h1 := N4_5I.C3a k _ ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal hl) hl
    rw [← N15_6.paired_fst hk.1 hl.1, ← (law_line hk hd v φ).2] at h1
    exact (ae_of_ae_map (law_line hk hd v φ).1 (ae_of_ae_map measurable_fst.aemeasurable h1)).mono fun h hg => N6_3Fin.tame_of_good hg
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [ae_hits hk (N4_1Final.n4_1 k hk.1).1 hd (N5_2.ready_of_legal hl) (h₁ := mvf k v φ) (h₂ := mvf k (e i) φ) (mvf_shift k v (e i) φ)
    (law_line hk hd v φ) (law_line hk hd (e i) φ) hT] with h h1 p hp hl hb
  exact h1 p ⟨hp, Or.inl hl⟩ (Or.inl hl) hb (leg_two hk.1 hC (e i))

/-- **The first contact**, with the free arc before it. -/
theorem first_free (hp : p.ofChord c) {d : Curve} {y : ℝ} {F : Set Sph} (h0 : d.run 0 = pt 0) (hd : d.trace ⊆ closure half) (hy : realPt y ∈ p.base)
    (hn : Nea y F c d) (hh : Hits y (flk p.side 0) c d) :
    ∃ t ∈ unitInterval, ∃ r ∈ Ioo p.first p.last, translate y (d.run t) = c.run r ∧ (∀ s ∈ Icc 0 t, translate y (d.run s) ∈ F) ∧
      ∀ s ∈ Ico 0 t, translate y (d.run s) ∉ c.trace := by
  obtain ⟨t₁, h1, h2⟩ := hn
  obtain ⟨t, h3, h4, h5⟩ := hh
  have hle : t ≤ t₁ := not_lt.1 fun h => h5 _ h h1
  have hr : ∀ t : unitInterval, d.run t = d.rep t := N17_2Chart.run_coe d
  have hct := N5_2.continuous_translate (y : ℂ)
  have hfree : ∀ s ∈ Ico 0 (t:ℝ), translate y (d.run s) ∉ c.trace := fun r hr' => by
    have hrI : r ∈ unitInterval := ⟨hr'.1, hr'.2.le.trans t.2.2⟩
    rw [show d.run r = d.rep ⟨r, hrI⟩ from hr ⟨r, hrI⟩, range_trace]
    exact h5 ⟨r, hrI⟩ hr'.2
  have h6 := hits_bank (D := fun s => translate y (d.run s)) hp (hct.comp (run_c d)).continuousOn
    (by show translate y (d.run 0) ∈ _; rw [h0]; simpa [realPt, translate, atInfinity, pt] using hy)
    (fun s hs => N5_2L.translate_closure (Complex.ofReal_im y) (hd ⟨s, hs, rfl⟩)) t.2 hfree
    (by show translate y (d.run t) ∈ _; rw [hr, range_trace]; exact h3) (by show translate y (d.run t) ∉ _; rw [hr]; exact h4)
  rw [hp.2.2.2.2.2.2.2.1] at h6
  obtain ⟨τ, hτ, hτe⟩ := N5_2.exists_of_mem_openTrace_part c hp.1 hp.2.1 hp.2.2.1 (ends_closure hp).2.2 h6
  refine ⟨t, t.2, τ, hτ, hτe.symm, fun s hs => ?_, hfree⟩
  have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.trans t.2.2⟩
  rw [show d.run s = d.rep ⟨s, hsI⟩ from hr ⟨s, hsI⟩]
  exact h2 ⟨s, hsI⟩ (le_trans (show (⟨s, hsI⟩ : unitInterval) ≤ t from hs.2) hle)

/-- **Both corners of the bounded pockets.** -/
theorem ae_corner [Countable ι] (he : DenseRange e) (hk : flowing k) (hC : |c₀ + φ * chi k| < lam k) (v : ℝ) :
    ∀ᵐ h ∂(two c₀ c₀).law, ∀ p : Pocket, p.ofChord (chd (two c₀ c₀) k v φ h) → p.last < 1 →
      ∀ y₀ : Sph, y₀ = (chd (two c₀ c₀) k v φ h).run p.first ∨ y₀ = (chd (two c₀ c₀) k v φ h).run p.last → ∀ U ∈ 𝓝 y₀,
        ∃ i, realPt (e i - v) ∈ p.base ∧ ∃ t ∈ unitInterval, ∃ r ∈ Ioo p.first p.last,
          translate ((e i - v : ℝ) : ℂ) ((chd (two c₀ c₀) k (e i) φ h).run t) = (chd (two c₀ c₀) k v φ h).run r ∧
          (∀ s ∈ Icc 0 t, translate ((e i - v : ℝ) : ℂ) ((chd (two c₀ c₀) k (e i) φ h).run s) ∈ U) ∧
          ∀ s ∈ Ico 0 t, translate ((e i - v : ℝ) : ℂ) ((chd (two c₀ c₀) k (e i) φ h).run s) ∉ (chd (two c₀ c₀) k v φ h).trace := by
  have hsc : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have hB := TopologicalSpace.isBasis_countableBasis Sph
  have hd := two_valid c₀ c₀
  filter_upwards [ae_nearD he hk hC v ((TopologicalSpace.countable_countableBasis Sph).image closure) (by rintro _ ⟨V, -, rfl⟩; exact isClosed_closure),
    ae_hitsD (e := e) hk hC v, ae_all_iff.2 fun i => ae_facts hk hd (legal_two hk.1 hC (e i))] with h H1 H2 H4
  intro p hp hl y₀ hy₀ U hU
  obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_closure_subset hU
  obtain ⟨a, ha, -, q, hq⟩ := exists_scale hp v one_pos
  have hqb : realPt (q - v) ∈ p.base := by rw [← hq]; exact N5_2Fin.base_atReal hp (sign_mem p.side ha)
  have hF : closure V ∈ 𝓝 y₀ := mem_of_superset ((hB.isOpen hV).mem_nhds hxV) subset_closure
  obtain ⟨i, h1, h2⟩ := H1 q (closure V) ⟨V, hV, rfl⟩ ⟨p, hp, hl, hqb, hy₀.imp (fun h5 => by rw [← h5]; exact hF) fun h5 => by rw [← h5]; exact hF⟩
  have hb := base_cross hp hqb h1
  obtain ⟨⟨hs, h0, hlast, hup⟩, -⟩ := H4 i
  obtain ⟨t, ht, r, hr, hrt, hin, hfree⟩ := first_free hp h0 hup hb h2 (H2 i p hp hl hb)
  exact ⟨i, hb, t, ht, r, hr, hrt, fun s hs => hVU (hin s hs), hfree⟩

end IGBlueprint.Lib.N79_1Fed
