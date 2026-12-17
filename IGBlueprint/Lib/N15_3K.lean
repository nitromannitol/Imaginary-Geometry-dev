import IGBlueprint.Lib.N15_3Ret

/-!
# Lemma 15.3 for every `K > 4`, given the band property

The Lib proof of `n15_3` (`N15_3Ret.n15_3_of_band` and the chain below it) uses `narrow K` only
through `4 < K`. The statements of the `N15_3*` files are fixed. So this file restates the nine
theorems of the chain whose hypothesis is `narrow K`, with the hypothesis `4 < K` and the
proofs unchanged: `assembleK`, `visit_ofK`, `n15_3_ofK`, `n15_3_of_visitK`, `visit_rightK`,
`visit_leftK`, `n15_3_of_singleReturnK`, `n15_3_of_firstReturnK`, `n15_3_of_bandK`. This is the
"one visit and one active access by the proof of Lemma 15.3" of the proof of 19.4 at `K ≥ 8`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_3K

open IGBlueprint IGBlueprint.Lib.N15_3 IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7Contact in
theorem assembleK (K : ℝ) (hK : 4 < K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace) (A : Curve → Sph → Prop)
    (hup : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      -2 < w.cum s |x| → w.cum s |x| ≤ crit K)
    (hvis : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) →
        ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 ∧ A c (realPt x)) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 ∧ A c (realPt x) := by
  intro I hIJ hIo hIc hIm x hx
  have hlow : -2 < w.cum s |x| :=
    lower (by linarith [hK]) hw.1 hc s hIo (hIJ.trans hs) hIm
      (hf.mono fun c h => hIJ.trans h) hx
  have hmem : w.cum s |x| ∈ Ioc (-2) (crit K) := ⟨hlow, hup I hIJ hIo hIc hIm x hx hlow⟩
  exact ⟨hmem, hvis I hIJ hIo hIc hIm x hx hmem⟩

open IGBlueprint IGBlueprint.Lib.N15_3P in
theorem visit_ofK {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {s : Side} {J : Set ℝ} (hs : J ⊆ s.ray)
    (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (h3 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w,
        ∀ U, IsComp (half \ (c.through {realPt x}).trace) U → pole ∈ closure U →
          realPt x ∈ closure U)
    (h4 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) := by
  intro I hIJ hIo hIc hIm x hx hcum
  have hK0 : 0 < K := by linarith [hK]
  have hx0 : x ≠ 0 := ne_zero_of_ray (hs (hIJ hx))
  filter_upwards [h3 I hIJ hIo hIc hIm x hx hcum, h4 I hIJ hIo hIc hIm x hx hcum,
    N15_1.ae_start_ready hK0 hw, ae_poleEnd hK0 hw.1 hc, hc, hf] with c h3c h4c hst hpe hfin hJ
  have hvis : ∃ t ∈ unitInterval, c.run t = realPt x := by
    obtain ⟨t, ht, e⟩ := hJ (hIJ hx)
    exact ⟨t, ht, e⟩
  have hlt := firstTime_lt_one hfin hvis
  refine ⟨h4c, N15_3Acc.soleAt_through hx0 hst hvis (fun t ht => ?_) h3c⟩
  exact hpe t ⟨ht.1, lt_of_le_of_lt ht.2 hlt⟩

open IGBlueprint IGBlueprint.Lib.N15_3P in
theorem n15_3_ofK (K : ℝ) (hK : 4 < K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (h3 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w,
        ∀ U, IsComp (half \ (c.through {realPt x}).trace) U → pole ∈ closure U →
          realPt x ∈ closure U)
    (h4 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) :=
  assembleK K hK w hw hc s J hs hf (fun c z => N15_3Acc.SoleAt (c.through {z}).trace z)
    (fun I hIJ hIo _ hIm x hx _ => N15_3.upper (by linarith [hK]) hw.1 hc s hIo
      (hIJ.trans hs) hIm (hf.mono fun c h => hIJ.trans h) hx)
    (visit_ofK hK hw hc hs hf h3 h4)

open IGBlueprint IGBlueprint.Lib.N15_3P in
theorem n15_3_of_visitK (K : ℝ) (hK : 4 < K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (h4 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) :=
  n15_3_ofK K hK w hw hc s J hs hf
    (fun I hIJ _ _ _ x hx _ => ae_tip' (by linarith [hK]) hw.1 hc
      (ne_zero_of_ray (hs (hIJ hx))) (hf.mono fun c h => h (hIJ hx))) h4

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N15_3Meet IGBlueprint.Lib.N15_3R IGBlueprint.Lib.N15_3H in
theorem visit_rightK {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {x : ℝ} (hx0 : 0 < x)
    (hfree : ∀ i, w.xR i ≠ x) (hcum : w.cum .right x ∈ Ioc (-2) (crit K))
    (hvis : ∀ᵐ c ∂chordal K w, x ∈ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hSR : SingleReturn) :
    ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 := by
  have hK0 : 0 < K := by linarith [hK]
  obtain ⟨n, hn, hlo, hhi⟩ := N15_3.exists_split hw.2.2.1 x
  have hw₂ := N15_3.ordered_insR hw hn hx0.le hlo (fun i h => (hhi i h).le)
  have hch := N15_3.chordal_insR hK0 hw hn hx0.le hlo (fun i h => (hhi i h).le)
  set w₂ := N15_3.insR w n x with hw₂def
  set j0 : Fin w₂.right.length := ⟨n, by rw [← N15_3.len_insR hn]; omega⟩ with hj0def
  have hj0 : w₂.xR j0 = x := N15_3.xR_ins_self hn x
  have hsolo : ∀ j, w₂.xR j = w₂.xR j0 → j = j0 := by
    intro j hj
    rcases N15_3.idx_insR hn x j with h | ⟨i, rfl⟩
    · exact h
    · rw [N15_3.xR_skip hn, hj0] at hj
      exact absurd hj (hfree i)
  have hcum₂ : w₂.cum .right (w₂.xR j0) = w.cum .right x := by
    rw [hj0]
    exact N15_3.cum_insR w hn x .right x
  rw [← hch] at hc hvis ⊢
  obtain ⟨ν, e, X, hR, -, -⟩ := StageLaw.exists_isStageLaw hK0 hw₂
  have hpm : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hR.1
  rw [N6_3.chordal_eq_raw hK0 hw₂ hR] at hc hvis ⊢
  rw [ae_map_iff hpm.aemeasurable N15_3.measurableSet_finish_pole] at hc
  rw [ae_map_iff (p := fun c : Curve => x ∈ c.realTrace) hpm.aemeasurable
    (N15_3.measurableSet_mem_trace' (realPt x))] at hvis
  rw [ae_map_iff hpm.aemeasurable (measurableSet_visits_one _)]
  obtain ⟨F, Bm, hEv⟩ := hR.2.1
  set Q : Word → Prop := fun w' => ∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K) with hQdef
  have hQv : ∀ (a : Stage) (t0 : ℝ≥0), (a.reword w₂ t0).cum .left 0 = 0 →
      (a.reword w₂ t0).cum .right 0 = w₂.cum .right (w₂.xR j0) → Q (a.reword w₂ t0) := by
    intro a t0 hl hr s
    have havoid : (0 : ℝ) < avoid K := by unfold avoid; linarith [hK]
    cases s with
    | left => rw [hl]; exact ⟨by norm_num, havoid⟩
    | right =>
      rw [hr, hcum₂]
      refine ⟨hcum.1, lt_of_le_of_lt hcum.2 ?_⟩
      unfold crit avoid
      linarith
  -- the good set
  have hgood : ∀ᵐ ω ∂e.law, ∃ t0 : ℝ≥0, 0 < t0 ∧ (X ω).η t0 = (x : ℂ) ∧
      (∀ s, s < t0 → (X ω).η s ≠ (x : ℂ)) ∧ meetT w₂ j0 X ω = t0 ∧ Q ((X ω).reword w₂ t0) ∧
      (X ω).generated ∧ (X ω).toDrive.frozen w₂ ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤ := by
    filter_upwards [hR.2.2, hEv.2.2.2.2.2, hc, hvis] with ω hfg hp hfin hv
    obtain ⟨hfr, hg⟩ := hfg
    have hl := N15_3.life_of_finish hg hfin
    obtain ⟨t, ht⟩ := N15_3.time_of_visit hg hl hv
    rw [← hj0] at ht
    obtain ⟨t0, hpos, ht0, hmin, hmeet, hcl, hcr⟩ :=
      meet_facts hw₂ hp hfr hg hl j0 (by rw [hj0]; exact hx0) hsolo ht
    rw [hj0] at ht0 hmin
    exact ⟨t0, hpos, ht0, hmin, hmeet, hQv _ _ hcl hcr, hg, hfr, hp.1, hl⟩
  have hM := ae_rpath_meet hK0 hR j0 Q measurableSet_noReturn
    (fun w' hw' hq => (hband w' hw' hq).mono fun c hc => noReturn_of_times hc) (by
      filter_upwards [hgood] with ω h t0 ht0 _ _
      obtain ⟨t1, -, -, -, hmeet, hq, -⟩ := h
      have : t1 = t0 := by exact_mod_cast hmeet.symm.trans ht0
      rw [← this]
      exact hq)
  filter_upwards [hgood, hM] with ω h hm
  obtain ⟨t0, hpos, ht0, hmin, hmeet, -, hg, hfr, hw0, hl⟩ := h
  have hlt : (t0 : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
  exact hSR w₂ (X ω) hg hfr hw0 hl x t0 hx0 ht0 hmin (hm t0 hmeet hpos hlt)

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N15_3H IGBlueprint.Lib.N15_3S in
theorem visit_leftK {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {x : ℝ} (hx0 : x < 0)
    (hfree : ∀ i, w.xL i ≠ x) (hcum : w.cum .left (-x) ∈ Ioc (-2) (crit K))
    (hvis : ∀ᵐ c ∂chordal K w, x ∈ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hSR : SingleReturn) :
    ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 := by
  have hK0 : 0 < K := by linarith [hK]
  have hsw := N15_3.chordal_swap hK0 hw
  have hinv : ∀ c, cmap iso_mirror (cmap iso_mirror c) = c := cmap_invol iso_mirror mirror_mirror
  have hm := measurable_cmap iso_mirror
  have hc' : ∀ᵐ c ∂chordal K w.swap, c.finish = pole := by
    rw [hsw]
    refine ae_map_invol hm hinv ?_
    filter_upwards [hc] with c h
    rw [N15_3.finish_cmap, h, mirror_pole]
  have hvis' : ∀ᵐ c ∂chordal K w.swap, -x ∈ c.realTrace := by
    rw [hsw]
    refine ae_map_invol hm hinv ?_
    filter_upwards [hvis] with c h
    have h1 : ({x} : Set ℝ) ⊆ c.realTrace := singleton_subset_iff.2 h
    exact N15_3.realTrace_cmap h1 (show - -x ∈ ({x} : Set ℝ) by rw [neg_neg]; rfl)
  have hfree' : ∀ i, w.swap.xR i ≠ -x := fun i h => by
    rw [N15_3.xR_swap, neg_inj] at h
    exact hfree _ h
  have hcum' : w.swap.cum .right (-x) ∈ Ioc (-2) (crit K) := by
    rw [N15_3.cum_swap_right]
    exact hcum
  have h := visit_rightK hK (N15_3.ordered_swap hw) hc' (neg_pos.2 hx0) hfree' hcum' hvis'
    hband hSR
  have hback : chordal K w = (chordal K w.swap).map (cmap iso_mirror) := by
    rw [hsw, Measure.map_map hm hm]
    have e : cmap iso_mirror ∘ cmap iso_mirror = id := funext hinv
    rw [e, Measure.map_id]
  rw [hback]
  refine ae_map_invol hm hinv ?_
  filter_upwards [h] with c hc
  rw [← mirror_realPt x, visits_cmap iso_mirror mirror_injective, hc]

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N15_3H IGBlueprint.Lib.N15_3S in
theorem n15_3_of_singleReturnK (K : ℝ) (hK : 4 < K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hSR : SingleReturn) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) := by
  refine n15_3_of_visitK K hK w hw hc s J hs hf fun I hIJ _ _ hIm x hx hcum => ?_
  have hvis : ∀ᵐ c ∂chordal K w, x ∈ c.realTrace := hf.mono fun c h => h (hIJ hx)
  have hxm : x ∉ w.marks := fun h => Set.disjoint_left.1 hIm hx h
  have hray := hs (hIJ hx)
  cases s with
  | left =>
    have hx0 : x < 0 := by
      simp only [Side.ray, Side.sign, mem_ofPred_eq] at hray
      linarith
    refine visit_leftK hK hw.1 hc hx0 (fun i h => hxm ?_) ?_ hvis hband hSR
    · rw [← h]
      exact Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)
    · rwa [abs_of_neg hx0] at hcum
  | right =>
    have hx0 : 0 < x := by
      simp only [Side.ray, Side.sign, mem_ofPred_eq, one_mul] at hray
      exact hray
    refine visit_rightK hK hw.1 hc hx0 (fun i h => hxm ?_) ?_ hvis hband hSR
    · rw [← h]
      exact Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)
    · rwa [abs_of_pos hx0] at hcum

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N15_3R IGBlueprint.Lib.N15_3H IGBlueprint.Lib.N15_3O in
theorem n15_3_of_firstReturnK (K : ℝ) (hK : 4 < K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hFR : FirstReturn) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) :=
  n15_3_of_singleReturnK K hK w hw hc s J hs hf hband (singleReturn_of hFR)

open IGBlueprint IGBlueprint.Lib.N15_3Ret in
theorem n15_3_of_bandK (K : ℝ) (hK : 4 < K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0}) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) :=
  n15_3_of_firstReturnK K hK w hw hc s J hs hf hband firstReturn

end IGBlueprint.Lib.N15_3K
