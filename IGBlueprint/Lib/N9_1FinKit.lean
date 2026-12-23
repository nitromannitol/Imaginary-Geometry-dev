import IGBlueprint.Lib.N6_3FinTrans

/-!
# Node 9.1: the joint end germ of a legal word from its terminal identification, for every variance

The reduction of node 6.3 to the terminal identification of every legal word (`N6_3Init`,
`N6_3Run`, `N6_3Keep`, `N6_3FinTrans`) is stated there for `0 < k < 4`, but its proof uses only
`0 < k`. Node 9.1 needs it at `k = 4`, so the statements that carry the bound are repeated here
with the hypothesis `0 < k` (IG.tex 3534-3541: "Its proof extends to all legal words at four. Keep
the opening and section arguments").

* `init_germ`: the initial germ of a legal word is the adjacent germ;
* `hterm_run`, `hker_run0`: the terminal bridge through the restarted path;
* `ends_of_term`, `ends_of_hid_null`, **`ends_of_hid`**: the joint end germ, in the end from the
  first clause of node 4.1 (`Cmp k`) and the terminal identification of every legal word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.PathMeasurable
  IGBlueprint.Lib.N6_3 IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N6_3Fin

/-- **G2: the initial germ of a legal word is the adjacent germ**, given the seed extension. -/
theorem init_germ_of (k : ℝ) (w : Word) (hk : 0 < k) (hw : w.legal) (hseed : SeedExt k w)
    (T : Set Curve) (hT : Germ stubSeq T) :
    chordal k w T = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
  have hS : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  obtain ⟨e, X, hR, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  have := hE.1
  have hζ : ∀ᵐ ω ∂e.law, (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ :=
    InteractingSLE.Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hw.1 (leftAdm hw)
      (rightAdm hw) hE.2
  have hgood : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0 := by
    filter_upwards [hζ, hE.2.2.2.2.2] with ω h1 hp
    rw [h1] at hp
    exact ⟨h1, continuousOn_univ.1 (by simpa using hp.2.2.2.1), hp.1⟩
  have ha : -2 < w.cum .left 0 := hw.2 .left 0 le_rfl
  have hb : -2 < w.cum .right 0 := hw.2 .right 0 le_rfl
  obtain ⟨nL, nR, xL, xR, ρL, ρR, VL', VR', pL, pR, hord, hpL, hpR, hsL, hsR, hE'⟩ :=
    hseed e.law F _ _ _ B _ hE.2
  have hΦ : ∀ᵐ ω ∂e.law, ((fun t => (X ω).W t) ∈ germA T hT ↔
      adjLaw k (w.cum .left 0) (w.cum .right 0) T = 1) := by
    refine InteractingSLE.CfNoReturn.Germ.ae_of_twoSeed hk hord hpL hpR hE' hζ
      (Φ := fun x => (x ∈ germA T hT ↔ adjLaw k (w.cum .left 0) (w.cum .right 0) T = 1)) ?_ ?_
    · intro x x' _ _ _ _ hxx' hx
      rwa [← germ_local (germA_past hT) hxx']
    · intro Q _ 𝓖 Gw Gl Gr Bh ζG hG
      rw [hsL, hsR] at hG
      exact twoSeed_ae hk ha hb hG hT
  have hm : MeasurableSet {ω | (X ω).W ∈ germA T hT} :=
    (measurable_stageW.comp hXm) (measurableSet_germA hT)
  have hval : e.law {ω | (X ω).W ∈ germA T hT} = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
    rcases adj_germ_zeroOne k _ _ hk ha hb T hT with h0 | h1
    · rw [h0, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hΦ] with ω h hmem
      rw [h0] at h
      exact zero_ne_one (h.1 hmem)
    · rw [h1, ← prob_compl_eq_zero_iff hm, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hΦ] with ω h hmem
      exact hmem (h.2 h1)
  calc chordal k w T = (e.law.map X).map Stage.path T := by
        unfold chordal
        rw [← hlaw.2]
    _ = e.law {ω | (X ω).W ∈ germA T hT} := stage_germ ⟨hXm, ⟨F, B, hE⟩, hae⟩ hgood hT
    _ = _ := hval


/-- **G2: the initial germ of a legal word is the adjacent germ.** -/
theorem init_germ (k : ℝ) (w : Word) (hk : 0 < k) (hw : w.legal)
    (T : Set Curve) (hT : Germ stubSeq T) :
    chordal k w T = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
  have hpL : (seeded w).xL ⟨0, by simp [seeded]⟩ = 0 := rfl
  have hpR : (seeded w).xR ⟨0, by simp [seeded]⟩ = 0 := rfl
  rw [← chordal_more hk hw.1, init_germ_of k (seeded w) hk (legal_more hw)
    (seedExt_of_marks (ordered_more hw.1) hpL hpR) T hT, cum_more, cum_more]


/-- **The joint end germ from the terminal bridge.** -/
theorem ends_of_term (k : ℝ) (w : Word) (hk : 0 < k) (hw : w.legal)
    (hterm : ∀ (N : ℕ) (E : Set (Curve × Curve)), MeasurableSet E →
      (∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) →
      chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
        ∫⁻ c, inChart exchange (adjLaw k (w.total .right) (w.total .left))
          (Prod.mk (stubSeq N c) ⁻¹' E) ∂chordal k w) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_bridges k w hk (fun T hT =>
    ⟨adj_germ_zeroOne k _ _ hk (hw.2 .left 0 le_rfl) (hw.2 .right 0 le_rfl) T hT,
      adj_germ_zeroOne k _ _ hk (total_gt hw .right) (total_gt hw .left) T hT⟩)
    (fun T hT => init_germ k w hk hw T hT) hterm

/-- **The terminal bridge** from a reading of the restarted path, along runs. -/
theorem hterm_run (k : ℝ) (w : Word) (hk : 0 < k) (hw : w.legal) (N : ℕ) {t : ℝ≥0}
    (ht : 0 < t) (hNt : (rad N ^ 2).toNNReal ≤ t)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (Θ : Stage → Curve → Curve)
    (hΘ : Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => Θ p.1 p.2)
    (hpath : RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ Θ a (rpath w t a) ∈ G))
    (hker : RunAe k w fun a => ∀ G, Germ stubSeq G →
      rker hk w t a (Θ a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G)
    (E : Set (Curve × Curve)) (hE : MeasurableSet E)
    (hs : ∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) :
    chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
      ∫⁻ c, termRef k (w.total .right) (w.total .left) (Prod.mk (stubSeq N c) ⁻¹' E)
        ∂chordal k w := by
  set β := termRef k (w.total .right) (w.total .left) with hβ
  have : IsProbabilityMeasure β := isProbabilityMeasure_ref hk
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  have hch : chordal k w = e.law.map fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    chordal_eq_raw hk hw.1 hR
  have hpathω := hpath e X hR hlaw
  have hkerω := hker e X hR hlaw
  obtain ⟨hXm, ⟨F, Bm, hEv⟩, hfg⟩ := hR
  have hY : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [← hlaw] at hlife
  have hlifeω := ae_of_ae_map hXm.aemeasurable hlife
  -- the stub on almost every run
  have hstub : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧
      Curve.ofRaw (PathMeasurable.raw (X ω)) = (X ω).path ∧
      stubSeq N (X ω).path = pstub N (X ω) := by
    filter_upwards [hfg, hEv.2.2.2.2.2, hlifeω] with ω h hp hl
    exact ⟨hl, (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.2)).symm,
      (pstub_eq h.2 hl h.1.1 hp.1 N).symm⟩
  -- the past set
  set D : Set (Stage × Curve) := {p | (pstub N p.1, Θ p.1 p.2) ∈ E} with hDdef
  have h1 : Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => pstub N p.1 := by
    intro S hS
    have e1 : (fun p : Stage × Curve => pstub N p.1) ⁻¹' S = (pstub N ⁻¹' S) ×ˢ univ := by
      ext p
      simp
    rw [e1]
    exact @MeasurableSet.prod Stage Curve (pastσ w t) _ _ _
      (measurable_pstub_past w N hNt hS) MeasurableSet.univ
  have hD : MeasurableSet[(pastσ w t).prod inferInstance] D := (h1.prodMk hΘ) hE
  have hDb : MeasurableSet D := prod_past_le w t D hD
  have hT : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  have hSm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life ∧ (a, rpath w t a) ∈ D} :=
    hT.inter ((measurable_id.prodMk (measurable_rpath w t)) hDb)
  have hmk := markov_past hk hw.1 ht hD
  -- the left side
  have hL : chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
      stageLaw k w {a | (t : ℝ≥0∞) < a.life ∧ (a, rpath w t a) ∈ D} := by
    rw [hch, Measure.map_apply hY (s := {c : Curve | (stubSeq N c, c.rev) ∈ E})
      ((measurable_stubRev N) hE), ← hlaw,
      Measure.map_apply hXm hSm]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hstub, hpathω] with ω h hp
    obtain ⟨hl, hc, hst⟩ := h
    have hmem := hp (Prod.mk (pstub N (X ω)) ⁻¹' E) (hs _)
    simp only [mem_preimage, mem_ofPred_eq, hc, hst, hl, ENNReal.coe_lt_top, true_and, hDdef]
    exact hmem
  -- the right side
  have hβm : Measurable fun y : Curve => β (Prod.mk y ⁻¹' E) := measurable_measure_prodMk_left hE
  have hTae : ∀ᵐ a ∂stageLaw k w, a ∈ {a : Stage | (t : ℝ≥0∞) < a.life} := by
    rw [← hlaw]
    refine (ae_map_iff hXm.aemeasurable hT).2 ?_
    filter_upwards [hlifeω] with ω hl
    show (t : ℝ≥0∞) < (X ω).life
    rw [hl]
    exact ENNReal.coe_lt_top
  rw [hL, hmk, Measure.restrict_eq_self_of_ae_mem hTae]
  have := isFiniteKernel_rker hk w t
  have hκm : Measurable fun a => rker hk w t a (Prod.mk a ⁻¹' D) :=
    Kernel.measurable_kernel_prodMk_left hDb
  have hR1 : ∫⁻ a, rker hk w t a (Prod.mk a ⁻¹' D) ∂(e.law.map X) =
      ∫⁻ a, β (Prod.mk (pstub N a) ⁻¹' E) ∂(e.law.map X) := by
    rw [lintegral_map hκm hXm, lintegral_map (f := fun a => β (Prod.mk (pstub N a) ⁻¹' E))
      (hβm.comp (measurable_pstub N)) hXm]
    refine lintegral_congr_ae ?_
    filter_upwards [hkerω] with ω ha
    exact ha (Prod.mk (pstub N (X ω)) ⁻¹' E) (hs _)
  rw [← hlaw, hR1, lintegral_map (f := fun a => β (Prod.mk (pstub N a) ⁻¹' E))
    (hβm.comp (measurable_pstub N)) hXm, hch,
    lintegral_map (f := fun c => β (Prod.mk (stubSeq N c) ⁻¹' E))
      (hβm.comp (measurable_stub _)) hY]
  refine lintegral_congr_ae ?_
  filter_upwards [hstub] with ω h
  obtain ⟨-, hc, hst⟩ := h
  simp only [hc, hst]


/-- The terminal identification read in a chart keeping the target. -/
theorem chart_ident0 (k : ℝ) (w : Word) (hk : 0 < k) (hw : w.legal) {w' : Word}
    (hw' : w'.legal) (hid : TermIdent k w') (hL : w'.total .left = w.total .left)
    (hR : w'.total .right = w.total .right) {f : SphereMap}
    (hf : KeepsTarget0 k (w.total .right) (w.total .left) f) (G : Set Curve)
    (hG : Germ stubSeq G) :
    chordal k w' ((fun x : Curve => x.rev.map f) ⁻¹' G) =
      termRef k (w.total .right) (w.total .left) G := by
  obtain ⟨hfc, hft⟩ := hf
  have := StageLaw.isProbabilityMeasure_chordal hk hw'.1
  have := isProbabilityMeasure_ref (a := w.total .right) (b := w.total .left) hk
  have h01 := zeroOne_exchange fun T hT =>
    adj_germ_zeroOne k _ _ hk (total_gt hw .right) (total_gt hw .left) T hT
  have hm : Measurable fun x : Curve => x.rev.map f :=
    (N61_1.measurable_cmap hfc).comp N17_2Rev.continuous_rev.measurable
  have : IsProbabilityMeasure ((chordal k w').map fun x : Curve => x.rev.map f) :=
    inferInstance
  have hval : ∀ G, Germ stubSeq G → ((chordal k w').map fun x : Curve => x.rev.map f) G =
      termRef k (w.total .right) (w.total .left) ((fun c : Curve => c.map f) ⁻¹' G) := by
    intro G hG
    have hGf := (hft G hG).1
    rw [Measure.map_apply hm (germ_measurable (measurable_stub _) hG)]
    have e1 : chordal k w' ((fun x : Curve => x.rev.map f) ⁻¹' G) =
        chordal k w' (Curve.rev ⁻¹' (S0 ∩ (fun c : Curve => c.map f) ⁻¹' G)) := by
      refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [ae_finish_legal hk hw'] with c hc
      simp only [mem_preimage, mem_inter_iff, S0, mem_ofPred_eq, start_rev, hc, true_and]
    have e2 : termRef k (w.total .right) (w.total .left) (S0 ∩ (fun c : Curve => c.map f) ⁻¹' G) =
        termRef k (w.total .right) (w.total .left) ((fun c : Curve => c.map f) ⁻¹' G) := by
      refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [ae_start_termRef hk (w.total .right) (w.total .left)] with c hc
      simp only [mem_inter_iff, hc, true_and]
    rw [e1, hid _ hGf, hL, hR, e2]
  have h := eq_of_null h01 (fun G hG h0 => by rw [hval G hG]; exact (hft G hG).2 h0) G hG
  rw [← h, Measure.map_apply hm (germ_measurable (measurable_stub _) hG)]

/-- The terminal germ of the restarted path, along runs. -/
theorem hker_run0 (k : ℝ) (w : Word) (hk : 0 < k) (hw : w.legal) {t : ℝ≥0} (ht : 0 < t)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hlegal : ∀ᵐ a ∂stageLaw k w, (t : ℝ≥0∞) < a.life → (a.reword w t).legal)
    (Θ : Stage → Curve → Curve)
    (hchart : RunAe k w fun a => ∃ f : SphereMap,
      KeepsTarget0 k (w.total .right) (w.total .left) f ∧ ∀ x, Θ a x = x.rev.map f) :
    RunAe k w fun a => ∀ G, Germ stubSeq G →
      rker hk w t a (Θ a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G := by
  refine ((((RunAe.of_ae hlife).and (RunAe.of_ae hlegal)).and hchart).and
    (RunAe.of_ae (ae_rker hk hw.1 ht))).mono ?_
  rintro a ⟨⟨⟨hl, hleg⟩, hch⟩, hr⟩ G hG
  have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  obtain ⟨f, hf, hΘ⟩ := hch
  have e : Θ a = fun x : Curve => x.rev.map f := funext hΘ
  rw [← hr htl, e]
  exact chart_ident0 k w hk hw (hleg htl) (hid _ (hleg htl)) (total_reword a w t .left)
    (total_reword a w t .right) hf G hG

/-- The joint end germ from a reading of the restarted path. -/
theorem ends_of_read_run (k : ℝ) (w : Word) (hk : 0 < k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (Θ : ℝ≥0 → Stage → Curve → Curve)
    (hΘ : ∀ t : ℝ≥0, 0 < t →
      Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => Θ t p.1 p.2)
    (hpath : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ Θ t a (rpath w t a) ∈ G))
    (hchart : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∃ f : SphereMap,
      KeepsTarget0 k (w.total .right) (w.total .left) f ∧ ∀ x, Θ t a x = x.rev.map f) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  have hlife := ae_life_legal hk hw
  refine ends_of_term k w hk hw fun N E hE hs => ?_
  have ht : 0 < (rad N ^ 2).toNNReal := Real.toNNReal_pos.2 (pow_pos (rad_pos N) 2)
  exact hterm_run k w hk hw N ht le_rfl hlife (Θ _) (hΘ _ ht) (hpath _ ht)
    (hker_run0 k w hk hw ht hlife hid (ae_legal_reword hk hw _ hlife) (Θ _)
      (hchart _ ht)) E hE hs


/-- The joint end germ from the terminal identification and the null half of the germ invariance. -/
theorem ends_of_hid_null (k : ℝ) (w : Word) (hk : 0 < k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hnull : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      termRef k (w.total .right) (w.total .left) G = 0 →
        termRef k (w.total .right) (w.total .left)
          ((fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) = 0) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  ends_of_read_run k w hk hw hid regRead (fun _ ht => measurable_regRead w ht)
    (fun _ ht => ((hpath_run hk hw ht).and (regRead_run hk hw ht)).mono fun _ h G hG => by
      rw [h.2]
      exact h.1 G hG)
    (fun t ht => ((((uzChart_cont_run hk hw ht).and (germ_run hk hw ht)).and
      (hnull t ht)).and (regRead_run hk hw ht)).mono fun _ h =>
        ⟨_, ⟨h.1.1.1, fun G hG => ⟨h.1.1.2 G hG, h.1.2 G hG⟩⟩, fun x => by rw [h.2]; rfl⟩)


/-- **The joint end germ of a legal word** from the first clause of node 4.1 and the terminal
identification of every legal word. -/
theorem ends_of_hid {k : ℝ} (h41 : Cmp k) (w : Word) (hk : 0 < k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w') :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  ends_of_hid_null k w hk hw hid fun t ht =>
    ((uzChart_cont_run hk hw ht).and
      (N6_3Arg.hsemi_of_rest hw (N6_3Field.hrest_of hk hw) t ht)).mono fun _ h G hG h0 =>
      null_of_open' h41 hk (total_gt hw .right) (total_gt hw .left) h.1
        (openLaunch_of_seg (segLaunch_of_semi h.2)) G hG h0


end IGBlueprint.Lib.N9_1Fin
