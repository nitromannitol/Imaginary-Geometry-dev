import IGBlueprint.Lib.N6_3Ext

/-!
# Node 6.3: the restart route with hypotheses along runs

The σ-algebra of `Stage` observes `(toDrive, η, decide (Continuous η))`. So `a.generated` is not
an event, and almost sure statements under `stageLaw` cannot be read off from a run that is
generated almost surely. The restart route of `N6_3Fix` uses its pathwise hypotheses (`hpath`,
`hker`, `hchart`) only along the run that realizes `stageLaw`. This file restates them
along runs (`RunAe`), so that facts that hold on generated stages can be used directly.

* `RunAe`: almost surely along every run whose law is `stageLaw k w`; `RunAe.of_ae`,
  `RunAe.mono`, `RunAe.and`.
* `hterm_run`, `hker_run`, `n6_3_of_read_run`: `hterm_of_restart`, `hker_of_ident` and
  `n6_3_of_read` with run hypotheses.
* `uzRead`: the reading of the restarted path in the explicit unzipping chart
  `N6_3Inv.uzChart` of the driver. `uzChart_cont_run`: along runs the chart is continuous.
* `n6_3_of_uz`: the node from `hid`, the joint measurability of `uzRead` with the past, and the
  terminal germ (`hpath`) and germ invariance (`hgerm`) of the explicit chart along runs.
* `hext_run`: the hypothesis `hext` of `n6_3_of_fold` along runs.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.StageMarkov

/-! ### Almost surely along runs -/

/-- `P` holds almost surely along every run whose law is the stage law. -/
def RunAe (k : ℝ) (w : Word) (P : Stage → Prop) : Prop :=
  ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X → e.law.map X = stageLaw k w →
    ∀ᵐ ω ∂e.law, P (X ω)

theorem RunAe.of_ae {k : ℝ} {w : Word} {P : Stage → Prop} (h : ∀ᵐ a ∂stageLaw k w, P a) :
    RunAe k w P := fun e X hR hlaw => by
  rw [← hlaw] at h
  exact ae_of_ae_map hR.1.aemeasurable h

theorem RunAe.of_runs {k : ℝ} {w : Word} {P : Stage → Prop}
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X → ∀ᵐ ω ∂e.law, P (X ω)) :
    RunAe k w P := fun e X hR _ => h e X hR

theorem RunAe.mono {k : ℝ} {w : Word} {P Q : Stage → Prop} (h : RunAe k w P)
    (hPQ : ∀ a, P a → Q a) : RunAe k w Q := fun e X hR hlaw =>
  (h e X hR hlaw).mono fun _ hω => hPQ _ hω

theorem RunAe.and {k : ℝ} {w : Word} {P Q : Stage → Prop} (hP : RunAe k w P)
    (hQ : RunAe k w Q) : RunAe k w fun a => P a ∧ Q a := fun e X hR hlaw =>
  (hP e X hR hlaw).and (hQ e X hR hlaw)

/-! ### The terminal bridge with run hypotheses -/

/-- `hterm_of_restart` with `hpath` and `hker` along runs. -/
theorem hterm_run (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) (N : ℕ) {t : ℝ≥0}
    (ht : 0 < t) (hNt : (rad N ^ 2).toNNReal ≤ t)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (Θ : Stage → Curve → Curve)
    (hΘ : Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => Θ p.1 p.2)
    (hpath : RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ Θ a (rpath w t a) ∈ G))
    (hker : RunAe k w fun a => ∀ G, Germ stubSeq G →
      rker hk.1 w t a (Θ a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G)
    (E : Set (Curve × Curve)) (hE : MeasurableSet E)
    (hs : ∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) :
    chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
      ∫⁻ c, termRef k (w.total .right) (w.total .left) (Prod.mk (stubSeq N c) ⁻¹' E)
        ∂chordal k w := by
  set β := termRef k (w.total .right) (w.total .left) with hβ
  haveI : IsProbabilityMeasure β := isProbabilityMeasure_ref hk.1
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  have hch : chordal k w = e.law.map fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    chordal_eq_raw hk.1 hw.1 hR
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
  have hmk := markov_past hk.1 hw.1 ht hD
  -- the left side
  have hL : chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
      stageLaw k w {a | (t : ℝ≥0∞) < a.life ∧ (a, rpath w t a) ∈ D} := by
    rw [hch, Measure.map_apply hY (s := {c : Curve | (stubSeq N c, c.rev) ∈ E})
      ((measurable_stubRev N) hE), ← hlaw,
      Measure.map_apply hXm hSm]
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [hstub, hpathω] with ω h hp
    obtain ⟨hl, hc, hst⟩ := h
    have hmem := hp (Prod.mk (pstub N (X ω)) ⁻¹' E) (hs _)
    simp only [mem_preimage, mem_setOf_eq, hc, hst, hl, ENNReal.coe_lt_top, true_and, hDdef]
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
  haveI := isFiniteKernel_rker hk.1 w t
  have hκm : Measurable fun a => rker hk.1 w t a (Prod.mk a ⁻¹' D) :=
    Kernel.measurable_kernel_prodMk_left hDb
  have hR1 : ∫⁻ a, rker hk.1 w t a (Prod.mk a ⁻¹' D) ∂(e.law.map X) =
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
  simp only [Function.comp_apply, hc, hst]

/-- `hker_of_ident` with the chart along runs. -/
theorem hker_run (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) {t : ℝ≥0} (ht : 0 < t)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hlegal : ∀ᵐ a ∂stageLaw k w, (t : ℝ≥0∞) < a.life → (a.reword w t).legal)
    (Θ : Stage → Curve → Curve)
    (hchart : RunAe k w fun a => ∃ f : SphereMap,
      KeepsTarget k (w.total .right) (w.total .left) f ∧ ∀ x, Θ a x = x.rev.map f) :
    RunAe k w fun a => ∀ G, Germ stubSeq G →
      rker hk.1 w t a (Θ a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G := by
  refine ((((RunAe.of_ae hlife).and (RunAe.of_ae hlegal)).and hchart).and
    (RunAe.of_ae (ae_rker hk.1 hw.1 ht))).mono ?_
  rintro a ⟨⟨⟨hl, hleg⟩, hch⟩, hr⟩ G hG
  have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  obtain ⟨f, hf, hΘ⟩ := hch
  have e : Θ a = fun x : Curve => x.rev.map f := funext hΘ
  rw [← hr htl, e]
  exact chart_ident k w hk hw (hleg htl) (hid _ (hleg htl)) (total_reword a w t .left)
    (total_reword a w t .right) hf G hG

/-- **Node 6.3 from a reading of the restarted path**, with the reading's germ and chart along
runs. -/
theorem n6_3_of_read_run (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (Θ : ℝ≥0 → Stage → Curve → Curve)
    (hΘ : ∀ t : ℝ≥0, 0 < t →
      Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => Θ t p.1 p.2)
    (hpath : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ Θ t a (rpath w t a) ∈ G))
    (hchart : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∃ f : SphereMap,
      KeepsTarget k (w.total .right) (w.total .left) f ∧ ∀ x, Θ t a x = x.rev.map f) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  have hlife := ae_life_legal hk.1 hw
  refine n6_3_of_term k w hk hw fun N E hE hs => ?_
  have ht : 0 < (rad N ^ 2).toNNReal := Real.toNNReal_pos.2 (pow_pos (rad_pos N) 2)
  exact hterm_run k w hk hw N ht le_rfl hlife (Θ _) (hΘ _ ht) (hpath _ ht)
    (hker_run k w hk hw ht hlife hid (ae_legal_reword hk.1 hw _ hlife) (Θ _)
      (hchart _ ht)) E hE hs

/-! ### The explicit reading -/

/-- The reading of a restarted path at time `t`: reversed, in the explicit unzipping chart. -/
def uzRead (t : ℝ≥0) (a : Stage) (x : Curve) : Curve :=
  x.rev.map (N6_3Inv.uzChart a.toDrive.realDriver t)

/-- Along a run of infinite lifetime the explicit unzipping chart is continuous. -/
theorem uzChart_cont_run {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.legal) {t : ℝ≥0} (ht : 0 < t) :
    RunAe k w fun a => Continuous (N6_3Inv.uzChart a.toDrive.realDriver t) := by
  intro e X hR hlaw
  have hl := ae_of_ae_map hR.1.aemeasurable (hlaw ▸ ae_life_legal hk hw)
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae, hl] with ω hp hfg hl
  have hγ : InteractingSLE.IsGeneratingTrace (X ω).W ⊤ (X ω).η := by
    have h := hfg.2.1
    rwa [hl] at h
  have hcW : Continuous (X ω).toDrive.realDriver := hfg.1.1.comp continuous_real_toNNReal
  have hW0 : (X ω).toDrive.realDriver 0 = 0 := by
    show (X ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact hp.1
  exact N6_3Inv.continuous_uzChart (InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ) hcW
    hW0 (NNReal.coe_pos.2 ht)

/-- **Node 6.3 in the explicit unzipping chart.** What remains is the target identification
`hid`, the joint measurability of the explicit reading with the past, the terminal germ of the
reversed chord through the reading (`hpath`), and the germ invariance of the explicit chart
(`hgerm`). The last two are needed only along runs. -/
theorem n6_3_of_uz (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hΘ : ∀ t : ℝ≥0, 0 < t →
      Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => uzRead t p.1 p.2)
    (hpath : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ uzRead t a (rpath w t a) ∈ G))
    (hgerm : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      Germ stubSeq ((fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) ∧
      (termRef k (w.total .right) (w.total .left) G = 0 →
        termRef k (w.total .right) (w.total .left)
          ((fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) = 0)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_read_run k w hk hw hid uzRead hΘ hpath fun t ht =>
    ((uzChart_cont_run hk.1 hw ht).and (hgerm t ht)).mono fun _ h => ⟨_, ⟨h.1, h.2⟩, fun _ => rfl⟩

/-- `hext` of `n6_3_of_fold`, along runs. -/
theorem hext_run {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.legal) {t : ℝ≥0} (ht : 0 < t) :
    RunAe k w fun a => ∃ f : SphereMap,
      ContinuousOn f (closure half) ∧ ∀ z ∈ IGBlueprint.H, f (pt z) = pt (a.unzip t z) := by
  intro e X hR hlaw
  filter_upwards [ae_of_ae_map hR.1.aemeasurable (hlaw ▸ ae_life_legal hk hw),
    ext_unzip_runs hR ht] with ω hl h
  exact h hl

/-- Along runs the folded zipping reading is the explicit reading. -/
theorem foldRead_run {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.legal) {t : ℝ≥0} (ht : 0 < t) :
    RunAe k w fun a => foldRead t a = uzRead t a := by
  intro e X hR hlaw
  have hl := ae_of_ae_map hR.1.aemeasurable (hlaw ▸ ae_life_legal hk hw)
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae, hl] with ω hp hfg hl
  exact funext (foldRead_eq_uz hfg.1.1 hp.1 hfg.2 hl ht)

end IGBlueprint.Lib.N6_3
