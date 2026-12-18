import IGBlueprint.Lib.N37_3CapPath
import IGBlueprint.Lib.N4_1Ind
import IGBlueprint.S02Field
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N25_2CM
import InteractingSLE.Frozen.Spec.existsUnique_isBoundedHarmonicExtension_forceBoundaryData

/-! The chordal reference law reads the edge from the restricted field.
Only a single launch is needed for this assertion. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

/-! ### The adjacent word is ready -/

theorem sum_fin_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) (i₀ : Fin n) : ∑ i, f i = f i₀ := by
  subst hn
  rw [Fin.sum_univ_one]
  exact congrArg f (Subsingleton.elim _ _)

theorem adjacent_ready {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : (Word.adjacent l r).ready := by
  have hL : ∀ i, (Word.adjacent l r).xL i = 0 := by
    rintro ⟨i, hi⟩
    have : i = 0 := by simp [Word.adjacent] at hi; omega
    subst this
    rfl
  have hR : ∀ i, (Word.adjacent l r).xR i = 0 := by
    rintro ⟨i, hi⟩
    have : i = 0 := by simp [Word.adjacent] at hi; omega
    subst this
    rfl
  refine ⟨⟨fun i j _ => by rw [hL, hL], fun i => (hL i).le, fun i j _ => by rw [hR, hR],
    fun i => (hR i).ge⟩, ?_⟩
  rintro (h | h)
  · rw [Finset.sum_filter, sum_fin_one (n := (Word.adjacent l r).left.length) rfl _
      ⟨0, by simp [Word.adjacent]⟩, if_pos (hL _)] at h
    exact absurd h (not_le.2 hl)
  · rw [Finset.sum_filter, sum_fin_one (n := (Word.adjacent l r).right.length) rfl _
      ⟨0, by simp [Word.adjacent]⟩, if_pos (hR _)] at h
    exact absurd h (not_le.2 hr)

theorem word_ready {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) : d.word.ready :=
  adjacent_ready hd.2.2.2.2.1 hd.2.2.2.2.2.1

/-! ### The IG I coupling (node 2.3) -/

theorem coupled_spec {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    IsCoupledLaw k w (coupled k w) :=
  Classical.epsilon_spec (n2_3.1 k hk w hw).1.exists

theorem mean_spec (k : ℝ) (w : Word) :
    InteractingSLE.IsBoundedHarmonicExtension (w.heights k) w.marks (w.mean k) := by
  obtain ⟨u, hu, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    k w.ρL w.ρR w.xL w.xR
  exact Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (w.heights k)
    w.marks) ⟨u, hu⟩

theorem locInt_mean (k : ℝ) (w : Word) : LocallyIntegrableOn (w.mean k) (points hWin) := by
  have h := (mean_spec k w).1
  exact ContinuousOn.locallyIntegrableOn (fun z hz => (h z hz).1.continuousAt.continuousWithinAt)
    QuantumZipper.isOpen_H.measurableSet

theorem hWin_adm : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H subset_rfl

/-- The law of a Gaussian field with a locally integrable mean is `gffLaw`. -/
theorem map_eq_gffLaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (hG : GFF P h m) :
    P.map h = gffLaw hWin m := by
  obtain ⟨-, hh, hZ⟩ := (N25_2.gff_iff hm).1 hG
  obtain ⟨-, -, hZ'⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hWin_adm hm)
  have e1 := N25_2.map_eq_gffLaw_zero hWin_adm hZ
  have e2 := N25_2.map_eq_gffLaw_zero hWin_adm hZ'
  have hs := N25_2.measurable_sub_fld (W := hWin) (regular hWin m)
  have ha := N25_2.measurable_add_fld (W := hWin) (regular hWin m)
  have e3 : P.map (fun ω => h ω - regular hWin m) =
      (gffLaw hWin m).map (fun T => T - regular hWin m) := by
    rw [e1, ← e2]
    rfl
  calc P.map h = (P.map (fun ω => h ω - regular hWin m)).map (fun T => T + regular hWin m) := by
        rw [Measure.map_map (f := fun ω => h ω - regular hWin m) ha (hs.comp hh)]
        congr 1
        funext ω
        simp
    _ = ((gffLaw hWin m).map (fun T => T - regular hWin m)).map
          (fun T => T + regular hWin m) := by rw [e3]
    _ = gffLaw hWin m := by
        rw [Measure.map_map ha hs]
        have : ((fun T => T + regular hWin m) ∘ fun T => T - regular hWin m) = id := by
          funext T
          simp
        rw [this, Measure.map_id]

theorem coupled_snd {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (coupled k w).map Prod.snd = w.field k := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, ⟨-, hhm, hgff, -⟩, -⟩, -⟩, -, hlaw⟩ := coupled_spec hk hw
  have hG : GFF e.law h (w.mean k) := ⟨hP, hhm, hgff _ (mean_spec k w)⟩
  rw [← hlaw, Measure.map_map measurable_snd (hXm.prodMk hhm)]
  exact map_eq_gffLaw (locInt_mean k w) hG

open PathMeasurable in
/-- Stages whose path is the measurable path, starts at `0` and stays in the closed half-plane. -/
def Good2 : Set (Stage × HField) :=
  {a | a.1 ∈ good ∧ (Curve.ofRaw (raw a.1)).start = pt 0 ∧
    (Curve.ofRaw (raw a.1)).trace ⊆ closure half}

open PathMeasurable in
theorem measurableSet_Good2 : MeasurableSet Good2 := by
  have hm : Measurable fun a : Stage × HField => Curve.ofRaw (raw a.1) :=
    measurable_path'.comp measurable_fst
  refine (measurableSet_good.preimage measurable_fst).inter
    ((hm (N4_3Start.measurableSet_start (pt 0))).inter ?_)
  exact hm (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet

theorem im_nonneg {a : Stage} (h : a.generated) (t : ℝ≥0) : 0 ≤ (a.η t).im := by
  by_cases ht : (t : ℝ≥0∞) ≤ a.life
  · exact h.2.1 t ht
  · push_neg at ht
    rw [h.2.2.1 t ht.le]
    exact h.2.1 _ ENNReal.coe_toNNReal_le_self

open PathMeasurable in
theorem good2_of_generated {a : Stage} (h : a.generated) (g : HField) : (a, g) ∈ Good2 := by
  have hg := good_of_generated h
  refine ⟨hg, ?_, ?_⟩
  · rw [← path_eq_raw hg, N4_3Start.path_start h]
    rfl
  · rw [trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    rw [raw_apply, if_pos hg]
    unfold Stage.fromTime
    split_ifs with hu
    · exact pt_mem_closure_half (im_nonneg h _)
    · unfold Stage.endPoint
      split_ifs with hl
      · exact N17_2Chart.pole_mem
      · exact pt_mem_closure_half (im_nonneg h _)

theorem ae_good2 {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂coupled k w, a ∈ Good2 := by
  obtain ⟨e, X, h, ⟨-, -, hae⟩, hXh, hlaw⟩ := coupled_spec hk hw
  rw [← hlaw]
  refine (ae_map_iff hXh measurableSet_Good2).2 ?_
  filter_upwards [hae] with ω hω
  exact good2_of_generated hω.2 (h ω)

open PathMeasurable in
theorem aemeasurable_pathPair {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    AEMeasurable (fun a : Stage × HField => (a.1.path, a.2)) (coupled k w) := by
  refine ⟨fun a => (Curve.ofRaw (raw a.1), a.2),
    (measurable_path'.comp measurable_fst).prodMk measurable_snd, ?_⟩
  filter_upwards [ae_good2 hk hw] with a ha
  rw [path_eq_raw ha.1]

theorem paired_snd {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (paired k w).map Prod.snd = w.field k := by
  unfold paired
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
    (aemeasurable_pathPair hk hw)]
  exact coupled_snd hk hw

theorem ae_paired_geom {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ x ∂paired k w, x.1.start = pt 0 ∧ x.1.trace ⊆ closure half := by
  have hS : MeasurableSet {x : Curve × HField | x.1.start = pt 0 ∧ x.1.trace ⊆ closure half} :=
    ((N4_3Start.measurableSet_start (pt 0)).preimage measurable_fst).inter
      ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_fst)
  unfold paired
  refine (ae_map_iff (aemeasurable_pathPair hk hw) hS).2 ?_
  filter_upwards [ae_good2 hk hw] with a ha
  show a.1.path.start = pt 0 ∧ a.1.path.trace ⊆ closure half
  rw [PathMeasurable.path_eq_raw ha.1]
  exact ha.2

/-! ### The opening graph for the identity launch -/

theorem exists_atOpening {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) {N : Nest}
    (hN : N.valid) : ∃ G, atOpening N k w G := by
  obtain ⟨G,hGm,hA⟩ := N4_1.agreement_graph_L3 hk hN (idLaunch_valid hN hw)
  refine ⟨G, hGm, ?_⟩
  filter_upwards [hA, ae_paired_geom hk hw.1] with x hx hg
  rw [← localField_id hN k w, hx]
  exact segment_id hN w hg.1 hg.2

/-- **The reference law recovers the cut path from the restricted field.** -/
theorem reference_recovers (d : RootData) {N : Nest} (hN : N.valid) {f}
    (hf : atOpening N d.k d.word f) : Recovers (d.reference N) Prod.snd Prod.fst := by
  refine ⟨measurable_snd.aemeasurable, f, hf.1, ?_⟩
  have hmeas : AEMeasurable (fun x : Curve × HField =>
      (x.1.through N.inner.edge.trace, restrictField N.middle.inside x.2)) (paired d.k d.word) :=
    (MC d.k d.word N hN).prodMk ((measurable_restrict_middle hN).comp measurable_snd).aemeasurable
  unfold RootData.reference
  exact (ae_map_iff (p := fun y : Curve × Fld N.middle.inside => f y.2 = y.1) hmeas
    (measurableSet_eq_fun (hf.1.comp measurable_snd) measurable_fst)).2 hf.2

end IGBlueprint.Lib.N37_3
