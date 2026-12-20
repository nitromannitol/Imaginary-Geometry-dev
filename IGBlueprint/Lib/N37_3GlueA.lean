import IGBlueprint.Lib.N37_3GlueM

/-!
# Node 37.3: a measurable glued graph for general `v`

Along an exhaustion, the glued cap graph agrees almost surely with a measurable graph
(`exists_graph_glue`): on a measurable set of full measure the exit times are the measurable first
times `eT` of N37_3ME, and off it the cap graphs are replaced by a constant consistent family.
The measurable graph has the trace clause and the edge clause almost surely; the kernel clause is
not part of this file.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_3Ed

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Kl

section

variable {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {G : HField → Stage} (hGm : Measurable G)
  (hc : ∀ g, AllCont (G g)) (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
  (hloc : ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
    ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.edge (G h) N.inner = f (restrictField N.middle.inside h))
  (E : Exhaust d.I) {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j))
  (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z)

/-- The good fields for the glueSt. -/
def GoodG (G : HField → Stage) (w : ℕ → ℂ → ℝ) (E : Exhaust d.I) (h : HField) : Prop :=
  Consistent (capG (d := d) (v := v) G w h)
    (fun j => exit (capG (d := d) (v := v) G w h j) (E.N j).inner) ∧
  (∃ j, 0 < exit (capG (d := d) (v := v) G w h j) (E.N j).inner) ∧
  ∀ j, N37_3.eT (E.N j).inner.edge.trace (capG (d := d) (v := v) G w h j) =
    ((exit (capG (d := d) (v := v) G w h j) (E.N j).inner : ℝ≥0) : ℝ≥0∞)

include hd hc htr hloc hw hwK in
theorem ae_goodG : ∀ᵐ h ∂gffLaw hWin v, GoodG (d := d) (v := v) G w E h := by
  filter_upwards [ae_goodEx hd hc htr hloc E hw hwK] with h ⟨hcon, htrj, hlj⟩
  refine ⟨hcon, ?_, fun j => ?_⟩
  · obtain ⟨j, hj⟩ := E.dom _ (E.valid 0).1 (inner_flat_subset (E.valid 0) (E.flat 0))
    obtain ⟨t, ht, -⟩ := hits_of_within hd hc htr hloc E hw hwK (htrj j) (hlj j) (E.valid 0).1
      hj.2.2.2
    exact ⟨j, lt_of_le_of_lt bot_le ht⟩
  · set b := capG (d := d) (v := v) G w h j
    have hin := (E.valid j).1
    obtain ⟨-, hmem, -⟩ := exit_spec (htrj j) (hc _).2 hin (inner_flat_subset (E.valid j) (E.flat j))
    obtain ⟨t', htt', ht'L⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hlj j)
    exact N37_3.eT_eq (N37_3.isCompact_trace _).isClosed (ENNReal.coe_lt_coe.1 htt') ht'L
      (hc _).2.continuousOn hmem

include hd hGm hc htr hloc hw hwK in
/-- **A measurable graph equal to the glued cap graph almost surely.** -/
theorem exists_measurable_glueG :
    ∃ G' : HField → Stage, Measurable G' ∧ G' =ᵐ[gffLaw hWin v] glueG d v G w E := by
  set P := gffLaw hWin v
  set M := (toMeasurable P {h | ¬ GoodG (d := d) (v := v) G w E h})ᶜ with hMdef
  have hM : MeasurableSet M := (measurableSet_toMeasurable _ _).compl
  have hMg : ∀ h ∈ M, GoodG (d := d) (v := v) G w E h := fun h hh => by
    by_contra hn
    exact hh (subset_toMeasurable _ _ hn)
  have hMae : ∀ᵐ h ∂P, h ∈ M := by
    rw [ae_iff]
    have e : {a | ¬ a ∈ M} = toMeasurable P {h | ¬ GoodG (d := d) (v := v) G w E h} := by
      ext a; simp [hMdef]
    rw [e, measure_toMeasurable, ← ae_iff]
    exact ae_goodG hd hc htr hloc E hw hwK
  have hshift : ∀ j, Measurable fun h => capG (d := d) (v := v) G w h j := fun j =>
    hGm.comp (N25_2.measurable_sub_fld _)
  set b' : ℕ → HField → Stage := fun j h =>
    if h ∈ M then capG (d := d) (v := v) G w h j else N37_3K0.zStage with hb'
  set τ' : ℕ → HField → ℝ≥0 := fun j h =>
    if h ∈ M then (N37_3.eT (E.N j).inner.edge.trace (capG (d := d) (v := v) G w h j)).toNNReal
    else (j : ℝ≥0) + 1 with hτ'
  have hb'm : ∀ j, Measurable (b' j) := fun j => Measurable.ite hM (hshift j) measurable_const
  have hτ'm : ∀ j, Measurable (τ' j) := fun j => Measurable.ite hM
    (ENNReal.measurable_toNNReal.comp ((N37_3.measurable_eT _).comp (hshift j))) measurable_const
  have hb'c : ∀ j h, AllCont (b' j h) := fun j h => by
    simp only [hb']
    split_ifs
    · exact hc _
    · exact allCont_zStage
  have hon : ∀ h ∈ M, (fun j => b' j h) = capG (d := d) (v := v) G w h ∧
      (fun j => τ' j h) = fun j => exit (capG (d := d) (v := v) G w h j) (E.N j).inner :=
    fun h hh => ⟨funext fun j => by simp only [hb', if_pos hh],
      funext fun j => by simp only [hτ', if_pos hh, (hMg h hh).2.2 j, ENNReal.toNNReal_coe]⟩
  have hcons : ∀ h, Consistent (fun j => b' j h) fun j => τ' j h := fun h => by
    by_cases hh : h ∈ M
    · rw [(hon h hh).1, (hon h hh).2]; exact (hMg h hh).1
    · intro j m _ t _
      simp only [hb', if_neg hh]
      exact ⟨trivial, trivial, fun _ _ => trivial⟩
  have hpos : ∀ h, ∃ j, 0 < τ' j h := fun h => by
    by_cases hh : h ∈ M
    · obtain ⟨j, hj⟩ := (hMg h hh).2.1
      refine ⟨j, ?_⟩
      have := congrFun (hon h hh).2 j
      rw [this]; exact hj
    · exact ⟨0, by simp only [hτ', if_neg hh]; positivity⟩
  refine ⟨fun h => glueSt (fun j => b' j h) fun j => τ' j h,
    measurable_glue hb'm hb'c hτ'm hcons hpos, ?_⟩
  filter_upwards [hMae] with h hh
  show glueSt (fun j => b' j h) (fun j => τ' j h) = glueG d v G w E h
  rw [(hon h hh).1, (hon h hh).2]
  rfl

end

/-- **The graph for general `v` along an exhaustion, without the kernel clause**: a measurable
graph with the trace clause almost surely and, on every nest with outer flat in `I`, its edge equal
almost surely to the opening graph of the restricted field. -/
theorem exists_graph_glue {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) (E : Exhaust d.I) :
    ∃ G' : HField → Stage, Measurable G' ∧ (∀ᵐ h ∂gffLaw hWin v, d.trace (G' h)) ∧
      ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
        ∀ᵐ h ∂gffLaw hWin v, d.edge (G' h) N.inner = f (restrictField N.middle.inside h) := by
  obtain ⟨G, hGm, hc, htr, -, hloc⟩ := exists_graph_u0' hd
  obtain ⟨w, hw, hwK⟩ := exists_cutoffsEx hd E
  obtain ⟨G', hG'm, hG'e⟩ := exists_measurable_glueG hd hGm hc htr hloc E hw hwK
  refine ⟨G', hG'm, ?_, fun N hN hNI => ?_⟩
  · filter_upwards [hG'e, ae_trace_glueG hd hc htr hloc E hw hwK] with h h1 h2
    rw [h1]; exact h2
  · obtain ⟨f, hf, hfe⟩ := ae_edge_glueG hd hc htr hloc E hw hwK hN hNI
    refine ⟨f, hf, ?_⟩
    filter_upwards [hG'e, hfe] with h h1 h2
    rw [h1]; exact h2

end IGBlueprint.Lib.N37_3Ed
