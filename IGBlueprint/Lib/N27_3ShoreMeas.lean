import IGBlueprint.Lib.N27_3ShoreDefs
import IGBlueprint.Lib.N14_3C
import IGBlueprint.Lib.N4_6Transfer
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N42_1Translation
import IGBlueprint.Lib.N5_4CapAgreement
import IGBlueprint.Lib.N7_1Curve

/-! Measurability, window and trace facts used to assemble `shoreList` (node 27.3). -/

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_3
open InteractingSLE LocalExt

theorem shore_obs_le (C : Corridor) (h : C.fits hWin) : C.obs ≤ hWin :=
  fun _ hz => (h.2.2.2.2.2.2.1.trans h.2.2.1) hz

theorem measurable_startField (k x θ : ℝ) : Measurable (startField k x θ) := by
  have he : startField k x θ = Exist.flowField x (θ * chi k) :=
    funext fun h => N42_1Translation.pullAdd_translate x (θ * chi k) h
  rw [he]
  exact Exist.measurable_flowField _ _

theorem measurable_recStage_start (k : ℝ) (g : GatePair) : Measurable (recStage k g) :=
  N62_4.measurable_uniformStageGraph.comp
    (measurable_const.prodMk (measurable_startField k g.x g.α))

theorem measurable_shoreKey (k : ℝ) (g : GatePair) (q : ℝ≥0) :
    Measurable fun a : Stage => shoreKey k g a q := by
  obtain ⟨hW, hV, hL, -, -, -⟩ := N4_6.measurable_stage_parts
  refine Measurable.prodMk (Measurable.prodMk measurable_const ?_) ?_
  · refine measurable_pi_iff.2 fun r => ?_
    refine Measurable.prodMk ((N14_3.measurable_reg_at _).comp hW) (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_iff.2 fun i => (N14_3.measurable_reg_at _).comp
        ((measurable_pi_apply _).comp ((measurable_pi_apply Side.left).comp hV))
    · exact measurable_pi_iff.2 fun j => (N14_3.measurable_reg_at _).comp
        ((measurable_pi_apply _).comp ((measurable_pi_apply Side.right).comp hV))
  · refine measurable_to_bool ?_
    have he : (fun a : Stage => decide ((q : ℝ≥0∞) < a.life)) ⁻¹' {true} =
        {a : Stage | (q : ℝ≥0∞) < a.life} := by
      ext a; simp
    rw [he]
    exact measurableSet_lt measurable_const hL

theorem measurable_shoreR (k : ℝ) (g : GatePair) (q : ℝ≥0) : Measurable (shoreR k g q) :=
  (measurableEmbedding_keyEnc k g).measurable.comp
    ((measurable_shoreKey k g q).comp (measurable_recStage_start k g))

variable {k : ℝ} {g : GatePair}

private theorem measurable_keyVals : Measurable (keyVals : ShoreKey k g → _) := by
  have hn : Measurable fun K : ShoreKey k g => ⌈keyTime K⌉₊ :=
    Nat.measurable_ceil.comp (measurable_histTime.comp measurable_fst)
  have he : Measurable fun p : (ℚ≥0 → ℝ × (Fin (recWord k g).left.length → ℝ) ×
      (Fin (recWord k g).right.length → ℝ)) × ℕ => p.1 (p.2 : ℚ≥0) :=
    measurable_from_prod_countable_left fun n => by
      dsimp only
      exact measurable_pi_apply (n : ℚ≥0)
  exact he.comp ((measurable_snd.comp measurable_fst).prodMk hn)

theorem measurable_keyShift : Measurable (keyShift : ShoreKey k g → ℝ) := by
  have hv := measurable_keyVals (k := k) (g := g)
  have h1 : Measurable fun K : ShoreKey k g => (keyVals K).1 := measurable_fst.comp hv
  unfold keyShift
  by_cases h : ∃ j, (recWord k g).xR j = g.y - g.x
  · simp only [dif_pos h]
    exact ((measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp hv))).sub h1
  · simp only [dif_neg h]
    by_cases h' : ∃ i, (recWord k g).xL i = g.y - g.x
    · simp only [dif_pos h']
      exact ((measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp hv))).sub h1
    · simp only [dif_neg h']
      exact measurable_const

theorem measurable_keyAct_joint :
    Measurable fun p : ShoreKey k g × HField => keyAct p.1 p.2 :=
  (measurable_restartField k).comp
    (((measurable_startField k g.x g.α).comp measurable_snd).prodMk
      (measurable_fst.comp measurable_fst))

theorem measurable_keyAct (K : ShoreKey k g) : Measurable (keyAct K) :=
  Measurable.comp (g := restartField k) (f := fun h : HField => (startField k g.x g.α h, K.1))
    (measurable_restartField k) ((measurable_startField k g.x g.α).prodMk measurable_const)

theorem measurable_chartField_joint :
    Measurable fun p : ShoreKey k g × HField => chartField p.1 p.2 := by
  have he : (fun p : ShoreKey k g × HField => chartField p.1 p.2) =
      fun p => Exist.flowField (keyShift p.1) (tilt k g) (keyAct p.1 p.2) :=
    funext fun p => N42_1Translation.pullAdd_translate _ _ _
  rw [he]
  have h2 : Measurable fun p : ShoreKey k g × HField => (keyShift p.1, keyAct p.1 p.2) :=
    (measurable_keyShift.comp measurable_fst).prodMk measurable_keyAct_joint
  exact Measurable.comp (g := fun q : ℝ × HField => Exist.flowField q.1 (tilt k g) q.2)
    (f := fun p : ShoreKey k g × HField => (keyShift p.1, keyAct p.1 p.2))
    (InteractingSLE.Restart.measurable_flowField_uncurry (tilt k g)) h2

theorem measurable_shoreJ (W : Window) (hW : W ≤ hWin) : Measurable (shoreJ k g W) :=
  have h1 : Measurable fun p : BankCode × HField => (keyDec k g p.1, p.2) :=
    ((measurable_keyDec k g).comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun p : BankCode × HField => chartField (keyDec k g p.1) p.2 :=
    Measurable.comp (g := fun q : ShoreKey k g × HField => chartField q.1 q.2)
      (f := fun p : BankCode × HField => (keyDec k g p.1, p.2))
      (measurable_chartField_joint (k := k) (g := g)) h1
  Measurable.comp (g := restrictField (U := hWin) W)
    (f := fun p : BankCode × HField => chartField (keyDec k g p.1) p.2)
    (N25_2.measurable_restrictField hW) h2

theorem measurable_shiftRead (W : Window) (hW : W ≤ hWin) (x c : ℝ) :
    Measurable fun f : HField =>
      restrictField W (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => c) f) := by
  have he : (fun f : HField =>
      restrictField W (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => c) f)) =
      fun f => restrictField W (Exist.flowField x c f) :=
    funext fun f => by rw [N42_1Translation.pullAdd_translate]
  rw [he]
  exact (N25_2.measurable_restrictField hW).comp (Exist.measurable_flowField _ _)

theorem restrictField_eq_of_le {V W : Window} (hVW : V ≤ W) (hW : W ≤ hWin) {f f' : HField}
    (h : restrictField W f = restrictField W f') : restrictField V f = restrictField V f' := by
  rw [← N21_2.restrictField_trans hVW hW f, ← N21_2.restrictField_trans hVW hW f', h]

/-- The segment in a nest of the identity chart is a part of the curve. -/
theorem idSeg_trace_subset {N : Nest} (hN : N.valid) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) : (idSeg N c).trace ⊆ c.trace := by
  have hA : (N4_6.idLaunch Word.bare).valid N := N4_6.idLaunch_valid hN N4_6.ready_bare
  have he := N5_4.segment_map_embed hN hA h0 hc
  have h1 : ((idSeg N c).map (N4_6.idLaunch Word.bare).embed).trace = (idSeg N c).trace := by
    change ((idSeg N c).map id).trace = _
    rw [N7_1C.trace_map _ continuous_id, image_id]
  rw [← h1]
  unfold idSeg
  rw [he]
  refine (N4_1.trace_through_subset c _).trans (image_mono (Icc_subset_Icc le_rfl ?_))
  exact (N4_1.firstTime_mem c _).2

end IGBlueprint.Lib.N27_3
