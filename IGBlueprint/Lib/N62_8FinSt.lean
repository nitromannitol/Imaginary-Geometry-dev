import IGBlueprint.Lib.N62_8FinStMis
import IGBlueprint.Lib.N62_8FinRdTime
import IGBlueprint.Lib.N62_8FinDetAsm
import IGBlueprint.Lib.N62_4RestartTest
import IGBlueprint.Lib.N15_6

/-!
# Node 62.8: the held stage

`stageStepD`: a Borel set of pairs of a word and a sample, full for every ready word, on which the sample has everything that is
used of the held stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N27_4Fin

variable {k : ℝ} {w : Word} {X : Stage} {g : HField}

/-! ### The hitting facts as a Borel set -/

/-- No visit to the marks of a stretch of constant weight, nor to a stretch of constant weight at least `avoid k`. -/
def MissSet (k : ℝ) : Set (Word × Stage) :=
  {p | ∀ (s : Side) (c d : ℚ), Flat p.1 s c d →
    (∀ i : ℕ, i < (p.1.atSide s).length → |((p.1.atSide s).getD i (0, 0)).1| ∈ Ioo (c : ℝ) d →
      Off p.2 fun z => dist z ((((p.1.atSide s).getD i (0, 0)).1 : ℝ) : ℂ)) ∧
    (avoid k ≤ p.1.cum s ((c + d) / 2 : ℚ) → ∀ c' d' : ℚ, c < c' → c' < d' → d' < d →
      Off p.2 fun z => infDist z (seg s c' d'))}

theorem countable_side : Countable Side :=
  ⟨⟨fun s => match s with | .left => 0 | .right => 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩

theorem measurable_cumAt (s : Side) (r : ℝ) : Measurable fun p : Word × Stage => p.1.cum s r :=
  (N42_1WordReads.measurable_cum s).comp (measurable_const.prodMk measurable_fst)

theorem measurable_len (s : Side) : Measurable fun p : Word × Stage => (p.1.atSide s).length := by
  have hl : Measurable fun p : Word × Stage => (p.1.left.length, p.1.right.length) :=
    N42_1WordReads.measurable_lengths.comp measurable_fst
  cases s with
  | left => exact hl.fst
  | right => exact hl.snd

theorem measurableSet_missSet (k : ℝ) : MeasurableSet (MissSet k) := by
  have := countable_side
  refine measurableSet_setOfPred.2 (Measurable.forall fun s => Measurable.forall fun c => Measurable.forall fun d => ?_)
  refine Measurable.imp ?_ (Measurable.and ?_ ?_)
  · refine Measurable.and measurable_const (Measurable.and measurable_const (Measurable.forall fun r => ?_))
    refine Measurable.imp measurable_const (Measurable.imp measurable_const ?_)
    exact measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_cumAt s r) (measurable_cumAt s _))
  · refine Measurable.forall fun i => ?_
    have hx : Measurable fun p : Word × Stage => ((p.1.atSide s).getD i (0, 0)).1 :=
      ((N42_1WordReads.measurable_getD s i).comp measurable_fst).fst
    refine Measurable.imp (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_len s)))
      (Measurable.imp (measurableSet_setOfPred.1 ((continuous_abs.measurable.comp hx) measurableSet_Ioo)) ?_)
    exact measurableSet_setOfPred.1 (measurableSet_off measurable_snd
      (f := fun (p : Word × Stage) z => dist z ((((p.1.atSide s).getD i (0, 0)).1 : ℝ) : ℂ))
      (measurable_snd.dist (Complex.measurable_ofReal.comp (hx.comp measurable_fst))))
  · refine Measurable.imp (measurableSet_setOfPred.1 (measurableSet_le measurable_const (measurable_cumAt s _))) ?_
    refine Measurable.forall fun c' => Measurable.forall fun d' => Measurable.imp measurable_const
      (Measurable.imp measurable_const (Measurable.imp measurable_const ?_))
    exact measurableSet_setOfPred.1 (measurableSet_off measurable_snd (f := fun (_ : Word × Stage) z => infDist z (seg s c' d'))
      ((continuous_infDist_pt _).measurable.comp measurable_snd))

theorem getD_site {s : Side} {i : ℕ} (hi : i < (w.atSide s).length) :
    ((w.atSide s).getD i (0, 0)).1 ∈ w.sites s := by
  refine ⟨((w.atSide s).getD i (0, 0)).2, ?_⟩
  rw [Prod.mk.eta, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem seg_nonempty (s : Side) {c d : ℚ} (h : c < d) : (seg s c d).Nonempty :=
  (nonempty_Icc.2 (by exact_mod_cast h.le)).image _

theorem ae_missSet (hk : flowing k) (hw : w.ready) : ∀ᵐ a ∂stageLaw k w, (w, a) ∈ MissSet k := by
  have hco := ae_coreSet hk hw
  have := countable_side
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun c => ae_all_iff.2 fun d => ?_
  by_cases hf : Flat w s c d
  swap
  · exact Eventually.of_forall fun a h => absurd h hf
  refine (Eventually.and ?_ ?_).mono fun a h _ => h
  · refine ae_all_iff.2 fun i => ?_
    by_cases hi : i < (w.atSide s).length
    swap
    · exact Eventually.of_forall fun a h => absurd h hi
    by_cases hx : |((w.atSide s).getD i (0, 0)).1| ∈ Ioo (c : ℝ) d
    swap
    · exact Eventually.of_forall fun a _ h => absurd h hx
    rcases le_or_gt (w.cum s ((c + d) / 2 : ℚ)) (-2) with hq | hq
    · filter_upwards [ae_mark_low hk hw hf hq (getD_site hi) hx] with a h _ _ using h
    · filter_upwards [ae_mark_high hk hw hf hq (getD_site hi) hx, hco] with a h h2 _ _
      exact (off_iff (core_facts h2).2.1.cont (continuous_id.dist continuous_const) fun _ => dist_nonneg).2
        fun t _ h0 => h t (dist_eq_zero.1 h0)
  · by_cases hq : avoid k ≤ w.cum s ((c + d) / 2 : ℚ)
    swap
    · exact Eventually.of_forall fun a h => absurd h hq
    refine Eventually.mono ?_ fun a h _ => h
    refine ae_all_iff.2 fun c' => ae_all_iff.2 fun d' => ?_
    by_cases hc : c < c' ∧ c' < d' ∧ d' < d
    swap
    · exact Eventually.of_forall fun a h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
    filter_upwards [ae_seg hk hw hf hq hc.1 hc.2.2, hco] with a h h2 _ _ _
    exact (off_iff (core_facts h2).2.1.cont (continuous_infDist_pt _) fun _ => infDist_nonneg).2
      fun t _ h0 => h t ((isCompact_seg.isClosed.mem_iff_infDist_zero (seg_nonempty s hc.2.1)).2 h0)

/-! ### The hitting facts read off -/

theorem sign_mul_abs {s : Side} {x : ℝ} (hx : x ∈ s.ray) : s.sign * |x| = x ∧ 0 < |x| := by
  have hx' : 0 < s.sign * x := hx
  cases s with
  | left =>
    simp only [Side.sign] at hx' ⊢
    rw [abs_of_neg (by linarith)]; constructor <;> linarith
  | right =>
    simp only [Side.sign] at hx' ⊢
    rw [abs_of_pos (by linarith)]; constructor <;> linarith

/-- Four rational numbers around a point of an open reading. -/
theorem stretch {s : Side} {J : Set ℝ} {q x : ℝ} (h : OpenReading w s J q) (hx : x ∈ J) :
    ∃ c c' d' d : ℚ, Flat w s c d ∧ c < c' ∧ c' < d' ∧ d' < d ∧ |x| ∈ Icc (c' : ℝ) d' ∧
      w.cum s ((c + d) / 2 : ℚ) = q := by
  obtain ⟨hJ, -, hJs, hJq⟩ := h
  obtain ⟨hsx, h0⟩ := sign_mul_abs (hJs hx)
  have hcont : Continuous fun y : ℝ => s.sign * y := continuous_const.mul continuous_id
  have hn : (fun y : ℝ => s.sign * y) ⁻¹' J ∩ Ioi 0 ∈ 𝓝 |x| :=
    inter_mem ((hJ.preimage hcont).mem_nhds (by show s.sign * |x| ∈ J; rwa [hsx])) (Ioi_mem_nhds h0)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hn
  obtain ⟨c, c1, c2⟩ := exists_rat_btwn hab.1
  obtain ⟨c', c3, c4⟩ := exists_rat_btwn c2
  obtain ⟨d, d1, d2⟩ := exists_rat_btwn hab.2
  obtain ⟨d', d3, d4⟩ := exists_rat_btwn d1
  have key : ∀ y ∈ Ioo a b, w.cum s y = q := fun y hy => by
    have h1 := hsub hy
    have h2 := hJq _ h1.1
    have h3 : |s.sign * y| = y := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < y from h1.2)]; cases s <;> simp [Side.sign]
    rwa [h3] at h2
  have hcd : (c : ℝ) < d := c2.trans d1
  have hm : w.cum s ((c + d) / 2 : ℚ) = q := key _ (by push_cast; constructor <;> linarith)
  refine ⟨c, c', d', d, ⟨?_, by exact_mod_cast hcd, fun r h1 h2 => ?_⟩, by exact_mod_cast c3,
    by exact_mod_cast c4.trans d3, by exact_mod_cast d4, ⟨c4.le, d3.le⟩, hm⟩
  · have := (hsub ⟨c1, hcd.trans d2⟩).2
    exact_mod_cast (show (0 : ℝ) < c from this)
  · rw [hm]
    have h1' : (c : ℝ) < r := by exact_mod_cast h1
    have h2' : (r : ℝ) < d := by exact_mod_cast h2
    exact key _ ⟨c1.trans h1', h2'.trans d2⟩

theorem mark_site (hw : w.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hm : x ∈ w.marks) : x ∈ w.sites s := by
  have hx' : 0 < s.sign * x := hx
  rcases hm with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp at hx'
  · have := hw.2.1 i
    cases s with
    | left => exact site_left.2 ⟨i, rfl⟩
    | right => simp only [Side.sign] at hx'; linarith
  · have := hw.2.2.2 i
    cases s with
    | left => simp only [Side.sign] at hx'; linarith
    | right => exact site_right.2 ⟨i, rfl⟩

theorem miss_read (hX : Reg w X) (hM : (w, X) ∈ MissSet k) {s : Side} {J : Set ℝ} {q : ℝ} (h : OpenReading w s J q)
    (hq : avoid k ≤ q) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < X.life) {x : ℝ} (hx : x ∈ J) : X.η t ≠ x := by
  intro he
  obtain ⟨c, c', d', d, hf, h1, h2, h3, h4, h5⟩ := stretch h hx
  have h6 := (hM s c d hf).2 (h5.symm ▸ hq) c' d' h1 h2 h3
  refine (off_iff hX.cont (continuous_infDist_pt _) fun _ => infDist_nonneg).1 h6 t ht ?_
  refine (isCompact_seg.isClosed.mem_iff_infDist_zero (seg_nonempty s h2)).1 ⟨|x|, h4, ?_⟩
  rw [he]; exact congrArg _ (sign_mul_abs (h.2.2.1 hx)).1

theorem mark_read (hX : Reg w X) (hw : w.ordered) (hM : (w, X) ∈ MissSet k) {s : Side} {J : Set ℝ} {q : ℝ}
    (h : OpenReading w s J q) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < X.life) {x : ℝ} (hx : x ∈ J) (hm : x ∈ w.marks) :
    X.η t ≠ x := by
  intro he
  obtain ⟨c, c', d', d, hf, h1, h2, h3, h4, h5⟩ := stretch h hx
  obtain ⟨b, hb⟩ := mark_site hw (h.2.2.1 hx) hm
  obtain ⟨i, hi, hib⟩ := List.mem_iff_getElem.1 hb
  have h7 : ((w.atSide s).getD i (0, 0)).1 = x := by rw [List.getD_eq_getElem _ _ hi, hib]
  have h1' : (c : ℝ) < c' := by exact_mod_cast h1
  have h3' : (d' : ℝ) < d := by exact_mod_cast h3
  have h6 := (hM s c d hf).1 i hi (by rw [h7]; exact ⟨h1'.trans_le h4.1, h4.2.trans_lt h3'⟩)
  rw [h7] at h6
  exact (off_iff hX.cont (continuous_id.dist continuous_const) fun _ => dist_nonneg).1 h6 t ht (dist_eq_zero.2 he)

/-! ### The step -/

theorem moves_of (hX : Reg w X) {S : Set Sample} (hp : (w, (X, g)) ∈ restartCarrier k S) : Moves w X := by
  refine ⟨hX.tr, fun s v t ht => ?_⟩
  obtain ⟨ha, hTest⟩ := hp
  have hg := generated_of_mem ha
  obtain ⟨ht0, htL, j, hj⟩ := N4_6BoundaryFamily.exists_landing_stop_index hg ht
  have he : landingCode (j.1 : ℝ).toNNReal j.2 X = t := (landingCode_eq ha.1.1.2.2 _ _).trans hj
  have hT := hTest j
  rw [he] at hT
  obtain ⟨hb, -⟩ := hT ht0 htL
  refine ⟨futureStage X t, generated_of_mem hb, hb.1.1.1, hb.1.2.1, rfl, fun u _ => ?_⟩
  simp [futureStage, futureDrive, StageLaw.reg_eq ha.1.1.1]

/-- **Step 2.** -/
theorem stageStepD (hk : flowing k) : StageStepD k := by
  intro S hS
  obtain ⟨S₁, hS₁, hR⟩ := exists_read_carrier hk.1
  have hpm : Measurable fun p : Word × (Stage × HField) => (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ⟨{p | (p.1, p.2.1) ∈ CoreSet ∧ (p.1, p.2.1) ∈ MissSet k ∧
      (p.1, (Curve.ofRaw (PathMeasurable.raw p.2.1), p.2.2)) ∈ S₁ ∧
    p ∈ timeCarrier k S₁ ∧ p ∈ restartCarrier k S}, ?_, fun w hw => ?_, ?_⟩
  · refine (hpm measurableSet_coreSet).inter ((hpm (measurableSet_missSet k)).inter (MeasurableSet.inter ?_
      ((measurableSet_timeCarrier k hS₁.1).inter (measurableSet_restartCarrier k hS.1))))
    exact (measurable_fst.prodMk ((PathMeasurable.measurable_path'.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))) hS₁.1
  · have h1 := N15_6.coupled_fst hk.1 hw.1
    have h2 : ∀ᵐ p ∂coupled k w, (w, p.1) ∈ CoreSet ∧ (w, p.1) ∈ MissSet k := by
      refine ae_of_ae_map (f := Prod.fst) (p := fun a => (w, a) ∈ CoreSet ∧ (w, a) ∈ MissSet k)
        measurable_fst.aemeasurable ?_
      rw [h1]
      exact (ae_coreSet hk hw).and (ae_missSet hk hw)
    have h3 : ∀ᵐ p ∂coupled k w, (w, (p.1.path, p.2)) ∈ S₁ :=
      ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hw.1) (hS₁.2.2 w hw)
    filter_upwards [h2, h3, ae_timeCarrier hk.1 hw.1 hS₁.1 hS₁.2.2, ae_restartCarrier hk.1 hw.1 hS.1 hS.2.2]
      with p h2 h3 h4 h5
    refine ⟨h2.1, h2.2, ?_, h4, h5⟩
    rwa [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (core_facts h2.1).2.1.gen)] at h3
  · rintro ⟨w, X, g⟩ ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hw, hX, hs, hl⟩ := core_facts h1
    have hgen := hX.gen
    obtain ⟨τ, A, hrun⟩ := stage_clock hX hl k
    have hrd : ∀ p ∈ S₁, p.1.ready := hS₁.2.1
    have hI : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → r ∈ Ico (0 : ℝ) 1 := fun h => ⟨h.1.le, h.2⟩
    refine ⟨⟨⟨hw, hgen, hs, hl, hX.zero, hX.fr.1, ?_, N4_1.trace_path_subset hgen, fun t ht => ?_, ?_, ?_, hR _ h3, ?_,
      fun s v t ht => restartCarrier_landing h5 ht, ?_⟩, ?_⟩, moves_of hX h5⟩
    · show X.path.run 0 = pt 0
      rw [hrun 0 ⟨le_rfl, one_pos⟩, A.zero, hgen.1.1]
    · rw [hrun t ht]; exact OnePoint.coe_ne_infty _
    · intro a ha b hb hab
      have hab' : X.path.run a = X.path.run b := hab
      rw [hrun a ha, hrun b hb] at hab'
      exact A.mono.injOn ha hb (A.inj (A.lt a ha) (A.lt b hb) (OnePoint.coe_injective hab'))
    · intro s t hs0 hst ht1
      have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs0, hst.trans ht1⟩
      have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨hs0.trans hst.le, ht1⟩
      obtain ⟨u, hu1, hu2, hu3⟩ := stage_leaves hX hrd h4 (A.mono hs' ht' hst) (A.lt t ht')
      obtain ⟨r, hr, rfl⟩ := A.surj u ((ENNReal.coe_lt_coe.2 hu2).trans (A.lt t ht'))
      refine ⟨r, ⟨(A.mono.lt_iff_lt hs' hr).1 hu1, (A.mono.lt_iff_lt hr ht').1 hu2⟩, ?_⟩
      rw [hrun r hr]; exact ⟨_, hu3, rfl⟩
    · intro r hr hrH
      rw [hrun r (hI hr)] at hrH
      obtain ⟨z, hz, hze⟩ := hrH
      exact stage_heights hX hrd hR h4 A hr (OnePoint.coe_injective hze ▸ hz)
    · rintro s J q hJ hq t ht ⟨x, hx, hxe⟩
      rw [hrun t (hI ht)] at hxe
      exact miss_read hX h2 hJ hq (A.lt t (hI ht)) hx (OnePoint.coe_injective hxe).symm
    · intro s J q hJ x hx hm t ht hxe
      rw [hrun t (hI ht)] at hxe
      exact mark_read hX hw.1 h2 hJ (A.lt t (hI ht)) hx hm (OnePoint.coe_injective hxe)

end IGBlueprint.Lib.N62_8Fin
