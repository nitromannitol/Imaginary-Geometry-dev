import IGBlueprint.Lib.N72_0FinNca
import IGBlueprint.Lib.N72_0FinJre
import IGBlueprint.Lib.N72_0FinRot
import IGBlueprint.Lib.N47_2FinLawDis
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N11_1FinCapGau

/-!
# Node 72.0: no cut time for `8 ≤ K` (the law near the start)

`ncc_ae`: for `8 ≤ K` the opened path of a word without marks near the start has almost surely the property `Ncc`. It is read by the function of `one_open`,
and for the word without marks it is a first part of the chord, which has the cuts of 44.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Ncu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_0Fin.Loj
open IGBlueprint.Lib.N40_2Rep (tw turnA ordered_tw killed_tw)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {U : CircleWord} {x R K : ℝ}

theorem bare_cum (s : Side) (r : ℝ) : Word.bare.cum s r = 0 := by
  cases s <;> exact Fin.sum_univ_zero _

theorem bare_rr (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) : N46_3Fin.Rr K .bare :=
  N46_3Fin.rr_of h44 hK ⟨N36_2Fin.bare_legal, fun s r _ => by rw [bare_cum s r]; unfold crit; linarith⟩ fun s r _ => (bare_cum s r).ge

/-- **The common function has the property.** -/
theorem ncc_bare (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) {G : Fld (hCap (2 * R)) → Curve}
    (hG : atOpening (N6_3Nest.semiNest R) K .bare G) : ∀ᵐ f ∂(Word.bare.field K).map (restrictField (hCap (2 * R))), Ncc (G f) := by
  have hK0 : 0 < K := by linarith
  have hb := N1_3.bare_ready
  have Rr := bare_rr h44 hK
  have : StandardBorelSpace (Fld (hCap (2 * R))) := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn _
  have hP : IsProbabilityMeasure (Word.bare.field K) := N11_1FinCap.isProb_field _ _
  have hF := N15_6.fieldGraph_graphPath hK0 hb.1
  have h1 : ∀ᵐ g ∂Word.bare.field K, G (restrictField (hCap (2 * R)) g) = (graphPath K .bare g).through (N6_3Nest.semiCap R).edge.trace := by
    have hm : MeasurableSet {g : HField | G (restrictField (hCap (2 * R)) g) = (graphPath K .bare g).through (N6_3Nest.semiCap R).edge.trace} :=
      measurableSet_eq_fun (hG.1.comp (measurable_rs R)) ((N37_3.measurable_through (N9_8.isClosed_trace _)).comp hF.1)
    rw [← N37_3.paired_snd hK0 hb.1]
    refine (ae_map_iff measurable_snd.aemeasurable hm).2 ?_
    filter_upwards [hG.2, hF.2] with p h1 h2
    show _ = (graphPath K .bare p.2).through _
    rw [h2]; exact h1
  refine N47_2FinLaw.ae_map_of_ae' (measurable_rs R).aemeasurable ?_
  filter_upwards [h1, Rr.cut, Rr.gra] with g h1 h2 h3
  rw [h1, ← h3]
  exact (ncc_of_cut h2).part (N37_3.firstTime_mem _ _)

theorem ncc_ae (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) (h : Fit U x R) (b C : ℝ) : ∀ᵐ y ∂diskK K b C U, Ncc ((op U x R).cut y.1) := by
  have hq : 0 < K := by linarith
  obtain ⟨G, hGm, hG⟩ := one_open hq h.pos
  have hv := h.valid
  have hS := surv_disk hq hv b C
  have hJ := hS.prob
  have rdy : (op U x R).word.ready := by
    obtain ⟨A⟩ := exists_gset (ae_gd hq hv (geo_of_valid hv) hS)
    obtain ⟨y, hy⟩ := A.ae.exists
    obtain ⟨B, hB⟩ := (A.good _ hy).sol
    exact ready_of_solves (geo_of_valid hv) (A.good _ hy).reg hB
  have hg : ∀ᵐ y ∂diskK K b C U, G (lc U x R K b C y.2) = (op U x R).cut y.1 := graph_with hq hv b C (hG _ rdy h.clear h.off)
  have h1 := ncc_bare h44 hK (hG .bare N1_3.bare_ready (clear_bare R) off_bare)
  have h2 := (loc_ac hq h.pos rdy N1_3.bare_ready h.clear (clear_bare R) h.off off_bare).ae_le h1
  have hl : Measurable (lc U x R K b C) := meas_loc hv b C
  have h3 : (diskK K b C U).map (fun y => lc U x R K b C y.2) ≪ ((op U x R).word.field K).map (restrictField (hCap (2 * R))) := by
    have hE : Equivalent ((diskK K b C U).map fun y => ((op U x R).cut y.1, lc U x R K b C y.2)) ((op U x R).reference K) := ((n24_1_of.2 K b C (op U x R) hq hv).1.2).1
    have e1 : ((diskK K b C U).map fun y => ((op U x R).cut y.1, lc U x R K b C y.2)) = (diskK K b C U).map fun y => (G (lc U x R K b C y.2), lc U x R K b C y.2) :=
      Measure.map_congr (hg.mono fun y hy => Prod.ext hy.symm rfl)
    have e2 : ((diskK K b C U).map fun y => ((op U x R).cut y.1, lc U x R K b C y.2)).map Prod.snd = (diskK K b C U).map fun y => lc U x R K b C y.2 := by
      have hm : Measurable fun y : DiskPair => (G (lc U x R K b C y.2), lc U x R K b C y.2) := (hGm.comp (hl.comp measurable_snd)).prodMk (hl.comp measurable_snd)
      rw [e1, Measure.map_map measurable_snd hm]; rfl
    have e3 : ((op U x R).reference K).map Prod.snd = ((op U x R).word.field K).map (restrictField (hCap (2 * R))) := by
      have hTm : Measurable fun y : Curve × HField => (y.1.through (outerCircle R), restrictField (hCap (2 * R)) y.2) :=
        ((N37_3.measurable_through (isClosed_outer R)).comp measurable_fst).prodMk ((measurable_rs R).comp measurable_snd)
      show ((paired K (op U x R).word).map fun y => (y.1.through (outerCircle R), restrictField (hCap (2 * R)) y.2)).map Prod.snd = _
      rw [Measure.map_map measurable_snd hTm, ← N37_3.paired_snd hq rdy.1, Measure.map_map (measurable_rs R) measurable_snd]; rfl
    rw [← e2, ← e3]
    exact hE.1.map measurable_snd
  filter_upwards [hg, ae_of_ae_map (hl.comp measurable_snd).aemeasurable (h3.ae_le h2)] with y h4 h5
  rw [← h4]; exact h5

variable {δ : ℝ≥0}

/-- The property of a piece of the driver. -/
def Gd (δ : ℝ≥0) (c : ℝ) (p : ℚ≥0 → ℝ) : Prop := ∀ r : Radial, AllGen r.W → r ∈ OscS δ c → Pc δ c r = p → Nct δ r.W

/-- Two pieces with the same increments. -/
theorem nct_same {r r' : Radial} {c : ℝ} (hA : AllGen r.W) (hA' : AllGen r'.W) (h : r ∈ OscS δ c) (h' : r' ∈ OscS δ c) (e : Pc δ c r = Pc δ c r')
    (hn : Nct δ r'.W) : Nct δ r.W := by
  have h1 : ∀ u ≤ δ, r.W u - r.W 0 = r'.W u - r'.W 0 := fun u hu => by
    have hcl : IsClosed {v : ℝ≥0 | r.W (min v δ) - r.W 0 = r'.W (min v δ) - r'.W 0} :=
      isClosed_eq ((hA.cont.comp (continuous_id.min continuous_const)).sub continuous_const)
        ((hA'.cont.comp (continuous_id.min continuous_const)).sub continuous_const)
    have h4 := closure_minimal (s := range ((↑) : ℚ≥0 → ℝ≥0)) (by
      rintro _ ⟨v, rfl⟩
      have h5 := congrFun e v
      unfold Pc at h5
      rwa [ite_eq_left h, ite_eq_left h'] at h5) hcl (N24_2Fin.dense_nnrat u)
    have h5 : r.W (min u δ) - r.W 0 = r'.W (min u δ) - r'.W 0 := h4
    rwa [min_eq_left hu] at h5
  have h2 : ∀ u ≤ δ, radialTip r.W u = cis (r.W 0 - r'.W 0) * radialTip r'.W u := fun u hu => by
    rw [← N61_2Fin.tip_rot hA'.cont (hA'.gen0 u)]
    refine N61_2Fin.tip_congr fun s hs => ?_
    have := h1 s (hs.trans hu); linarith
  intro s v hs hsv hv
  obtain ⟨a, ha, b, hb, e⟩ := hn s v hs hsv hv
  exact ⟨a, ha, b, hb, by rw [h2 a (ha.le.trans (hsv.le.trans hv)), h2 b (hb.2.trans hv), e]⟩

/-- For one word. -/
theorem gd_ae (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) (h : Fit U x R) (hx : x ∈ Icc (0 : ℝ) 1) (hδ : (δ : ℝ) < R ^ 2 / 256) (b C : ℝ) :
    ∀ᵐ y ∂diskK K b C U, Gd δ (R / 8) (Pc δ (R / 8) y.1) := by
  have hq : 0 < K := by linarith
  have h1 : (diskK K b C U).map Prod.fst = radial K (b / √K) U := ((N35_2Fin.diskK_spec K b C hq).2 U h.legal.1).1.1
  have h2 := Vis.all_gen (μ := b / √K) hq h.legal
  rw [← h1] at h2
  filter_upwards [ncc_ae h44 hK h b C, reg_ae hq h b C, ae_of_ae_map measurable_fst.aemeasurable h2] with y y1 y2 y3 r hA hr e
  have hy : y.1 ∈ OscS δ (R / 8) := by
    by_contra hn
    have h3 := congrFun e 0
    unfold Pc at h3
    rw [ite_eq_left hr, ite_eq_right hn] at h3
    simp at h3
  have ht := lt_time h hx y2.2 hδ ((osc_iff y3.cont δ _).1 hy)
  exact nct_same hA y3 hr hy e (ncc_tip y2.2 y3 (geo_of_valid h.valid) y1 ht)

/-- The laws of the pieces. -/
theorem pc_law {V : CircleWord} (hq : 0 < K) (h : Fit U x R) (h' : Fit V x R) (hx : x ∈ Icc (0 : ℝ) 1) (hδ : (δ : ℝ) < R ^ 2 / 256) (b C C' : ℝ) :
    (diskK K b C U).map (fun y => Pc δ (R / 8) y.1) ≪ (diskK K b C' V).map (fun y => Pc δ (R / 8) y.1) := by
  obtain ⟨g, hg, h1⟩ := read_piece hq hx hδ b
  have hU : Measurable fun y : DiskPair => lc U x R K b C y.2 := (meas_loc h.valid b C).comp measurable_snd
  have hV : Measurable fun y : DiskPair => lc V x R K b C' y.2 := (meas_loc h'.valid b C').comp measurable_snd
  rw [← Measure.map_congr (h1 U C h), ← Measure.map_congr (h1 V C' h'), ← Function.comp_def (g := fun y : DiskPair => lc U x R K b C y.2),
    ← Function.comp_def (g := fun y : DiskPair => lc V x R K b C' y.2), ← Measure.map_map hg hU, ← Measure.map_map hg hV]
  exact (loc_law hq h h' b C C').map hg

theorem pc_turn (n : ℕ) (c : ℝ) (R : ℝ) (r : Radial) : Pc δ R (turnA n c r) = Pc δ R r := by
  have e3 : ∀ s, (turnA n c r).W s - (turnA n c r).W 0 = r.W s - r.W 0 := fun s => add_sub_add_right_eq_sub (r.W s) (r.W 0) c
  have e4 : turnA n c r ∈ OscS δ R ↔ r ∈ OscS δ R := by unfold OscS; simp only [mem_ofPred_eq, e3]
  funext u; unfold Pc; simp only [e3]
  by_cases h : r ∈ OscS δ R
  · rw [ite_eq_left h, ite_eq_left (e4.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e4.1 h'))]

/-- **One null set for all words.** -/
theorem one_null (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) (hx : x ∈ Icc (0 : ℝ) 1) (hδ : (δ : ℝ) < R ^ 2 / 256) (b : ℝ) :
    ∃ N : Set (ℚ≥0 → ℝ), MeasurableSet N ∧ ((∃ V, Fit V x R) → ∀ p ∉ N, Gd δ (R / 8) p) ∧
      ∀ (U : CircleWord) (C : ℝ), Fit (tw (-U.w) U) x R → ∀ᵐ y ∂diskK K b C U, Pc δ (R / 8) y.1 ∉ N := by
  have hq : 0 < K := by linarith
  have hpm : Measurable fun y : DiskPair => Pc δ (R / 8) y.1 := (meas_Pc _ _).comp measurable_fst
  by_cases hex : ∃ V, Fit V x R
  · obtain ⟨V, hV⟩ := hex
    have hp : IsProbabilityMeasure (diskK K b 0 V) := (surv_disk hq hV.valid b 0).prob
    have h1 : ∀ᵐ p ∂(diskK K b 0 V).map (fun y => Pc δ (R / 8) y.1), Gd δ (R / 8) p :=
      N22_1Fin.ae_map_of_ae' hpm (N24_2Fin.stdAe_pair ((reg_ae hq hV b 0).mono fun y hy => hy.1)) (N24_2Fin.stdAe_std _) (gd_ae h44 hK hV hx hδ b 0)
    set μ := (diskK K b 0 V).map (fun y => Pc δ (R / 8) y.1) with hμ
    have h0 : μ (toMeasurable μ {p | ¬Gd δ (R / 8) p}) = 0 := by rw [measure_toMeasurable]; exact h1
    refine ⟨toMeasurable μ {p | ¬Gd δ (R / 8) p}, measurableSet_toMeasurable _ _, fun _ p hp => by_contra fun h => hp (subset_toMeasurable _ _ h), fun U C hU => ?_⟩
    have ho : U.ordered := ordered_tw.1 hU.legal.1
    have hnk : ¬U.killed := fun h => N24_2Fin.not_killed_of_legal hU.legal (killed_tw.2 h)
    have h2 : ∀ᵐ y ∂diskK K b C (tw (-U.w) U), Pc δ (R / 8) y.1 ∉ toMeasurable μ {p | ¬Gd δ (R / 8) p} := by
      have h3 := pc_law hq hU hV hx hδ b C 0 h0
      rw [Measure.map_apply hpm (measurableSet_toMeasurable _ _)] at h3
      exact measure_eq_zero_iff_ae_notMem.1 h3
    rw [Vis.ker_tw hq ho hnk] at h2
    have hm : Measurable fun y : DiskPair => (turnA U.data.length (-U.w) y.1, rot (- -U.w) (-(-U.w * (1 + U.total / 2) / √K)) y.2) :=
      ((N40_2Rep.measurable_turnA _ _).comp measurable_fst).prodMk ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
    filter_upwards [ae_of_ae_map hm.aemeasurable h2] with y hy
    rwa [pc_turn] at hy
  · refine ⟨∅, MeasurableSet.empty, fun h => absurd h hex, fun U C hU => absurd ⟨_, hU⟩ hex⟩

end IGBlueprint.Lib.N72_0Fin.Ncu
