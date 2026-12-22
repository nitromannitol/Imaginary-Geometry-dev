import IGBlueprint.Lib.N54_1FinDefs
import IGBlueprint.Lib.N5_3Closed
import IGBlueprint.Lib.N27_4FinPairing
import IGBlueprint.Lib.N27_4FinPmap
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N5_3FinSide
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N14_1OpeningMatch

/-!
# Node 54.1: a third line on the outer side

`exists_third`: beside a line with one weight there is a second one at height distance `b`, whose path in the pocket of
the first is independent of the first and has the law of the added chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N7_3Fin

/-- The word of the added chord. -/
def addedWord (k b : ℝ) (e : Side) : Word :=
  .adjacent (e.select (-(b / lam k)) (b / lam k - 2)) (e.select (b / lam k - 2) (-(b / lam k)))

theorem added_eq (k b : ℝ) (e : Side) : added k b e = chordal k (addedWord k b e) := rfl

/-- The word of the third line. -/
def thirdWord (k b m : ℝ) (e : Side) : Word :=
  .adjacent (e.select (-(b / lam k)) (m + b / lam k)) (e.select (m + b / lam k) (-(b / lam k)))

theorem added_cum (k b : ℝ) (e : Side) {r : ℝ} (hr : 0 ≤ r) :
    (addedWord k b e).cum e r = -(b / lam k) ∧ (addedWord k b e).cum e.opp r = b / lam k - 2 := by
  constructor <;> rw [addedWord, N3_2.cum_adjacent_side _ _ _ hr] <;> cases e <;> rfl

theorem third_cum (k b m : ℝ) (e : Side) {r : ℝ} (hr : 0 ≤ r) :
    (thirdWord k b m e).cum e r = -(b / lam k) ∧ (thirdWord k b m e).cum e.opp r = m + b / lam k := by
  constructor <;> rw [thirdWord, N3_2.cum_adjacent_side _ _ _ hr] <;> cases e <;> rfl

theorem added_legal {k b : ℝ} (hk : flowing k) (hb : 0 < b) (hu : b / lam k < 2) (e : Side) : (addedWord k b e).legal := by
  have h0 : 0 < b / lam k := div_pos hb (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1))
  cases e
  · exact N7_1.legal_adj (show -2 < -(b / lam k) by linarith) (show -2 < b / lam k - 2 by linarith)
  · exact N7_1.legal_adj (show -2 < b / lam k - 2 by linarith) (show -2 < -(b / lam k) by linarith)

theorem third_legal {k b m : ℝ} (hk : flowing k) (hb : 0 < b) (hu : b / lam k < 2) (hm : -2 < m) (e : Side) :
    (thirdWord k b m e).legal := by
  have h0 : 0 < b / lam k := div_pos hb (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1))
  cases e
  · exact N7_1.legal_adj (show -2 < -(b / lam k) by linarith) (show -2 < m + b / lam k by linarith)
  · exact N7_1.legal_adj (show -2 < m + b / lam k by linarith) (show -2 < -(b / lam k) by linarith)

/-- A flat reading is the word of the added chord. -/
theorem read_two {k b : ℝ} (hk : flowing k) (hb : 0 < b) (hu : b / lam k < 2) {p : Pocket} {w v : Word}
    (hw : ∀ r, 0 ≤ r → w.cum p.side r = -(b / lam k)) (hv : p.readsWord w v (b / lam k - 2)) :
    paired k v = paired k (addedWord k b p.side) := by
  have hc : ∀ s r, 0 ≤ r → v.cum s r = (addedWord k b p.side).cum s r := by
    intro s r hr
    rcases N6_5Fin.side_or s p.side with rfl | rfl
    · refine N6_5Fin.cum_eq_of_pos (fun r hr => ?_) hr
      have h1 : p.side.sign * r ∈ p.side.ray := by
        show 0 < p.side.sign * (p.side.sign * r)
        cases p.side <;> simpa [Side.sign] using hr
      have h2 := hv.2.2 _ h1
      rw [side_abs, abs_of_pos hr] at h2
      rw [h2, Pocket.read, hw _ (abs_nonneg _), (added_cum k b p.side hr.le).1]
    · rw [hv.2.1 r hr, (added_cum k b p.side hr).2]
  have hl := added_legal hk hb hu p.side
  exact paired_eq_of_cum ⟨hk.1, hk.2.le⟩ ⟨hv.1, fun s r hr => (hc s r hr).symm ▸ hl.2 s r hr⟩ hl hc

/-- **The third line in the pocket of the first is independent of the first.** -/
theorem pocket_two {k b : ℝ} (hk : flowing k) (hb : 0 < b) (hu : b / lam k < 2) {e : Side} {w : Word}
    (hw : ∀ r, 0 ≤ r → w.cum e r = -(b / lam k)) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Ω → Curve} {F : Ω → HField} (hC : Conditional P A (fun ω => (B ω, F ω)) (ReadsSecond k e w (b / lam k - 2)))
    (hA : ∀ᵐ ω ∂P, A ω ∈ Clear e) (hB : ∀ᵐ ω ∂P, Good (B ω)) :
    AEMeasurable (fun ω => markPath e (A ω, B ω)) P ∧
      P.map (fun ω => (A ω, markPath e (A ω, B ω))) = (P.map A).prod (added k b e) ∧
      ∀ᵐ ω ∂P, Pasted (A ω) (B ω) e := by
  obtain ⟨K, hG, hR⟩ := hC
  have hAm : AEMeasurable A P := hG.1
  have hBF : AEMeasurable (fun ω => (B ω, F ω)) P := hG.2.1
  have hBm : AEMeasurable B P := measurable_fst.comp_aemeasurable hBF
  let T : Curve × (Curve × HField) → Curve := fun x => markPath e (x.1, x.2.1)
  have hT : Measurable T :=
    (measurable_obsBranch e 1).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hTm : AEMeasurable (fun ω => T (A ω, (B ω, F ω))) P := hT.comp_aemeasurable (hAm.prodMk hBF)
  have hR' := ae_of_ae_map hAm hR
  have hBK : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (A ω), Good y.1 :=
    N8_1Fin.given_ae hG (p := fun x => Good x.2.1) hB
  have hpr : IsProbabilityMeasure (added k b e) := by
    rw [added_eq, ← N15_6.paired_fst hk.1 (added_legal hk hb hu e).1]
    have := N4_5K.isProb_paired ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal (added_legal hk hb hu e))
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
  have hfib : ∀ᵐ ω ∂P, (K (A ω)).map (fun y => T (A ω, y)) = added k b e := by
    filter_upwards [hR', hBK, hA] with ω h1 h2 h3
    obtain ⟨p, hp, hs, -, hF⟩ := clear_pocket h3
    obtain ⟨v, hv, hP⟩ := h1.1.2.2.1 p hp hs
    have hp1 : AEMeasurable (Prod.fst : Curve × HField → Curve) (K (A ω)) := measurable_fst.aemeasurable
    have h4 : ∀ᵐ y ∂K (A ω), Pasted (A ω) y.1 e := ae_of_ae_map hp1 h1.1.2.1
    have h5 : ∀ᵐ y ∂K (A ω), T (A ω, y) = p.branch y.1 := by
      filter_upwards [h2, h4] with y a1 a2
      exact markPath_eq a1 hp hs hF a2
    have h6 := hP.2
    rw [AEMeasurable.map_map_of_aemeasurable hP.1 hp1] at h6
    subst hs
    have h7 := read_two hk hb hu hw hv
    rw [Measure.map_congr h5, show (fun y : Curve × HField => p.branch y.1) = p.branch ∘ Prod.fst from rfl, h6, added_eq,
      ← N15_6.paired_fst hk.1 hv.1, h7, N15_6.paired_fst hk.1 (added_legal hk hb hu p.side).1]
  refine ⟨hTm, ?_, ?_⟩
  · refine Measure.ext fun S hS => ?_
    let U : Curve × (Curve × HField) → Curve × Curve := fun x => (x.1, T x)
    have hU : Measurable U := measurable_fst.prodMk hT
    have hUm : AEMeasurable (fun ω => U (A ω, (B ω, F ω))) P := hU.comp_aemeasurable (hAm.prodMk hBF)
    show P.map (fun ω => U (A ω, (B ω, F ω))) S = _
    rw [Measure.map_apply_of_aemeasurable hUm hS, Measure.prod_apply hS,
      lintegral_map' (measurable_measure_prodMk_left hS).aemeasurable hAm]
    have h7 := (N8_1Fin.given_lint hG (Λ := (U ⁻¹' S).indicator 1)
      ((measurable_one.indicator (hU hS)).comp_aemeasurable (hAm.prodMk hBF))).2.2
    have h8 : ∫⁻ ω, (U ⁻¹' S).indicator 1 (A ω, (B ω, F ω)) ∂P = P ((fun ω => U (A ω, (B ω, F ω))) ⁻¹' S) := by
      have hn : NullMeasurableSet ((fun ω => U (A ω, (B ω, F ω))) ⁻¹' S) P := hUm.nullMeasurableSet_preimage hS
      rw [← lintegral_indicator_one₀ hn]
      rfl
    rw [← h8, ← h7]
    refine lintegral_congr_ae (hfib.mono fun ω h => ?_)
    have hTA : Measurable fun y => T (A ω, y) := hT.comp measurable_prodMk_left
    have hSA : MeasurableSet (Prod.mk (A ω) ⁻¹' S) := measurable_prodMk_left hS
    show ∫⁻ y, (U ⁻¹' S).indicator 1 (A ω, y) ∂K (A ω) = added k b e (Prod.mk (A ω) ⁻¹' S)
    rw [← h, Measure.map_apply hTA hSA, ← lintegral_indicator_one (hTA hSA)]
    rfl
  · have hP1 : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (A ω), Pasted (A ω) y.1 e := by
      filter_upwards [hR'] with ω h1
      exact ae_of_ae_map measurable_fst.aemeasurable h1.1.2.1
    have hRd : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (A ω), (A ω, y.1) ∈ Reads e := by
      filter_upwards [hP1, hA] with ω a1 a2
      filter_upwards [a1] with y hy using reads_of_pasted a2.1 a2.2 hy
    let N : Set (Curve × (Curve × HField)) := {x | (x.1, x.2.1) ∉ Reads e}
    have hN : MeasurableSet N :=
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (measurableSet_reads e)).compl
    have h7 := (N8_1Fin.given_lint hG (Λ := N.indicator 1)
      ((measurable_one.indicator hN).comp_aemeasurable (hAm.prodMk hBF))).2.2
    have h9 : ∫⁻ ω, ∫⁻ y, N.indicator 1 (A ω, y) ∂K (A ω) ∂P = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
      filter_upwards [hRd] with ω h
      rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
      filter_upwards [h] with y hy
      exact indicator_of_notMem (fun hh : (A ω, y) ∈ N => hh hy) _
    rw [h9] at h7
    have h10 := (lintegral_eq_zero_iff' ((measurable_one.indicator hN).comp_aemeasurable
      (hAm.prodMk hBF))).1 h7.symm
    filter_upwards [h10] with ω h
    have : (A ω, (B ω, F ω)) ∉ N := fun hh => by
      have h' : N.indicator (1 : Curve × (Curve × HField) → ℝ≥0∞) (A ω, (B ω, F ω)) = 0 := h
      rw [indicator_of_mem hh] at h'
      exact one_ne_zero h'
    exact pasted_of_reads (not_not.1 this)

theorem one_height (k : ℝ) {m : ℝ} (hm : -2 < m) (e : Side) {x : ℝ} (hx : x ∉ (Word.one e.opp 0 m).marks) :
    (Word.one e.opp 0 m).heights k x = if x < 0 then -lam k * (1 + e.select 0 m) else lam k * (1 + e.select m 0) := by
  rw [N14_1.heights_of_unmarked_cum (one_legal hm).1 k hx]
  cases e
  · rw [show (Word.one Side.left.opp 0 m).cum .left |x| = 0 from one_cum_opp (s := .right),
      show (Word.one Side.left.opp 0 m).cum .right |x| = m from one_cum_self (s := .right) (abs_nonneg x)]
    rfl
  · rw [show (Word.one Side.right.opp 0 m).cum .left |x| = m from one_cum_self (s := .left) (abs_nonneg x),
      show (Word.one Side.right.opp 0 m).cum .right |x| = 0 from one_cum_opp (s := .left)]
    rfl

theorem third_height (k b m : ℝ) (e : Side) {x : ℝ} (hx : x ∉ (thirdWord k b m e).marks) :
    (thirdWord k b m e).heights k x = if x < 0 then -lam k * (1 + e.select (-(b / lam k)) (m + b / lam k))
      else lam k * (1 + e.select (m + b / lam k) (-(b / lam k))) := by
  rw [N14_1.heights_of_unmarked_cum (w := thirdWord k b m e) (N3_2.ordered_adj _ _) k hx]
  cases e
  · rw [(third_cum k b m .left (abs_nonneg x)).1, show (thirdWord k b m .left).cum .right |x| = _ from
      (third_cum k b m .left (abs_nonneg x)).2]
    rfl
  · rw [(third_cum k b m .right (abs_nonneg x)).1, show (thirdWord k b m .right).cum .left |x| = _ from
      (third_cum k b m .right (abs_nonneg x)).2]
    rfl

/-- **The third line.** -/
theorem exists_third {k b m : ℝ} (hk : flowing k) (hb : 0 < b) (hu : b / lam k < 2) (hm : -2 < m) (e : Side) :
    ∃ (P : Measure HField) (B C : HField → Curve) (F : HField → HField), IsProbabilityMeasure P ∧
      HasLawOn P B (chordal k (Word.one e.opp 0 m)) ∧ HasLawOn P C (chordal k (thirdWord k b m e)) ∧
      Conditional P B (fun ω => (C ω, F ω)) (ReadsSecond k e (thirdWord k b m e) (b / lam k - 2)) := by
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have e0 : lam k * (b / lam k) = b := by field_simp
  have h1 : (Word.one e.opp 0 m).legal := one_legal hm
  have h2 := third_legal hk hb hu hm e
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have fst : ∀ {w : Word} {P : Measure HField} {F : HField → HField} {X : HField → Curve}, w.ordered → PathOf k w P F X →
      HasLawOn P X (chordal k w) := fun {w P F X} hw h => by
    refine ⟨measurable_fst.comp_aemeasurable h.1, ?_⟩
    rw [← N15_6.paired_fst hk.1 hw, ← h.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.1]
    rfl
  have h4 : ∀ w v : Word, k = 4 → Raywise w ∧ Raywise v := fun _ _ h => absurd h hk.2.ne
  cases e with
  | left =>
    set w₁ := thirdWord k b m .left
    set w₂ := Word.one Side.left.opp 0 m
    have hd : ∀ x, x ∉ w₁.marks ∪ w₂.marks → w₁.heights k x = w₂.heights k x + b := fun x hx => by
      rw [third_height k b m .left fun h => hx (Or.inl h), one_height k hm .left fun h => hx (Or.inr h)]
      simp only [Side.select, ite_true]
      split_ifs <;> linear_combination e0
    have hP := N7_1F.isProb_word k w₁
    have hL := N14_1.pathOf_graphPath hk.1 h2.1 (P := w₁.field k) (h := id) ⟨aemeasurable_id, Measure.map_id⟩
    have hR := N14_1.pathOf_graphPath hk.1 h1.1 (P := w₁.field k) (h := fun h => shift h (-b))
      ⟨(N25_2.measurable_add_fld _).aemeasurable, N5_3Fin.field_shift fun x hx => by rw [hd x hx]; ring⟩
    exact ⟨w₁.field k, _, _, _, hP, fst h1.1 hR, fst h2.1 hL,
      (N5_3Fin.n5_3 _ hP k b hk' hb w₁ w₂ h2 h1 hd (h4 _ _) id _ _ hL hR).2⟩
  | right =>
    set w₁ := thirdWord k b m .right
    set w₂ := Word.one Side.right.opp 0 m
    have hd : ∀ x, x ∉ w₂.marks ∪ w₁.marks → w₂.heights k x = w₁.heights k x + b := fun x hx => by
      rw [third_height k b m .right fun h => hx (Or.inr h), one_height k hm .right fun h => hx (Or.inl h)]
      simp only [Side.select, reduceCtorEq, ite_false]
      split_ifs <;> linear_combination e0
    have hP := N7_1F.isProb_word k w₂
    have hL := N14_1.pathOf_graphPath hk.1 h1.1 (P := w₂.field k) (h := id) ⟨aemeasurable_id, Measure.map_id⟩
    have hR := N14_1.pathOf_graphPath hk.1 h2.1 (P := w₂.field k) (h := fun h => shift h (-b))
      ⟨(N25_2.measurable_add_fld _).aemeasurable, N5_3Fin.field_shift fun x hx => by rw [hd x hx]; ring⟩
    exact ⟨w₂.field k, _, _, _, hP, fst h1.1 hL, fst h2.1 hR,
      (N5_3Fin.n5_3 _ hP k b hk' hb w₂ w₁ h1 h2 hd (h4 _ _) id _ _ hL hR).1⟩

/-- A chord whose partial sums on one side are nonnegative does not meet this side. -/
theorem ae_miss_side {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) (e : Side) (hc : ∀ r, 0 ≤ r → 0 ≤ w.cum e r) :
    ∀ᵐ c ∂chordal k w, c ∈ Clear e ∧ ∀ x ∈ e.ray, realPt x ∉ c.trace := by
  have hr := N5_2.ready_of_legal hw
  have hs := N42_1Fin.ae_strand hk hr fun s x hx => by
    have := hw.2 s _ (abs_nonneg x)
    unfold crit; linarith [hk.2]
  obtain ⟨G, hG, hmap, hae⟩ := N4_5ObservableMean.exists_stage_reader ⟨hk.1, hk.2.le⟩ hr
  have h1 : ∀ᵐ c ∂chordal k w, N42_1Fin.StrandOK k w (G c) :=
    ae_of_ae_map hG.aemeasurable (by rw [hmap]; exact hs)
  filter_upwards [ae_ready ⟨hk.1, hk.2.le⟩ hw e, hae, h1] with c h0 h2 h3
  refine ⟨h0, fun x hx hmem => ?_⟩
  have hx0 := ray_ne hx
  rw [← h2.1, N9_2Path.trace_path h3.reg.gen] at hmem
  obtain ⟨u, hu, h4⟩ := hmem
  unfold Stage.fromTime at h4
  split_ifs at h4 with h5
  · have h6 : (G c).η (u / (1 - u)).toNNReal = (x : ℂ) := OnePoint.coe_injective h4
    have h7 := h3.visit _ (pos_iff_ne_zero.2 fun h8 => by
      rw [h8, h3.reg.gen.1.1] at h6
      exact hx0 (by exact_mod_cast h6.symm)) (by rw [h2.2.2.2.2.2.2 hw]; exact le_top) e x hx h6
    have h8 := hc _ (abs_nonneg x)
    have h9 : avoid k < 0 := by unfold avoid; linarith [hk.2]
    linarith [h7.2]
  · rw [Stage.endPoint, ite_eq_left (h2.2.2.2.2.2.2 hw)] at h4
    exact OnePoint.infty_ne_coe _ h4

end IGBlueprint.Lib.N54_1Fin
