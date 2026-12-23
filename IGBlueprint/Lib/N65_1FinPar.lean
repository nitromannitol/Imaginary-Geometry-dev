import IGBlueprint.Lib.N65_1FinPok
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N47_2FinLawPrdWrd
import IGBlueprint.Lib.N19_1RepEnum
import IGBlueprint.Lib.N18_1FinChr
import IGBlueprint.Lib.N42_1WordReads

/-!
# Node 65.1: the first line and the turned line

`tw`, `tf`, `tp`: the word, the field and the path of the line turned by `b/χ` to the side `σ`. `PairOK k σ b U w c h`: the first line `c` misses the
ray of the side `σ`, both lines lie in the full set `U`, and in the marked chart of the side `σ` of `c` the turned line lies in `U` with the word
`sideWord σ (-b/λ) (b/λ-2)`. This is a Borel condition (`measurableSet_pair`) and holds almost surely if there are no marks on the side `σ` (`pair_full`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.PathMeasurable (raw path_eq_raw measurable_path' good_of_generated)

/-- The word of the turned line. -/
def tw (k : ℝ) (σ : Side) (b : ℝ) (w : Word) : Word := turnW k w (-(σ.sign * b / chi k))

/-- The field of the turned line. -/
def tf (σ : Side) (b : ℝ) (h : HField) : HField := shift h (-(σ.sign * b))

/-- The path of the turned line, in the version which is Borel in the stage. -/
def tp (k : ℝ) (σ : Side) (b : ℝ) (w : Word) (h : HField) : Curve := Curve.ofRaw (raw (sampleStage (k, tw k σ b w, tf σ b h)))

/-- The curve misses the ray of the side `σ`. -/
def Miss (σ : Side) (c : Curve) : Prop := ∀ x ∈ σ.ray, realPt x ∉ c.trace

theorem chi_pos {k : ℝ} (hk : flowing k) : 0 < chi k := N28_4Fin.chi_pos' hk

theorem tw_cum {k : ℝ} (hk : flowing k) (σ : Side) (b : ℝ) (w : Word) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (tw k σ b w).cum s r = w.cum s r - σ.sign * s.sign * (b / lam k) := by
  have h := (chi_pos hk).ne'
  rw [N14_1.cum_list', N14_1.cum_list']
  have e : -(σ.sign * b / chi k) * chi k / lam k = -(σ.sign * (b / lam k)) := by field_simp
  cases s
  · show (List.map (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0) ((0, -(-(σ.sign * b / chi k) * chi k / lam k)) :: w.left)).sum =
      (List.map _ w.left).sum - σ.sign * -1 * (b / lam k)
    rw [e, List.map_cons, List.sum_cons, abs_zero, ite_eq_left hr]; ring
  · show (List.map (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0) ((0, -(σ.sign * b / chi k) * chi k / lam k) :: w.right)).sum =
      (List.map _ w.right).sum - σ.sign * 1 * (b / lam k)
    rw [e, List.map_cons, List.sum_cons, abs_zero, ite_eq_left hr]; ring

theorem tw_ordered {k : ℝ} {σ : Side} {b : ℝ} {w : Word} (hw : w.ordered) : (tw k σ b w).ordered := turnW_ordered hw _

theorem empty_cum {w : Word} {s : Side} (h : w.atSide s = []) (r : ℝ) : w.cum s r = 0 := by
  rw [N14_1.cum_list', h]; rfl

theorem tw_legal {k : ℝ} (hk : flowing k) {σ : Side} {b : ℝ} (hb : 0 < b) (hb2 : b < 2 * lam k) {w : Word} (hw : w.legal) (h0 : w.atSide σ = []) :
    (tw k σ b w).legal := by
  have hl := lam_pos hk.1
  have h1 : 0 < b / lam k := div_pos hb hl
  have h2 : b / lam k < 2 := by rwa [div_lt_iff₀ hl]
  refine ⟨tw_ordered hw.1, fun s r hr => ?_⟩
  rw [tw_cum hk σ b w s hr]
  have h3 := hw.2 s r hr
  rcases N6_5Fin.side_or s σ with rfl | rfl
  · rw [N7_3Fin.sign_sq, empty_cum h0]; linarith
  · have : σ.sign * σ.opp.sign = -1 := by cases σ <;> norm_num [Side.sign, Side.opp]
    rw [this]; linarith

theorem tw_law {k : ℝ} (hk : flowing k) (σ : Side) (b : ℝ) (w : Word) : (w.field k).map (tf σ b) = (tw k σ b w).field k := by
  have : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  have h := map_turn (κ := w.field k) (Y := id) hk.1 measurable_id Measure.map_id (-(σ.sign * b / chi k))
  have e : -(σ.sign * b / chi k) * chi k = -(σ.sign * b) := by have := (chi_pos hk).ne'; field_simp
  rw [e] at h
  exact h

/-- The path of the sampled strand is a path of the word. -/
theorem pathOf_sample {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}
    (hh : HasLawOn P h (w.field k)) : PathOf k w P h fun ω => (sampleStage (k, w, h ω)).path := by
  have h1 := N40_1Fin.sample_law hk hw
  have hG : Measurable fun g : HField => (sampleStage (k, w, g), g) :=
    (sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  have h2 := N37_3.aemeasurable_pathPair hk.1 hw.1
  have h3 : AEMeasurable (fun g : HField => ((sampleStage (k, w, g)).path, g)) (w.field k) := by
    rw [← h1] at h2; exact h2.comp_measurable hG
  refine ⟨AEMeasurable.comp_aemeasurable (g := fun g : HField => ((sampleStage (k, w, g)).path, g)) (by rw [hh.2]; exact h3) hh.1, ?_⟩
  show P.map ((fun g : HField => ((sampleStage (k, w, g)).path, g)) ∘ h) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (by rw [hh.2]; exact h3) hh.1, hh.2]
  unfold paired
  rw [← h1, AEMeasurable.map_map_of_aemeasurable (by rw [h1]; exact N37_3.aemeasurable_pathPair hk.1 hw.1) hG.aemeasurable]
  rfl

theorem pathOf_congr' {k : ℝ} {w : Word} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c c' : Ω → Curve}
    (e : ∀ᵐ ω ∂P, c ω = c' ω) (hc : PathOf k w P h c) : PathOf k w P h c' := by
  have e' : (fun ω => (c ω, h ω)) =ᵐ[P] fun ω => (c' ω, h ω) := e.mono fun ω hω => by simp only [hω]
  exact ⟨hc.1.congr e', by rw [← Measure.map_congr e']; exact hc.2⟩

/-! ### The first line misses the ray -/

theorem miss_iff {σ : Side} {c : Curve} : Miss σ c ↔ ∀ n : ℕ, Disjoint c.trace (realPt '' {x | 1 / ((n : ℝ) + 1) ≤ σ.sign * x ∧ σ.sign * x ≤ n + 1}) := by
  constructor
  · intro h n
    refine disjoint_right.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x (lt_of_lt_of_le (by positivity) hx.1)
  · intro h x hx hm
    have h0 : 0 < σ.sign * x := hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
    obtain ⟨m, hm'⟩ := exists_nat_ge (σ.sign * x)
    refine disjoint_left.1 (h (max n m)) hm ⟨x, ⟨?_, ?_⟩, rfl⟩
    · refine le_trans ?_ hn.le
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (n : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast le_max_left n m
      linarith
    · have : (m : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast le_max_right n m
      linarith

theorem measurableSet_miss (σ : Side) : MeasurableSet {c : Curve | Miss σ c} := by
  simp only [miss_iff, ofPred_forall]
  refine MeasurableSet.iInter fun n => N19_1Rep.meas_miss ?_
  have hc : IsCompact {x : ℝ | 1 / ((n : ℝ) + 1) ≤ σ.sign * x ∧ σ.sign * x ≤ n + 1} := by
    have hcl : IsClosed {x : ℝ | 1 / ((n : ℝ) + 1) ≤ σ.sign * x ∧ σ.sign * x ≤ n + 1} :=
      (isClosed_le continuous_const (continuous_const.mul continuous_id)).inter (isClosed_le (continuous_const.mul continuous_id) continuous_const)
    refine (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)).of_isClosed_subset hcl fun x hx => ?_
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    cases σ
    · simp only [Side.sign, mem_ofPred_eq] at hx; constructor <;> linarith [hx.1, hx.2]
    · simp only [Side.sign, mem_ofPred_eq] at hx; constructor <;> linarith [hx.1, hx.2]
  exact (hc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed

/-- **A chord with a flat side misses the ray of this side.** -/
theorem ae_miss_side {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) {σ : Side} (h0 : ∀ r, 0 ≤ r → w.cum σ r = 0) :
    ∀ᵐ c ∂chordal k w, Good c ∧ Miss σ c := by
  have hr := N5_2.ready_of_legal hw
  have hs := ae_strand hk hr fun s x hx => by
    have := hw.2 s _ (abs_nonneg x)
    unfold crit; linarith [hk.2]
  obtain ⟨G, hG, hmap, hae⟩ := N4_5ObservableMean.exists_stage_reader ⟨hk.1, hk.2.le⟩ hr
  have h1 : ∀ᵐ c ∂chordal k w, StrandOK k w (G c) :=
    ae_of_ae_map hG.aemeasurable (by rw [hmap]; exact hs)
  filter_upwards [N5_3Fin.ae_ready ⟨hk.1, hk.2.le⟩ hw .left, hae, h1] with c h0' h2 h3
  refine ⟨h0'.1, fun x hx hmem => ?_⟩
  have hx0 : x ≠ 0 := fun h => by rw [h] at hx; have : (0:ℝ) < σ.sign * 0 := hx; simp at this
  rw [← h2.1, N9_2Path.trace_path h3.reg.gen] at hmem
  obtain ⟨u, hu, h4⟩ := hmem
  unfold Stage.fromTime at h4
  split_ifs at h4 with h5
  · have h6 : (G c).η (u / (1 - u)).toNNReal = (x : ℂ) := OnePoint.coe_injective h4
    have h7 := h3.visit _ (pos_iff_ne_zero.2 fun h8 => by
      rw [h8, h3.reg.gen.1.1] at h6
      exact hx0 (by exact_mod_cast h6.symm)) (by rw [h2.2.2.2.2.2.2 hw]; exact le_top) σ x hx h6
    rw [h0 _ (abs_nonneg x)] at h7
    have h9 : avoid k < 0 := by unfold avoid; linarith [hk.2]
    linarith [h7.2]
  · rw [Stage.endPoint, ite_eq_left (h2.2.2.2.2.2.2 hw)] at h4
    exact OnePoint.infty_ne_coe _ h4

/-! ### The pair -/

structure PairOK (k : ℝ) (σ : Side) (b : ℝ) (U : Set (Word × (Curve × HField))) (w : Word) (c : Curve) (h : HField) : Prop where
  one : (w, (c, h)) ∈ U
  good : sampleStage (k, tw k σ b w, tf σ b h) ∈ PathMeasurable.good
  two : (tw k σ b w, (tp k σ b w h, tf σ b h)) ∈ U
  clear : c ∈ Clear σ
  miss : Miss σ c
  past : (c, tp k σ b w h) ∈ N5_3Fin.Reads σ
  pock : (sideWord σ (-(b / lam k)) (b / lam k - 2), (markPath σ (c, tp k σ b w h), markField k σ (c, tf σ b h))) ∈ U

/-- The words without marks on the side `σ`. -/
def Flat (σ : Side) (w : Word) : Prop := w.legal ∧ w.atSide σ = []

theorem measurableSet_flat (σ : Side) : MeasurableSet {w : Word | Flat σ w} := by
  refine (N47_2FinLaw.meas_leg measurable_id).inter ?_
  have h : Measurable fun w : Word => (w.atSide σ).length := by
    have := N42_1WordReads.measurable_lengths
    cases σ
    · exact this.fst
    · exact this.snd
  have e : {w : Word | w.atSide σ = []} = (fun w : Word => (w.atSide σ).length) ⁻¹' {0} := by
    ext w
    exact List.length_eq_zero_iff.symm
  exact (congrArg MeasurableSet e).mpr (h (measurableSet_singleton 0))

/-- The Borel test of the pair. -/
def pairSet (k : ℝ) (σ : Side) (b : ℝ) (U : Set (Word × (Curve × HField))) : Set (Word × (Curve × HField)) :=
  {p | Flat σ p.1 → PairOK k σ b U p.1 p.2.1 p.2.2}

theorem measurable_tw (k : ℝ) (σ : Side) (b : ℝ) : Measurable (tw k σ b) := measurable_turnW measurable_id k measurable_const

theorem measurable_tf (σ : Side) (b : ℝ) : Measurable (tf σ b) := N42_1Fin.measurable_shift _

theorem measurable_ts (k : ℝ) (σ : Side) (b : ℝ) : Measurable fun p : Word × HField => sampleStage (k, tw k σ b p.1, tf σ b p.2) :=
  sampler.1.comp (measurable_const.prodMk (((measurable_tw k σ b).comp measurable_fst).prodMk ((measurable_tf σ b).comp measurable_snd)))

theorem measurable_tp (k : ℝ) (σ : Side) (b : ℝ) : Measurable fun p : Word × HField => tp k σ b p.1 p.2 :=
  measurable_path'.comp (measurable_ts k σ b)

theorem measurableSet_pair (k : ℝ) (σ : Side) (b : ℝ) {U : Set (Word × (Curve × HField))} (hU : MeasurableSet U) :
    MeasurableSet (pairSet k σ b U) := by
  let P := Word × (Curve × HField)
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_markField k σ
  have mw : Measurable fun p : P => p.1 := measurable_fst
  have mc : Measurable fun p : P => p.2.1 := measurable_fst.comp measurable_snd
  have mh : Measurable fun p : P => p.2.2 := measurable_snd.comp measurable_snd
  have m2 : Measurable fun p : P => tw k σ b p.1 := (measurable_tw k σ b).comp mw
  have m3 : Measurable fun p : P => tf σ b p.2.2 := (measurable_tf σ b).comp mh
  have m4 : Measurable fun p : P => tp k σ b p.1 p.2.2 := (measurable_tp k σ b).comp (mw.prodMk mh)
  have h1 : MeasurableSet {p : P | sampleStage (k, tw k σ b p.1, tf σ b p.2.2) ∈ PathMeasurable.good} :=
    ((measurable_ts k σ b).comp (mw.prodMk mh)) PathMeasurable.measurableSet_good
  have h2 : MeasurableSet {p : P | (tw k σ b p.1, (tp k σ b p.1 p.2.2, tf σ b p.2.2)) ∈ U} := (m2.prodMk (m4.prodMk m3)) hU
  have h3 : MeasurableSet {p : P | (p.2.1, tp k σ b p.1 p.2.2) ∈ N5_3Fin.Reads σ} := (mc.prodMk m4) (measurableSet_reads σ)
  have h4 : MeasurableSet {p : P | (sideWord σ (-(b / lam k)) (b / lam k - 2), (markPath σ (p.2.1, tp k σ b p.1 p.2.2), Φ (p.2.1, tf σ b p.2.2))) ∈ U} :=
    (measurable_const.prodMk (((measurable_obsBranch σ 1).comp (mc.prodMk m4)).prodMk (hΦ.comp (mc.prodMk m3)))) hU
  convert (mw (measurableSet_flat σ)).compl.union (hU.inter (h1.inter (h2.inter ((mc (measurableSet_clear σ)).inter ((mc (measurableSet_miss σ)).inter (h3.inter h4)))))) using 1
  ext p
  show (Flat σ p.1 → PairOK k σ b U p.1 p.2.1 p.2.2) ↔ (¬ Flat σ p.1 ∨ _)
  rw [imp_iff_not_or]
  refine or_congr Iff.rfl ⟨fun h => ⟨h.one, h.good, h.two, h.clear, h.miss, h.past, ?_⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩⟩
  · show (_, (_, Φ (p.2.1, tf σ b p.2.2))) ∈ U
    rw [hΦe _ h.clear]; exact h.pock
  · have h5 : (_, (_, Φ (p.2.1, tf σ b p.2.2))) ∈ U := h.2.2.2.2.2.2
    rw [hΦe _ h.2.2.2.1] at h5; exact h5

theorem pair_full {k b : ℝ} (hk : flowing k) (hb : 0 < b) (hb2 : b < 2 * lam k) (σ : Side) {U : Set (Word × (Curve × HField))}
    (hfull : ∀ u, u.ready → ∀ᵐ z ∂paired k u, (u, z) ∈ U) {w : Word} (hw : Flat σ w) : ∀ᵐ z ∂paired k w, PairOK k σ b U w z.1 z.2 := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hl := lam_pos hk.1
  have h1 : 0 < b / lam k := div_pos hb hl
  have h2 : b / lam k < 2 := by rwa [div_lt_iff₀ hl]
  have hr := N5_2.ready_of_legal hw.1
  have ht := tw_legal hk hb hb2 hw.1 hw.2
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hP : IsProbabilityMeasure (paired k w) := N18_1Fin.isProb_paired hk.1 hr.1
  have hA : PathOf k w (paired k w) Prod.snd Prod.fst := ⟨aemeasurable_id, Measure.map_id⟩
  have hF : HasLawOn (paired k w) (fun z => tf σ b z.2) ((tw k σ b w).field k) := by
    have hm : Measurable (tf σ b) := N42_1Fin.measurable_shift _
    refine ⟨(hm.comp measurable_snd).aemeasurable, ?_⟩
    show (paired k w).map (tf σ b ∘ Prod.snd) = _
    rw [← Measure.map_map hm measurable_snd, N37_3.paired_snd hk.1 hr.1, tw_law hk]
  have hg : ∀ᵐ z ∂paired k w, sampleStage (k, tw k σ b w, tf σ b z.2) ∈ PathMeasurable.good := by
    have h6 := N40_1Fin.ae_sample hk (N5_2.ready_of_legal ht) ((N40_1Fin.ae_reg hk (N5_2.ready_of_legal ht)).mono fun a ha => good_of_generated ha.1.gen)
    rw [← hF.2] at h6
    exact ae_of_ae_map hF.1 h6
  have hB : PathOf k (tw k σ b w) (paired k w) (fun z => shift z.2 (-(σ.sign * b))) fun z => tp k σ b w z.2 := by
    refine pathOf_congr' ?_ (pathOf_sample hk (N5_2.ready_of_legal ht) hF)
    filter_upwards [hg] with z hz using path_eq_raw hz
  obtain ⟨h3, h4⟩ := turned_pocket (σ := σ) hk hb hb2 hw.1 ht (fun r _ => empty_cum hw.2 r) (fun s r hr => tw_cum hk σ b w s hr) hA hB
  have h5 : ∀ᵐ z ∂paired k w, Miss σ z.1 := by
    have h6 := ae_miss_side hk hw.1 fun r _ => empty_cum hw.2 r
    rw [← N15_6.paired_fst hk.1 hr.1] at h6
    exact (ae_of_ae_map measurable_fst.aemeasurable h6).mono fun _ h => h.2
  have h7 := ae_of_ae_map hB.1 (by rw [hB.2]; exact hfull _ (N5_2.ready_of_legal ht))
  have h8 := ae_of_ae_map h3.1 (by rw [h3.2]; exact hfull _ (side_ready (by linarith) (by linarith)))
  filter_upwards [hfull w hr, h4, h5, h7, h8, hg] with z a1 a2 a3 a4 a5 a6
  exact ⟨a1, a6, a4, a2.1, a3, reads_of_pasted a2.1.1 a2.1.2 a2.2, a5⟩

end IGBlueprint.Lib.N65_1Fin
