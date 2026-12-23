import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N59_1FinTrkTst
import IGBlueprint.Lib.N65_1FinCut
import IGBlueprint.Lib.N65_1FinWin

/-!
# The order of the points on a bank of a slit

`Rat`: the restarted stage is generated at all rational times. `ae_rat`: this holds for almost every stage, for `0 < k ≤ 4`.
`flk_order`: if the chart of the slit takes a point `x` of a ray to the point of the slit at the time `r`, then it takes the points of the same
ray which are nearer to `0` to points of the slit at later times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N62_8Fin (later later_rst later_reg rat_between ae_timeCarrier exists_read_carrier)
open IGBlueprint.Lib.N27_4Fin (zipMap trace_eta pt_zip)
open IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N65_1Fin (le_top' lt_top')

variable {k : ℝ} {w : Word} {a : Stage} {t : ℝ≥0}

/-- The stage is regular, and at the positive rational times the restarted stage is generated. -/
structure Rat (w : Word) (a : Stage) : Prop where
  reg : Reg w a
  life : a.life = ⊤
  gen : ∀ j : ℚ, 0 < (j : ℝ).toNNReal → futureStage a (j : ℝ).toNNReal ∈ Gen
  ord : ∀ j : ℚ, 0 < (j : ℝ).toNNReal → (a.reword w (j : ℝ).toNNReal).ordered

theorem ae_rat (hk : ordinary k) (hw : w.legal) (hr : w.ready) : ∀ᵐ a ∂stageLaw k w, Rat w a := by
  obtain ⟨S, hS, -⟩ := exists_read_carrier hk.1
  have h1 := N15_6.coupled_fst hk.1 hw.1
  have h2 : ∀ᵐ a ∂stageLaw k w, a ∈ ⋂ j : ℚ, {a : Stage | 0 < (j : ℝ).toNNReal → a.life = ⊤ → futureStage a (j : ℝ).toNNReal ∈ Gen} := by
    rw [← h1]
    refine (ae_map_iff measurable_fst.aemeasurable (MeasurableSet.iInter fun j => ?_)).2 ?_
    · have m1 : MeasurableSet {a : Stage | futureStage a (j : ℝ).toNNReal ∈ Gen} :=
        (measurable_futureStage.comp (measurable_id.prodMk measurable_const)) measurableSet_gen
      have m2 : MeasurableSet {a : Stage | a.life = ⊤} := PathMeasurable.measurable_life (measurableSet_singleton _)
      by_cases h0 : 0 < (j : ℝ).toNNReal
      · convert m2.compl.union m1 using 1
        ext a; simp [h0, imp_iff_not_or]
      · convert MeasurableSet.univ (α := Stage) using 1
        ext a; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact fun h => absurd h h0
    · filter_upwards [ae_timeCarrier hk.1 hw.1 hS.1 hS.2.2] with p hp
      exact mem_iInter.2 fun j hj hl => (hp.2 j hj (by show _ < p.1.life; rw [hl]; exact ENNReal.coe_lt_top)).1
  filter_upwards [h2, ae_usable hk hw hr, N7_2Fin.ae_facts hk hr] with a h2 h3 h4
  have hl := h3.good.2.1
  refine ⟨⟨h4.1, h4.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h3.inj.injOn⟩, hl, fun j hj => ?_, fun j hj => ?_⟩
  · exact mem_iInter.1 h2 j hj hl
  · exact (h3.legal _).1

/-- **The order on a bank.** -/
theorem flk_order (h : Rat w a) (ht : 0 < t) {i : Side} {x x' : ℝ} (hx : x ∈ i.ray) (hx' : x' ∈ i.ray) (hlt : |x'| ≤ |x|) {r : ℝ≥0} (hrt : r ≤ t)
    (he : a.zipChart t (realPt x) = pt (a.η r)) : ∃ s ∈ Icc r t, a.zipChart t (realPt x') = pt (a.η s) := by
  have g := h.reg.geo ht (le_top' h.life t)
  have hab : ∀ {y : ℝ}, y ∈ i.ray → |y| = i.sign * y := fun {y} hy => by
    cases i <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  rcases hlt.eq_or_lt with e | hlt
  · refine ⟨r, ⟨le_rfl, hrt⟩, ?_⟩
    rw [hab hx, hab hx'] at e
    rw [mul_left_cancel₀ (by cases i <;> simp [Side.sign]) e, he]
  rw [hab hx, hab hx'] at hlt
  have hmem : ∀ {s : ℝ≥0}, s ≤ t → pt (a.η s) ∈ (a.segment t).trace := fun hs => (trace_eta h.reg ht).2 ⟨_, ⟨zero_le, hs⟩, rfl⟩
  -- the nearer point is on the slit
  obtain ⟨s, hs, e⟩ : ∃ s ≤ t, a.zipChart t (realPt x') = pt (a.η s) := by
    have h1 : a.zipChart t (realPt x') ∈ (a.segment t).trace := by
      by_contra hn
      rcases g.bd i x' hx' with h2 | ⟨y, -, h2⟩
      · exact hn h2
      · obtain ⟨y', e1, e2, -⟩ := g.mono i x' hx' x hlt y h2 (h2 ▸ hn)
        exact e2 (e1 ▸ he ▸ hmem hrt)
    rw [show realPt x' = pt (x' : ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem x')] at h1 ⊢
    obtain ⟨s, hs, e⟩ := (trace_eta h.reg ht).1 h1
    exact ⟨s, hs.2, by rw [e]⟩
  refine ⟨s, ⟨?_, hs⟩, e⟩
  by_contra hsr
  rw [not_le] at hsr
  -- a rational time between
  obtain ⟨j, h1, h2⟩ := rat_between hsr
  set q := (j : ℝ).toNNReal with hq
  have hq0 : 0 < q := pos_of_gt h1
  obtain ⟨R, hb, hbl⟩ := N65_1Fin.later_facts h.reg h.life hq0 (h.gen j hq0) (h.ord j hq0)
  have hqt : q < t := h2.trans_le hrt
  have hu : 0 < t - q := tsub_pos_of_lt hqt
  have hadd : q + (t - q) = t := add_tsub_cancel_of_le hqt.le
  have g' := hb.geo hu (le_top' hbl _)
  have e1 : zipMap a t x = a.η r := by
    have := pt_zip g (N59_1Fin.real_mem x)
    exact OnePoint.coe_injective (this.trans he)
  have e2 : zipMap a t x' = a.η s := OnePoint.coe_injective ((pt_zip g (N59_1Fin.real_mem x')).trans e)
  have e3 := N65_1Fin.late_zip h.reg R hb hqt (le_top' h.life _) hx h2 hrt e1
  have h3 : (later a w q).zipChart (t - q) (realPt x') ∈ ((later a w q).segment (t - q)).trace := by
    by_contra hn
    rcases g'.bd i x' hx' with h4 | ⟨y, -, h4⟩
    · exact hn h4
    · obtain ⟨y', e5, e6, -⟩ := g'.mono i x' hx' x hlt y h4 (h4 ▸ hn)
      refine e6 (e5 ▸ ?_)
      rw [show realPt x = pt (x : ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem x), e3]
      exact (trace_eta hb hu).2 ⟨_, ⟨zero_le, tsub_le_tsub_right hrt q⟩, rfl⟩
  rw [show realPt x' = pt (x' : ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem x')] at h3
  obtain ⟨v, hv, e4⟩ := (trace_eta hb hu).1 h3
  have e5 := N59_1Fin.zip_comp h.reg R hb hu (le_top' hbl _) _ (N59_1Fin.real_mem x')
  rw [hadd, e2, ← e4, N59_1Fin.later_tip R] at e5
  have e6 : s = q + v := h.reg.inj (le_top' h.life _) (le_top' h.life _) e5
  exact absurd (e6 ▸ le_self_add : q ≤ s) (not_le.2 h1)

end IGBlueprint.Lib.N14_1FinTrc
