import IGBlueprint.Lib.N60_1FinScrMeas
import IGBlueprint.Lib.N60_1FinScrMeet
import IGBlueprint.Lib.N15_1Gt4
import IGBlueprint.Lib.N15_3Hit
import IGBlueprint.Lib.N15_3Up

/-!
# Node 60.1: a visited boundary point of a chord is screened

`chord_right`: for a legal word and a positive point `x` of no mark, almost surely `Screened c x pole`. If the cumulative weight at `x` is
above `crit K`, then `x` is not visited (`N15_3.novisit_right`). Otherwise restart at the first visit: the weights at the tip are `0` and
`cum x < avoid K`, and the restarted chord is screened from its opening by 15.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_3Meet (meetT ae_rpath_meet)

/-! ### The early visits of the rays -/

def seg (s : Side) (m : ℕ) : Set Sph := realPt '' (Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ∩ {x | 1 / ((m : ℝ) + 1) ≤ s.sign * x})

theorem compact_seg (s : Side) (m : ℕ) : IsCompact (seg s m) := by
  refine (isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_const.mul continuous_id))).image ?_
  exact OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem mem_seg {s : Side} {p : Sph} : p ∈ s.physicalRay ↔ ∃ m, p ∈ seg s m := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : 0 < s.sign * x := hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'
    obtain ⟨m, hm⟩ := exists_nat_ge |x|
    have h1 : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
    have h2 : 1 / ((max n m : ℕ) + 1 : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ max n m + 1))
    have h3 := abs_le.1 hm
    exact ⟨max n m, x, ⟨⟨by linarith, by linarith⟩, h2.trans hn.le⟩, rfl⟩
  · rintro ⟨m, x, ⟨-, hx⟩, rfl⟩
    exact ⟨x, lt_of_lt_of_le (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity) hx, rfl⟩

theorem rayStart_iff {c : Curve} : RayStart c ↔ ∀ s : Side, ∀ n : ℕ, ∃ t : ℚ × ℚ, ∃ m : ℕ,
    (0 < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ t.2 ∧ (t.2 : ℝ) < 1 / ((n : ℝ) + 1)) ∧ ¬ Disjoint (c.part t.1 t.2).trace (seg s m) := by
  constructor
  · intro h s n
    obtain ⟨t, ht, hts⟩ := h s (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := mem_seg.1 hts
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn ht.1
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (ht.2.trans_le (min_le_left _ _))
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨(a, b), m, ⟨ha1, (ha2.trans hb1).le, hb2⟩, Set.not_disjoint_iff.2 ⟨_, ?_, hm⟩⟩
    rw [N15_1.trace_part c ha1.le (ha2.trans hb1).le (hb2.le.trans hn)]
    exact ⟨t, ⟨ha2.le, hb1.le⟩, rfl⟩
  · intro h s ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hε one_pos)
    obtain ⟨⟨a, b⟩, m, ⟨h1, h2, h3⟩, h4⟩ := h s n
    obtain ⟨q, hq, hqs⟩ := Set.not_disjoint_iff.1 h4
    have h3' : (b : ℝ) < min ε 1 := h3.trans hn
    rw [N15_1.trace_part c h1.le h2 (h3'.le.trans (min_le_right _ _))] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact ⟨t, ⟨h1.trans_le ht.1, ht.2.trans_lt h3'⟩, mem_seg.2 ⟨m, hqs⟩⟩

theorem measurableSet_rayStart : MeasurableSet {c : Curve | RayStart c} := by
  simp only [rayStart_iff]
  haveI : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  refine measurableSet_setOfPred.2 (Measurable.forall fun s => Measurable.forall fun n => Measurable.exists fun t => Measurable.exists fun m =>
    Measurable.and measurable_const (Measurable.not (measurableSet_setOf.1 ?_)))
  have hm : Measurable fun c : Curve => c.part (t.1 : ℝ) (t.2 : ℝ) := N17_2Step.measurable_part measurable_const measurable_const
  exact hm (N15_3P.measurableSet_disjoint (compact_seg s m))

/-- A measurable event on which the opening is screened. -/
def Opening : Set Curve := ({c | RayStart c} ∩ {c | N15_3R.NoReturn c}) ∩ ({c | N15_1.HalfQ c} ∩ N15_3P.Apole)

theorem measurableSet_opening : MeasurableSet Opening :=
  (measurableSet_rayStart.inter N15_3R.measurableSet_noReturn).inter (N15_1.measurableSet_halfQ.inter N15_3P.measurableSet_Apole)

theorem endScreen_opening {c : Curve} (h : c ∈ Opening) : EndScreen c := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine N15_1.endScreen_of h1 (fun u hu => h2 u ⟨hu.1.le, hu.2⟩ hu.1) (N15_3P.poleEnd_of_mem h4) fun u hu z hz => ?_
  have := N15_1.half_of_halfQ h3 hu
  rw [hz] at this
  exact N1_1.mem_closure_half this

theorem ae_opening {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ready) (hc : ∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) :
    ∀ᵐ c ∂chordal K w, c ∈ Opening := by
  have hK0 : 0 < K := by linarith
  filter_upwards [N15_1.chord_clauses_gt4 K hK w hw, N15_1.ae_halfQ hK0 hw.1, N15_1.ae_poleEnd' hK0 hw.1] with c h1 h2 h3
  obtain ⟨h4, -, h5⟩ := h1.2 hc
  exact ⟨⟨h4, N15_3R.noReturn_of_times h5⟩, h2, N15_3P.mem_of_poleEnd h3⟩

/-- At its meeting time the mark is at the driver. -/
theorem meet_contact {w : Word} {j0 : Fin w.right.length} {e : Experiment} {X : e.space → Stage} {ω : e.space} {t0 : ℝ≥0}
    (hW : Continuous (X ω).W) (hV : Continuous ((X ω).V .right j0)) (hle : (X ω).W t0 ≤ (X ω).toDrive.right w j0 t0)
    (hlt : (t0 : ℝ≥0∞) < (X ω).life) (h : meetT w j0 X ω = t0) : (X ω).toDrive.right w j0 t0 = (X ω).W t0 := by
  obtain ⟨m, h1, -, h2⟩ := InteractingSLE.Sec7.exists_eq_firstMeet (W := fun s ω => (X ω).W s)
    (V := fun s ω => (X ω).toDrive.right w j0 s) (ζ := fun ω => (X ω).life) (ω := ω) (hV.sub hW).continuousOn
    (by rw [show InteractingSLE.Sec7.firstMeet _ _ _ ω = (t0 : ℝ≥0∞) from h]; exact hlt)
  have h3 : m = t0 := by exact_mod_cast h1.symm.trans h
  rw [h3] at h2
  exact le_antisymm h2 hle

/-! ### The chord, on the right -/

theorem chord_right {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) (hc : ∀ᵐ c ∂chordal K w, c.finish = pole)
    {x : ℝ} (hx0 : 0 < x) (hfree : ∀ i, w.xR i ≠ x) : ∀ᵐ c ∂chordal K w, Screened c x pole := by
  have hK0 : 0 < K := by linarith
  obtain ⟨hwo, hleg⟩ := hw
  obtain ⟨n, hn, hlo, hhi⟩ := N15_3.exists_split hwo.2.2.1 x
  have hw₂ := N15_3.ordered_insR hwo hn hx0.le hlo (fun i h => (hhi i h).le)
  have hch := N15_3.chordal_insR hK0 hwo hn hx0.le hlo (fun i h => (hhi i h).le)
  have hcumw : ∀ s r, (N15_3.insR w n x).cum s r = w.cum s r := N15_3.cum_insR w hn x
  set w₂ := N15_3.insR w n x with hw₂def
  set j0 : Fin w₂.right.length := ⟨n, by rw [← N15_3.len_insR hn]; omega⟩ with hj0def
  have hj0 : w₂.xR j0 = x := N15_3.xR_ins_self hn x
  by_cases hcrit : crit K < w.cum .right x
  · have h := N15_3.novisit_right hK0 hw₂ j0 (by rw [hj0]; exact hx0)
      (fun r hr _ => by rw [hcumw]; exact hleg _ r hr) (by rw [hj0, hcumw]; exact hcrit)
    rw [hch, hj0] at h
    filter_upwards [h, hc] with c h1 h2 s hs t ht hst hsx
    exact absurd ⟨s, hs, hsx⟩ (h1 h2)
  have hsolo : ∀ j, w₂.xR j = w₂.xR j0 → j = j0 := by
    intro j hj
    rcases N15_3.idx_insR hn x j with h | ⟨i, rfl⟩
    · exact h
    · rw [N15_3.xR_skip hn, hj0] at hj
      exact absurd hj (hfree i)
  rw [← hch] at hc ⊢
  obtain ⟨ν, e, X, hR, -, -⟩ := StageLaw.exists_isStageLaw hK0 hw₂
  have hpm : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) := PathMeasurable.measurable_path'.comp hR.1
  rw [N6_3.chordal_eq_raw hK0 hw₂ hR] at hc ⊢
  rw [ae_map_iff hpm.aemeasurable N15_3.measurableSet_finish_pole] at hc
  suffices hs : ∀ᵐ c ∂(e.law.map fun ω => Curve.ofRaw (PathMeasurable.raw (X ω))), c ∈ Scr x from hs.mono fun c => screened_of_scr
  refine (ae_map_iff hpm.aemeasurable (measurableSet_scr x)).2 ?_
  obtain ⟨F, Bm, hEv⟩ := hR.2.1
  set Q : Word → Prop := fun w' => ∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K) with hQdef
  have hQv : ∀ (a : Stage) (t0 : ℝ≥0), (a.reword w₂ t0).cum .left 0 = 0 →
      (a.reword w₂ t0).cum .right 0 = w₂.cum .right (w₂.xR j0) → Q (a.reword w₂ t0) := by
    intro a t0 hl hr s
    have havoid : (0 : ℝ) < avoid K := by unfold avoid; linarith
    cases s with
    | left => rw [hl]; exact ⟨by norm_num, havoid⟩
    | right =>
      rw [hr, hj0, hcumw]
      refine ⟨hleg _ _ hx0.le, lt_of_le_of_lt (not_lt.1 hcrit) ?_⟩
      unfold crit avoid
      linarith
  set J : Set (Fin w₂.right.length) := {j | w₂.xR j0 < w₂.xR j} with hJ
  have hgood : ∀ᵐ ω ∂e.law, ((X ω).generated ∧ (X ω).toDrive.frozen w₂ ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤) ∧
      ((∃ t : ℝ≥0, (X ω).η t = x) → ∃ t0 : ℝ≥0, 0 < t0 ∧ (X ω).η t0 = (x : ℂ) ∧
      (∀ s, s < t0 → (X ω).η s ≠ (x : ℂ)) ∧ meetT w₂ j0 X ω = t0 ∧ Free w₂ J (X ω) t0) := by
    filter_upwards [hR.2.2, hEv.2.2.2.2.2, hc] with ω hfg hp hfin
    obtain ⟨hfr, hg⟩ := hfg
    have hl := N15_3.life_of_finish hg hfin
    refine ⟨⟨hg, hfr, hp.1, hl⟩, ?_⟩
    rintro ⟨t, ht⟩
    rw [← hj0] at ht
    obtain ⟨t0, hpos, ht0, hmin, hmeet, -, -⟩ :=
      N15_3H.meet_facts hw₂ hp hfr hg hl j0 (by rw [hj0]; exact hx0) hsolo ht
    have hlt : (t0 : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
    have hfree' : Free w₂ J (X ω) t0 := fun j hj => N15_3H.gap_pos_at hp hfr.1 (hfr.2.1 .right j) (by
      have : w₂.xR j0 < w₂.xR j := hj
      rw [hj0] at this; exact hx0.trans this) hlt (N15_3H.exposed_beyond hfr.1 hp.1 hg hl (by rw [hj0]; exact hx0) ht0 hmin hj)
    rw [hj0] at ht0 hmin
    exact ⟨t0, hpos, ht0, hmin, hmeet, hfree'⟩
  have hM := ae_rpath_meet_free hK0 hR j0 J Q measurableSet_opening (fun w' hw' hq => ae_opening hK hw' hq) (by
      filter_upwards [hgood, hEv.2.2.2.2.2] with ω h hp t0 ht0 hpos hlt hJf
      obtain ⟨⟨-, hfr, -, -⟩, -⟩ := h
      have hR0 : ∀ j, (X ω).W t0 ≤ (X ω).toDrive.right w₂ j t0 := fun j => hp.2.2.2.2.2.2.2.2.1 t0 hlt j
      have hmono : Monotone fun j => (X ω).toDrive.right w₂ j t0 := hp.2.2.2.2.2.2.2.2.2.1 t0 hlt
      have hgs := N15_3Strong.goodStart_of_path hp hpos hlt
      have hcont : (X ω).toDrive.right w₂ j0 t0 = (X ω).W t0 := meet_contact (hfr.1) (hfr.2.1 .right j0) (hR0 j0) hlt ht0
      obtain ⟨hcl, hcr⟩ := N15_3H.cum_reword_meet hw₂ (X ω) t0 hR0 hmono (fun i j => hgs.2 i j) j0 hcont
        (fun j hj => hJf j hj) hsolo
      exact hQv _ _ hcl hcr)
  filter_upwards [hgood, hM] with ω h hm
  obtain ⟨⟨hg, hfr, hw0, hl⟩, hv⟩ := h
  have hgp := PathMeasurable.good_of_generated hg
  have hpe := N15_1.poleEnd_gen hg
  by_cases hvis : ∃ t : ℝ≥0, (X ω).η t = x
  · obtain ⟨t0, hpos, ht0, hmin, hmeet, hf⟩ := hv hvis
    have hlt : (t0 : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
    exact scr_of_screened (screened_raw hg hfr hw0 hl hx0.ne' ht0 hmin (endScreen_opening (hm t0 hmeet hpos hlt hf))) hpe
  · refine scr_of_screened (fun s hs t _ _ hsx => absurd ?_ hvis) hpe
    exact N15_3.time_of_visit hg hl ⟨s, hs, hsx⟩

end IGBlueprint.Lib.N60_1Fin
