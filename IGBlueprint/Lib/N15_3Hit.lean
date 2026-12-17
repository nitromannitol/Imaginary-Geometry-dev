import IGBlueprint.Lib.N15_3Meet
import IGBlueprint.Lib.N15_3Return
import IGBlueprint.Lib.N15_3Core
import IGBlueprint.Lib.N15_3Visit

/-!
# Node 15.3: the single visit on the right, from the restart at the first visit

IG.tex 7224-7230. Put a passive mark at `x` (B1, `N15_3.chordal_insR`). Along a run whose path
ends at the target and visits `x`:

* the first visit `t₀` of `x` swallows it (B2, `N15_3.first_visit_swallows`), so the passive
  mark meets the driver exactly at `t₀` (`contact_at`, `firstMeet_eq`);
* the marks beyond `x` are still exposed at `t₀` (`exposed_beyond`), so they stay strictly right
  of the driver, while the marks up to `x` sit on it; the left marks stay strictly left
  (`SepStart`). So the restarted word has cumulatives `0` on the left and `w.cum .right x` on the
  right at `0` (`cum_reword_meet`): the adjacent weights `0, s` of the printed proof.

By the restart at the first meeting (`N15_3Meet.ae_rpath_meet`) and Lemma bandcontacts, the
restarted path almost surely never returns to its start. The single access turns this into a
single visit of `x`; that pathwise correspondence is the statement `SingleReturn`.

* **`visit_right`**: the single visit of a right point of a mark-free stretch, from
  bandcontacts and `SingleReturn`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3H

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N15_3Meet IGBlueprint.Lib.N15_3R

/-! ### The first meeting is the first visit -/

theorem firstMeet_eq {Ω : Type*} {W V : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {ω : Ω} {t0 : ℝ≥0}
    (ht : (t0 : ℝ≥0∞) < ζ ω) (hm : V t0 ω ≤ W t0 ω) (hb : ∀ s : ℝ≥0, s < t0 → W s ω < V s ω) :
    InteractingSLE.Sec7.firstMeet W V ζ ω = t0 := by
  refine le_antisymm (InteractingSLE.Sec7.firstMeet_le_of ht hm)
    (le_inf ht.le (le_iInf₂ fun s hs => ?_))
  by_contra hn
  push Not at hn
  exact absurd hs.2 (not_le.2 (hb s (ENNReal.coe_lt_coe.1 hn)))

/-- The data of a right mark in the form of the contact lemmas. -/
theorem mark_data {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (j : Fin w.right.length) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    a.V .right j 0 = w.xR j ∧ (∀ v : ℝ≥0, v ≤ t → a.W v ≤ a.V .right j v) ∧
    (∀ v : ℝ≥0, v ≤ t → a.V .right j v =
      w.xR j + ∫ s in (0 : ℝ)..v, 2 / N2_6.gapF (fun t => a.V .right (j : ℕ) t) a.W s) ∧
    (∀ v : ℝ≥0, v ≤ t → IntervalIntegrable
      (fun s => 2 / N2_6.gapF (fun t => a.V .right (j : ℕ) t) a.W s) volume 0 v) := by
  obtain ⟨-, -, hvR0, -, -, -, -, -, hwle, -, -, hintR, -, -, hvReq, -, -, -, -⟩ := hp
  have hlts : ∀ s : ℝ≥0, s ≤ t → (s : ℝ≥0∞) < a.life := fun s hs =>
    lt_of_le_of_lt (by exact_mod_cast hs) ht
  refine ⟨hvR0 j, fun v hv => hwle v (hlts v hv) j, fun v hv => hvReq v (hlts v hv) j,
    fun v hv => ?_⟩
  refine (intervalIntegrable_congr fun s _ => ?_).1 ((hintR v (hlts v hv) j).const_mul (-2))
  show -2 * (a.W s.toNNReal - a.V .right (j : ℕ) s.toNNReal)⁻¹ =
    2 / (a.V .right (j : ℕ) s.toNNReal - a.W s.toNNReal)
  rw [show a.V .right (j : ℕ) s.toNNReal - a.W s.toNNReal =
    -(a.W s.toNNReal - a.V .right (j : ℕ) s.toNNReal) by ring, div_neg, div_eq_mul_inv]
  ring

/-- **A swallowed mark meets the driver at its swallowing time, and not before.** -/
theorem contact_at {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hW : Continuous a.W) {j : Fin w.right.length} (hVc : Continuous fun t => a.V .right j t)
    (hx : 0 < w.xR j) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hs : a.swallows (w.xR j) t) :
    a.V .right j t = a.W t ∧ ∀ v : ℝ≥0, v < t → a.W v < a.V .right j v := by
  obtain ⟨h0, hle, hV, hint⟩ := mark_data hp j ht
  exact N2_7Contact.contact_of_swallows a hW hp.1 hVc hx h0 hle hV hint hs

/-- **An exposed mark is strictly right of the driver.** -/
theorem gap_pos_at {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hW : Continuous a.W) {j : Fin w.right.length} (hVc : Continuous fun t => a.V .right j t)
    (hx : 0 < w.xR j) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (he : a.exposed (w.xR j) t) :
    a.W t < a.V .right j t := by
  obtain ⟨h0, hle, hV, hint⟩ := mark_data hp j ht
  exact N2_7Run.gap_pos_of_exposed a hW hp.1 hVc hx h0 (fun s hs => hle s hs.le)
    (fun s hs => hV s hs.le) (fun s hs => hint s hs.le) he

/-- **Points beyond the first visited point are still exposed at the first visit.** -/
theorem exposed_beyond {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0) (hg : a.generated)
    (hl : a.life = ⊤) {z : ℝ} (hz : 0 < z) {t0 : ℝ≥0} (ht0 : a.η t0 = (z : ℂ))
    (hmin : ∀ s, s < t0 → a.η s ≠ (z : ℂ)) {y : ℝ} (hzy : z < y) : a.toDrive.exposed y t0 := by
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have key : ∀ s : ℝ≥0, s < t0 → ∀ r : ℝ, z ≤ r → a.η s ≠ (r : ℂ) := by
    intro s hs r hr hsr
    rcases hr.lt_or_eq with hr | hr
    · exact InteractingSLE.Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hw0 hγ hsr
        (Or.inr ⟨hz, hr⟩) (fun s' hs' => hmin s' (lt_of_le_of_lt hs' hs)) t0 ht0
    · exact hmin s hs (by rw [hsr, hr])
  by_contra hn
  obtain ⟨s, hs, r, hr, hsr⟩ :=
    InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy hγ hW hw0 (hz.trans hzy) hn
  rcases hs.lt_or_eq with h | h
  · exact key s h r (hzy.le.trans hr) hsr
  · rw [h, ht0] at hsr
    have : z = r := by exact_mod_cast hsr
    linarith

/-! ### The cumulatives of the restarted word -/

theorem cum_reword_left (a : Stage) (w : Word) (t : ℝ≥0) (r : ℝ) :
    (a.reword w t).cum .left r = ∑ i : Fin w.left.length,
      if |a.toDrive.left w i t - a.W t| ≤ r then w.ρL i else 0 := by
  show (∑ i : Fin (a.reword w t).left.length,
      if |(a.reword w t).xL i| ≤ r then (a.reword w t).ρL i else 0) = _
  simp_rw [N15_1M.xL_rw, N15_1M.ρL_rw]
  exact Fin.sum_congr' (fun i => if |a.toDrive.left w i t - a.W t| ≤ r then w.ρL i else 0)
    N15_1M.length_left_rw

/-- **The adjacent weights at the restart**: `0` on the left, the cumulative up to the met
mark on the right. -/
theorem cum_reword_meet {w : Word} (hw : w.ordered) (a : Stage) (t0 : ℝ≥0)
    (hR0 : ∀ j, a.W t0 ≤ a.toDrive.right w j t0)
    (hmono : Monotone fun j => a.toDrive.right w j t0)
    (hsep : ∀ i j, a.toDrive.left w i t0 - a.W t0 < a.toDrive.right w j t0 - a.W t0)
    (j0 : Fin w.right.length) (hc0 : a.toDrive.right w j0 t0 = a.W t0)
    (hbeyond : ∀ j, w.xR j0 < w.xR j → a.W t0 < a.toDrive.right w j t0)
    (hsolo : ∀ j, w.xR j = w.xR j0 → j = j0) :
    (a.reword w t0).cum .left 0 = 0 ∧
      (a.reword w t0).cum .right 0 = w.cum .right (w.xR j0) := by
  constructor
  · rw [cum_reword_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := hsep i j0
    rw [hc0, sub_self] at h
    rw [if_neg (not_le.2 (abs_pos.2 h.ne))]
  · rw [N15_3.cum_reword_right a w t0 hR0 0, N15_3.cum_right_eq w hw]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (w.xR j) (w.xR j0) with h | h | h
    · have hj : j ≤ j0 := by
        by_contra hn
        exact absurd (hw.2.2.1 (not_le.1 hn).le) (not_le.2 h)
      have h1 := hmono hj
      simp only at h1
      rw [if_pos (by linarith [hR0 j]), if_pos h.le]
    · rw [hsolo j h, if_pos (by rw [hc0, sub_self]), if_pos le_rfl]
    · rw [if_neg (by linarith [hbeyond j h]), if_neg (not_le.2 h)]

/-! ### The access correspondence and the single visit on the right -/

/-- **The single access at the first visit, read on the restarted path** (IG.tex 7228-7230): on
a generated stage of infinite lifetime, if the path restarted at the first visit `t₀` of a
positive point `x` never returns to its start, then the path visits `x` once. -/
def SingleReturn : Prop :=
  ∀ (w : Word) (a : Stage), a.generated → a.toDrive.frozen w → a.W 0 = 0 → a.life = ⊤ →
    ∀ (x : ℝ) (t0 : ℝ≥0), 0 < x → a.η t0 = (x : ℂ) → (∀ s, s < t0 → a.η s ≠ (x : ℂ)) →
      NoReturn (rpath w t0 a) → (Curve.ofRaw (PathMeasurable.raw a)).visits (realPt x) = 1

/-- **The restart data at the first visit, along a run.** For a mark `j0` at `x > 0` alone at its
position, on a generated frozen stage of infinite lifetime visiting `x`, the first visit `t₀` is
positive, is the first meeting of the mark with the driver, and the restarted word has
cumulatives `0` and `w.cum .right x` at `0`. -/
theorem meet_facts {q : ℝ} {w : Word} (hw : w.ordered) {e : Experiment} {X : e.space → Stage}
    {ω : e.space} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => (X ω).W t)
      (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) b
      (X ω).life)
    (hfr : (X ω).toDrive.frozen w) (hg : (X ω).generated) (hl : (X ω).life = ⊤)
    (j0 : Fin w.right.length) (hx : 0 < w.xR j0) (hsolo : ∀ j, w.xR j = w.xR j0 → j = j0)
    {t : ℝ≥0} (hvis : (X ω).η t = (w.xR j0 : ℂ)) :
    ∃ t0 : ℝ≥0, 0 < t0 ∧ (X ω).η t0 = (w.xR j0 : ℂ) ∧
      (∀ s, s < t0 → (X ω).η s ≠ (w.xR j0 : ℂ)) ∧ meetT w j0 X ω = t0 ∧
      ((X ω).reword w t0).cum .left 0 = 0 ∧
      ((X ω).reword w t0).cum .right 0 = w.cum .right (w.xR j0) := by
  set a := X ω with ha
  have hW : Continuous a.W := hfr.1
  have hV : ∀ s i, Continuous (a.V s i) := hfr.2.1
  have hw0 : a.W 0 = 0 := hp.1
  have hlt : ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life := fun v => by rw [hl]; exact ENNReal.coe_lt_top
  obtain ⟨t0, -, ht0, hmin, hsw⟩ := N15_3.first_visit_swallows hW hw0 hg hl hx hvis
  have ht0pos : 0 < t0 := pos_iff_ne_zero.2 hsw.1
  obtain ⟨hc0, hb0⟩ := contact_at hp hW (hV .right j0) hx (hlt t0) hsw
  have hgood := N15_3Strong.goodStart_of_path hp ht0pos (hlt t0)
  have hR0 : ∀ j, a.W t0 ≤ a.toDrive.right w j t0 := fun j => hp.2.2.2.2.2.2.2.2.1 t0 (hlt t0) j
  have hmono : Monotone fun j => a.toDrive.right w j t0 := hp.2.2.2.2.2.2.2.2.2.1 t0 (hlt t0)
  have hbeyond : ∀ j, w.xR j0 < w.xR j → a.W t0 < a.toDrive.right w j t0 := fun j hj =>
    gap_pos_at hp hW (hV .right j) (hx.trans hj) (hlt t0)
      (exposed_beyond hW hw0 hg hl hx ht0 hmin hj)
  obtain ⟨hcl, hcr⟩ := cum_reword_meet hw a t0 hR0 hmono (fun i j => hgood.2 i j) j0 hc0
    hbeyond hsolo
  refine ⟨t0, ht0pos, ht0, hmin, ?_, hcl, hcr⟩
  exact firstMeet_eq (hlt t0) hc0.le hb0

/-- **The single visit on the right.** A positive point `x` of no mark, with cumulative
`w.cum .right x ∈ (-2, crit K]`, visited almost surely by a chord ending at the target, is
visited once almost surely, given Lemma bandcontacts and the access correspondence. -/
theorem visit_right {K : ℝ} (hK : narrow K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {x : ℝ} (hx0 : 0 < x)
    (hfree : ∀ i, w.xR i ≠ x) (hcum : w.cum .right x ∈ Ioc (-2) (crit K))
    (hvis : ∀ᵐ c ∂chordal K w, x ∈ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hSR : SingleReturn) :
    ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨n, hn, hlo, hhi⟩ := N15_3.exists_split hw.2.2.1 x
  have hw₂ := N15_3.ordered_insR hw hn hx0.le hlo (fun i h => (hhi i h).le)
  have hch := N15_3.chordal_insR hK0 hw hn hx0.le hlo (fun i h => (hhi i h).le)
  set w₂ := N15_3.insR w n x with hw₂def
  set j0 : Fin w₂.right.length := ⟨n, by rw [← N15_3.len_insR hn]; omega⟩ with hj0def
  have hj0 : w₂.xR j0 = x := N15_3.xR_ins_self hn x
  have hsolo : ∀ j, w₂.xR j = w₂.xR j0 → j = j0 := by
    intro j hj
    rcases N15_3.idx_insR hn x j with h | ⟨i, rfl⟩
    · exact h
    · rw [N15_3.xR_skip hn, hj0] at hj
      exact absurd hj (hfree i)
  have hcum₂ : w₂.cum .right (w₂.xR j0) = w.cum .right x := by
    rw [hj0]
    exact N15_3.cum_insR w hn x .right x
  rw [← hch] at hc hvis ⊢
  obtain ⟨ν, e, X, hR, -, -⟩ := StageLaw.exists_isStageLaw hK0 hw₂
  have hpm : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hR.1
  rw [N6_3.chordal_eq_raw hK0 hw₂ hR] at hc hvis ⊢
  rw [ae_map_iff hpm.aemeasurable N15_3.measurableSet_finish_pole] at hc
  rw [ae_map_iff (p := fun c : Curve => x ∈ c.realTrace) hpm.aemeasurable
    (N15_3.measurableSet_mem_trace' (realPt x))] at hvis
  rw [ae_map_iff hpm.aemeasurable (measurableSet_visits_one _)]
  obtain ⟨F, Bm, hEv⟩ := hR.2.1
  set Q : Word → Prop := fun w' => ∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K) with hQdef
  have hQv : ∀ (a : Stage) (t0 : ℝ≥0), (a.reword w₂ t0).cum .left 0 = 0 →
      (a.reword w₂ t0).cum .right 0 = w₂.cum .right (w₂.xR j0) → Q (a.reword w₂ t0) := by
    intro a t0 hl hr s
    have havoid : (0 : ℝ) < avoid K := by unfold avoid; linarith [hK.1]
    cases s with
    | left => rw [hl]; exact ⟨by norm_num, havoid⟩
    | right =>
      rw [hr, hcum₂]
      refine ⟨hcum.1, lt_of_le_of_lt hcum.2 ?_⟩
      unfold crit avoid
      linarith
  -- the good set
  have hgood : ∀ᵐ ω ∂e.law, ∃ t0 : ℝ≥0, 0 < t0 ∧ (X ω).η t0 = (x : ℂ) ∧
      (∀ s, s < t0 → (X ω).η s ≠ (x : ℂ)) ∧ meetT w₂ j0 X ω = t0 ∧ Q ((X ω).reword w₂ t0) ∧
      (X ω).generated ∧ (X ω).toDrive.frozen w₂ ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤ := by
    filter_upwards [hR.2.2, hEv.2.2.2.2.2, hc, hvis] with ω hfg hp hfin hv
    obtain ⟨hfr, hg⟩ := hfg
    have hl := N15_3.life_of_finish hg hfin
    obtain ⟨t, ht⟩ := N15_3.time_of_visit hg hl hv
    rw [← hj0] at ht
    obtain ⟨t0, hpos, ht0, hmin, hmeet, hcl, hcr⟩ :=
      meet_facts hw₂ hp hfr hg hl j0 (by rw [hj0]; exact hx0) hsolo ht
    rw [hj0] at ht0 hmin
    exact ⟨t0, hpos, ht0, hmin, hmeet, hQv _ _ hcl hcr, hg, hfr, hp.1, hl⟩
  have hM := ae_rpath_meet hK0 hR j0 Q measurableSet_noReturn
    (fun w' hw' hq => (hband w' hw' hq).mono fun c hc => noReturn_of_times hc) (by
      filter_upwards [hgood] with ω h t0 ht0 _ _
      obtain ⟨t1, -, -, -, hmeet, hq, -⟩ := h
      have : t1 = t0 := by exact_mod_cast hmeet.symm.trans ht0
      rw [← this]
      exact hq)
  filter_upwards [hgood, hM] with ω h hm
  obtain ⟨t0, hpos, ht0, hmin, hmeet, -, hg, hfr, hw0, hl⟩ := h
  have hlt : (t0 : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
  exact hSR w₂ (X ω) hg hfr hw0 hl x t0 hx0 ht0 hmin (hm t0 hmeet hpos hlt)

end IGBlueprint.Lib.N15_3H
