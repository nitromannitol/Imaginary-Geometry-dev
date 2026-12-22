import IGBlueprint.Lib.N8_1_Dilation
import IGBlueprint.Lib.N8_1_Common
import IGBlueprint.Lib.N8_1_Remainder
import IGBlueprint.Lib.N8_1_Screen
import IGBlueprint.Lib.StrongMarkovLive
import IGBlueprint.Lib.N8_1_Coordinate
import IGBlueprint.Updates
import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.Koebe
import IGBlueprint.S04Path
import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N2_7Life
import IGBlueprint.Lib.N4_4
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N4_5ObservableMean
import IGBlueprint.Lib.N4_5ZK
import IGBlueprint.Lib.N6_3Box
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N61_1S
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N62_4ProbeEvent
import InteractingSLE.Spec.Supplement.GW4LeafConn

/-!
# Node 8.1, the word clause

`n8_1_clause1` is the first clause of the frozen `n8_1`: for `ordinary k`, `Moving w v` and
`AllowedSplits k w v` there are couplings of the two stage laws that align with high probability.

The steps are:

1. `stageLaw` commutes with dilation (`N61_1.wdil`, `N61_1.sdil`), and two simple stages with the
   same curve align after this change of scale.
2. Under `stageLaw k w` a separated nonzero mark is visited only at the terminal endpoint
   (`ae_separated_hit_only_at_endPoint`).
3. The law `chordal k w` splits into finitely many terminal hit labels. On each label, `n6_1` and
   `N6_3Box.stopped_restrict` compare the two laws inside boxes avoiding the other marks.
4. The common parts of the compared laws are coupled (`infMeasure`,
   `exists_coupling_extending`), and the box radius tends to zero along a diagonal sequence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
attribute [local instance] IGBlueprint.Lib.PathMeasurable.sph_borel

open IGBlueprint InteractingSLE IGBlueprint.Lib

/-- A force-point integral equation, reflected through the origin. -/
theorem negPath_eq {V W : ℝ≥0 → ℝ} {y x : ℝ} {v : ℝ≥0}
    (h : V v = y + ∫ s in (0 : ℝ)..v, 2 / (V s.toNNReal - W s.toNNReal)) (hy : y = x) :
    -(V v) = -x + ∫ s in (0 : ℝ)..v, 2 / (-(V s.toNNReal) - -(W s.toNNReal)) := by
  rw [h, hy, neg_add, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  show -(2 / (V u.toNNReal - W u.toNNReal)) = 2 / (-(V u.toNNReal) - -(W u.toNNReal))
  rw [neg_sub_neg, ← neg_sub (V u.toNNReal), div_neg]

theorem negPath_int {V W : ℝ≥0 → ℝ} {t : ℝ}
    (h : IntervalIntegrable (fun s : ℝ => (W s.toNNReal - V s.toNNReal)⁻¹) volume 0 t) :
    IntervalIntegrable (fun s : ℝ => 2 / (-(V s.toNNReal) - -(W s.toNNReal))) volume 0 t := by
  have e : (fun s : ℝ => 2 / (-(V s.toNNReal) - -(W s.toNNReal))) =
      fun s : ℝ => 2 * (W s.toNNReal - V s.toNNReal)⁻¹ := by
    funext s; rw [neg_sub_neg, div_eq_mul_inv]
  rw [e]; exact h.const_mul 2

theorem path_int {V W : ℝ≥0 → ℝ} {t : ℝ}
    (h : IntervalIntegrable (fun s : ℝ => (W s.toNNReal - V s.toNNReal)⁻¹) volume 0 t) :
    IntervalIntegrable (fun s : ℝ => 2 / (V s.toNNReal - W s.toNNReal)) volume 0 t := by
  have e : (fun s : ℝ => 2 / (V s.toNNReal - W s.toNNReal)) =
      fun s : ℝ => (-2) * (W s.toNNReal - V s.toNNReal)⁻¹ := by
    funext s
    rw [← neg_sub (W s.toNNReal), div_neg, div_eq_mul_inv, neg_mul]
  rw [e]; exact h.const_mul (-2)

/-- A separated nonzero mark `x ∈ w.marks \ {0}` can ONLY be visited by `a ~ stageLaw k w`
at the terminal endpoint `a.life < ⊤ ∧ a.endPoint = realPt x`! -/
theorem ae_separated_hit_only_at_endPoint {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w,
      ∀ x ∈ w.marks, x ≠ 0 → realPt x ∈ a.path.trace →
        a.life < ⊤ ∧ a.endPoint = realPt x := by
  have hμ : IsStageLaw k w (stageLaw k w) := N2_6.isStageLaw_stageLaw hk.1 hw.1
  have hfin : (w.marks \ {0}).Finite := by
    have hm_sub : w.marks ⊆
        (insert (0 : ℝ) (w.left.map Prod.fst ++ w.right.map Prod.fst).toFinset : Finset ℝ) := by
      intro x hx
      rw [Finset.coe_insert]
      rcases hx with h | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl h
      all_goals refine Or.inr ?_
      · exact List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map.2 ⟨w.left.get i, List.get_mem _ _, rfl⟩))
      · exact List.mem_toFinset.2 (List.mem_append_right _ (List.mem_map.2 ⟨w.right.get j, List.get_mem _ _, rfl⟩))
    exact (Finset.finite_toSet _).subset (diff_subset.trans hm_sub)
  have hper : ∀ x ∈ w.marks \ {0}, ∀ᵐ a ∂stageLaw k w,
      realPt x ∈ a.path.trace → a.life < ⊤ ∧ a.endPoint = realPt x := by
    intro x ⟨hx_m, hx0⟩
    have hx_ne : x ≠ 0 := hx0
    -- Identify the side `s` containing `x`: left marks are `< 0`, right marks are `> 0`.
    have hside_ex : ∃ s : Side, x ∈ w.sites s ∧ x ∈ s.ray := by
      rcases hx_m with h | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact absurd h hx_ne
      · refine ⟨.left, ⟨w.ρL i, List.get_mem _ _⟩, ?_⟩
        have hle : w.xL i ≤ 0 := hw.1.2.1 i
        have hlt : w.xL i < 0 := lt_of_le_of_ne hle hx_ne
        show 0 < (-1 : ℝ) * w.xL i; linarith
      · refine ⟨.right, ⟨w.ρR j, List.get_mem _ _⟩, ?_⟩
        have hge : 0 ≤ w.xR j := hw.1.2.2.2 j
        have hgt : 0 < w.xR j := lt_of_le_of_ne hge hx_ne.symm
        show 0 < (1 : ℝ) * w.xR j; linarith
    obtain ⟨s, hx_site, hxs⟩ := hside_ex
    have htrace_m : MeasurableSet {a : Stage | realPt x ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace} :=
      (N4_1.measurableSet_disjoint_trace (isCompact_singleton (x := realPt x))).compl.preimage
        PathMeasurable.measurable_path' |>.congr (by ext a; simp [Set.disjoint_singleton_right])
    by_cases hcrit : crit k < w.cum s |x|
    · -- Case 1: `crit k < w.cum s |x|`. `N4_4` directly proves `∀ t ≤ a.life, a.η t ≠ x`!
      have hruns : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
          ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ) := fun e X hR => by
        by_cases hcov : ∃ y ∈ w.sites s, |y| < |x|
        · exact N4_4.ae_ne_of_runs_covered hk hw.1 hx_site hxs hcov hcrit hR
        · exact N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hk.1 hw.1 hxs hcov hcrit hR
      obtain ⟨e, X, hR, hXa, hlaw⟩ := hμ
      have hae : ∀ᵐ a ∂stageLaw k w, a ∈ PathMeasurable.good ∧
          realPt x ∉ (Curve.ofRaw (PathMeasurable.raw a)).trace := by
        have htr : MeasurableSet {a : Stage | a ∈ PathMeasurable.good ∧
            realPt x ∉ (Curve.ofRaw (PathMeasurable.raw a)).trace} :=
          PathMeasurable.measurableSet_good.inter htrace_m.compl
        rw [← hlaw, ae_map_iff hXa htr]
        filter_upwards [hruns e X hR, hR.2.2] with ω hne hω
        have hg := PathMeasurable.good_of_generated hω.2
        refine ⟨hg, fun hhit => ?_⟩
        rw [N15_3G1Cut.trace_ofRaw] at hhit
        obtain ⟨v, hv⟩ := hhit
        rw [PathMeasurable.raw_apply, if_pos hg] at hv
        unfold Stage.fromTime at hv
        split_ifs at hv with hv1
        · by_cases htl : ((((v : ℝ) / (1 - (v : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ (X ω).life
          · exact hne _ htl (OnePoint.coe_injective hv)
          · have htop : (X ω).life ≠ ⊤ := fun h => htl (h ▸ le_top)
            rw [hω.2.2.2.1 _ (le_of_not_ge htl)] at hv
            exact hne _ (ENNReal.coe_toNNReal htop).le (OnePoint.coe_injective hv)
        · by_cases htop : (X ω).life = ⊤
          · simp [Stage.endPoint, htop, pole, realPt, pt] at hv
          · simp only [Stage.endPoint, htop, ↓reduceIte] at hv
            exact hne (X ω).life.toNNReal (ENNReal.coe_toNNReal htop).le (OnePoint.coe_injective hv)
      filter_upwards [hae] with a ha hhit
      rw [PathMeasurable.path_eq_raw ha.1] at hhit
      exact absurd hhit ha.2
    · -- Case 2: `w.cum s |x| ≤ crit k ≤ -2`. Visiting `x` strictly before `a.life` forces
      -- `ForceWord.ThresholdCondition` at the first visit `t₀ < a.life`, contradicting `not_threshold`.
      have hcum_le : w.cum s |x| ≤ -2 := by
        have : w.cum s |x| ≤ k / 2 - 4 := not_lt.1 hcrit
        linarith [hk.2]
      -- Prove the exact measurable event `{a | realPt x ∈ a.path.trace → a.life < ⊤ ∧ a.endPoint = realPt x}`
      -- directly via `ae_map_iff` from `hR : Runs k w e.law X`.
      obtain ⟨e, X, hR, hXa, hlaw⟩ := hμ
      have hE_meas : MeasurableSet {a : Stage | a ∈ PathMeasurable.good ∧
          (realPt x ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace →
            a.life < ⊤ ∧ PathMeasurable.endPt a = realPt x)} := by
        have hlife_m : MeasurableSet {a : Stage | a.life < ⊤} :=
          measurableSet_lt (N2_3.measurable_drive_life.comp N2_3.measurable_toDrive) measurable_const
        have hend_m : MeasurableSet {a : Stage | PathMeasurable.endPt a = realPt x} :=
          PathMeasurable.measurable_endPt (measurableSet_singleton _)
        have himp : {a : Stage | realPt x ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace →
              a.life < ⊤ ∧ PathMeasurable.endPt a = realPt x} =
            {a : Stage | realPt x ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace}ᶜ ∪
              ({a : Stage | a.life < ⊤} ∩ {a : Stage | PathMeasurable.endPt a = realPt x}) := by
          ext a; simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff, imp_iff_not_or]
        exact PathMeasurable.measurableSet_good.inter
          (by
            have h := htrace_m.compl.union (hlife_m.inter hend_m)
            rw [← himp] at h
            exact h)
      have hae_E : ∀ᵐ a ∂stageLaw k w, a ∈ PathMeasurable.good ∧
          (realPt x ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace →
            a.life < ⊤ ∧ PathMeasurable.endPt a = realPt x) := by
        rw [← hlaw, ae_map_iff hXa hE_meas]
        have hcontact := N2_7Life.ae_contact hR
        obtain ⟨_, ⟨F, B, hEv⟩, hae_fg⟩ := hR
        filter_upwards [hae_fg, hEv.2.2.2.2.2, hcontact] with ω ⟨hfr, hgen⟩ hpath_ev hcont
        set a := X ω
        have hgood := PathMeasurable.good_of_generated hgen
        have hηc := N2_5.continuous_eta_of_generated hgen
        refine ⟨hgood, fun hhit => ?_⟩
        rw [PathMeasurable.endPt_eq hηc]
        by_contra hnot
        -- Extract `t < a.life` with `a.η t = (x : ℂ)`.
        rw [N15_3G1Cut.trace_ofRaw] at hhit
        obtain ⟨v, hv⟩ := hhit
        rw [PathMeasurable.raw_apply, if_pos hgood] at hv
        unfold Stage.fromTime at hv
        split_ifs at hv with hv1
        swap
        · by_cases htop : a.life = ⊤
          · simp [Stage.endPoint, htop, pole, realPt, pt] at hv
          · exact hnot ⟨lt_top_iff_ne_top.2 htop, hv⟩
        have hvx : a.η (((v : ℝ) / (1 - (v : ℝ))).toNNReal) = (x : ℂ) := OnePoint.coe_injective hv
        obtain ⟨t, ht_lt, ht_eq⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.η t = (x : ℂ) := by
          by_cases htl : ((((v : ℝ) / (1 - (v : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life
          · exact ⟨_, htl, hvx⟩
          · exfalso
            have hle := le_of_not_gt htl
            have htop : a.life ≠ ⊤ := fun h => by
              rw [h] at hle; exact ENNReal.coe_ne_top (top_le_iff.1 hle)
            refine hnot ⟨lt_top_iff_ne_top.2 htop, ?_⟩
            rw [hgen.2.2.1 _ hle] at hvx
            simp only [Stage.endPoint, htop, ↓reduceIte, hvx]
            rfl
        -- Take first visit `t₀ := sInf {r | a.η r = x} ≤ t < a.life`.
        set t₀ := sInf {r : ℝ≥0 | a.η r = (x : ℂ)}
        have ht₀_le : t₀ ≤ t := csInf_le (OrderBot.bddBelow _) ht_eq
        have ht₀_lt : (t₀ : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht₀_le) ht_lt
        have ht₀_eq : a.η t₀ = (x : ℂ) := (isClosed_eq hηc continuous_const).csInf_mem ⟨t, ht_eq⟩ (OrderBot.bddBelow _)
        have hmin : ∀ r < t₀, a.η r ≠ (x : ℂ) := fun r hr hrx => not_le.2 hr (csInf_le (OrderBot.bddBelow _) hrx)
        have hW : Continuous a.W := hfr.1
        have hW0 : a.W 0 = 0 := hpath_ev.isForcePath.w_zero
        have hnot_thr := hpath_ev.isForcePath.not_threshold ht₀_lt
        apply hnot_thr
        -- Split by side `s`: show `{i | V_i(t₀) = W(t₀)} = {i | |x_i| ≤ |x|}`.
        cases s with
        | right =>
          right
          have hxpos : 0 < x := by simpa [Side.ray, Side.sign] using hxs
          -- First: `¬ a.toDrive.exposed x t₀` (by `N4_5ZK.not_alive_lt` + `exposed_extend`).
          have hnot_exp : ¬ a.toDrive.exposed x t₀ := fun hex => by
            obtain ⟨u, hu, hexu⟩ := N2_7Life.exposed_extend a.toDrive hW (by rw [hW0]; exact hxpos) hex
            obtain ⟨u', hu'gt, hu'lt⟩ := exists_between (show t₀ < min u (if h : a.life = ⊤ then u else a.life.toNNReal) by
              split_ifs with htop
              · simp [hu]
              · exact lt_min hu (ENNReal.coe_lt_coe.1 (by rwa [ENNReal.coe_toNNReal htop])))
            have hu'_lt_life : (u' : ℝ≥0∞) < a.life := by
              split_ifs at hu'lt with htop
              · rw [htop]; exact ENNReal.coe_lt_top
              · exact (ENNReal.coe_lt_coe.2 (lt_of_lt_of_le hu'lt (min_le_right _ _))).trans_eq (ENNReal.coe_toNNReal htop)
            have hex_u' : a.toDrive.exposed x u' := N2_6.exposed_mono a.toDrive hexu (le_of_lt (lt_of_lt_of_le hu'lt (min_le_left _ _)))
            exact N4_5ZK.not_alive_lt hgen (hW.comp continuous_real_toNNReal) hW0 hu'gt hu'_lt_life ht₀_eq hex_u'
          -- Second: `a.toDrive.swallows x t₀` (since no earlier time `v < t₀` can swallow `x` by `trace_ne_of_real_swallowed_lt`).
          have hsw_x : a.toDrive.swallows x t₀ := by
            have ht₀_ne : t₀ ≠ 0 := fun h0 => by
              rw [h0, hgen.1.1] at ht₀_eq; exact hxpos.ne' (by exact_mod_cast ht₀_eq.symm)
            refine ⟨ht₀_ne, ht₀_lt.le, hnot_exp, fun v hv => ?_⟩
            by_contra hn
            obtain ⟨s', hs', r, hr, hsr⟩ := N4_5ZK.exists_visit_lt hgen.1 hW hW0 hxpos
              ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) hn
            have hs'_lt : s' < t₀ := lt_of_le_of_lt hs' hv
            have hr_gt : x < r := lt_of_le_of_ne hr fun hEq => hmin s' hs'_lt (hEq ▸ hsr)
            exact trace_ne_of_real_swallowed_lt hW hW0 hgen.1 ht₀_lt hsr (Or.inr ⟨hxpos, hr_gt⟩)
              (fun u hu => hmin u (lt_of_le_of_lt hu hs'_lt)) ht₀_eq
          -- Third: every `j` with `w.xR j ≤ x` has `V_j(t₀) = W(t₀)` (by `hcont` at `j₀` + ordering).
          obtain ⟨ρ₀, hρ₀⟩ := hx_site
          obtain ⟨j₀, hj₀⟩ := List.mem_iff_get.1 hρ₀
          have hxj₀ : w.xR j₀ = x := by show ((w.atSide .right).get j₀).1 = x; rw [hj₀]
          have hVj₀ : a.toDrive.right w j₀ t₀ = a.W t₀ := (hcont j₀ (hxj₀.symm ▸ hxpos) t₀ (hxj₀.symm ▸ hsw_x)).1
          have hfilter : Finset.univ.filter (fun j : Fin w.right.length => a.toDrive.right w j t₀ = a.W t₀) =
              Finset.univ.filter (fun j : Fin w.right.length => w.xR j ≤ x) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hVj
              by_contra hgt; push_neg at hgt
              -- `x < w.xR j`, so `w.xR j` is still exposed at `t₀` (same `trace_ne_of_real_swallowed_lt`).
              have hex_j : a.toDrive.exposed (w.xR j) t₀ := by
                by_contra hn
                obtain ⟨s', hs', r, hr, hsr⟩ := N4_5ZK.exists_visit_lt hgen.1 hW hW0 (hxpos.trans hgt) ht₀_lt hn
                have hr_gt : x < r := hgt.trans_le hr
                have hs'_lt : s' < t₀ := lt_of_le_of_ne hs' fun hEq => by
                  rw [hEq, ht₀_eq] at hsr; exact hr_gt.ne' (by exact_mod_cast hsr.symm)
                exact trace_ne_of_real_swallowed_lt hW hW0 hgen.1 ht₀_lt hsr (Or.inr ⟨hxpos, hr_gt⟩)
                  (fun u hu => hmin u (lt_of_le_of_lt hu hs'_lt)) ht₀_eq
              -- Contradicts `not_exposed_of_contact_local`.
              have hfp_j := hpath_ev.isForcePath
              exact N2_7Contact.not_exposed_of_contact_local a.toDrive hW hW0 (hfr.2.1 .right j.val)
                (hxpos.trans hgt) (hfp_j.vR_zero j)
                (fun u hu => hfp_j.vR_eq ((ENNReal.coe_le_coe.2 hu).trans_lt ht₀_lt) j)
                (path_int (hfp_j.integrable_gapR ht₀_lt j)) hVj hex_j
            · intro hle
              have hj_le : a.toDrive.right w j t₀ ≤ a.toDrive.right w j₀ t₀ := by
                rcases le_or_gt j j₀ with hij | hji
                · exact hpath_ev.isForcePath.monotone_vR ht₀_lt hij
                · -- `j > j₀` yet `w.xR j ≤ w.xR j₀`, so `w.xR j = w.xR j₀ = x`; same contact `hcont j`!
                  have heq_x : w.xR j = x := le_antisymm hle (hxj₀ ▸ hw.1.2.2.1 hji.le)
                  have h1 : a.toDrive.right w j t₀ = a.W t₀ :=
                    (hcont j (heq_x.symm ▸ hxpos) t₀ (heq_x.symm ▸ hsw_x)).1
                  rw [h1, hVj₀]
              exact le_antisymm (hj_le.trans hVj₀.le) (hpath_ev.isForcePath.w_le_vR ht₀_lt j)
          have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin w.right.length => w.xR j ≤ x), w.ρR j =
              w.cum .right |x| := by
            rw [abs_of_pos hxpos, Word.cum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            have habs : |(w.right.get j).1| = (w.right.get j).1 := abs_of_nonneg (hw.1.2.2.2 j)
            show (if (w.right.get j).1 ≤ x then (w.right.get j).2 else 0) =
              (if |(w.right.get j).1| ≤ x then (w.right.get j).2 else 0)
            simp only [habs]
          refine le_of_eq_of_le (Finset.sum_congr ?_ fun _ _ => rfl) (hsum_eq.trans_le hcum_le)
          ext j
          have := Finset.ext_iff.1 hfilter j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
          exact this
        | left =>
          left
          have hxneg : x < 0 := by have : 0 < (-1 : ℝ) * x := hxs; linarith
          -- Mirror to the right side using `N15_2.negDrive` and `InteractingSLE.LP.isGeneratingTrace_reflect`.
          have hγR := InteractingSLE.LP.isGeneratingTrace_reflect hgen.1
          have hnot_exp : ¬ a.toDrive.exposed x t₀ := fun hex => by
            have hexR := (N15_2.exposed_negDrive a.toDrive x t₀).2 hex
            obtain ⟨u, hu, hexu⟩ := N2_7Life.exposed_extend (N15_2.negDrive a.toDrive) (Continuous.neg hW)
              (by simp [N15_2.negDrive, hW0]; linarith) hexR
            obtain ⟨u', hu'gt, hu'lt⟩ := exists_between (show t₀ < min u (if h : a.life = ⊤ then u else a.life.toNNReal) by
              split_ifs with htop
              · simp [hu]
              · exact lt_min hu (ENNReal.coe_lt_coe.1 (by rwa [ENNReal.coe_toNNReal htop])))
            have hu'_lt_life : (u' : ℝ≥0∞) < a.life := by
              split_ifs at hu'lt with htop
              · rw [htop]; exact ENNReal.coe_lt_top
              · exact (ENNReal.coe_lt_coe.2 (lt_of_lt_of_le hu'lt (min_le_right _ _))).trans_eq (ENNReal.coe_toNNReal htop)
            have hex_u' := N2_6.exposed_mono (N15_2.negDrive a.toDrive) hexu (le_of_lt (lt_of_lt_of_le hu'lt (min_le_left _ _)))
            have hneg_stage : (⟨N15_2.negDrive a.toDrive, fun r => InteractingSLE.LP.reflectC (a.η r)⟩ : Stage).generated :=
              ⟨hγR, fun r hr => by simpa [InteractingSLE.LP.reflectC] using hgen.2.1 r hr,
               fun r hr => congrArg InteractingSLE.LP.reflectC (hgen.2.2.1 r hr),
               fun htop => by
                 have h1 : Tendsto a.η atTop (cocompact ℂ) := by
                   rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
                   exact tendsto_comap_iff.2 (hgen.2.2.2 htop)
                 have hco : Tendsto InteractingSLE.LP.reflectC (cocompact ℂ) (cocompact ℂ) := by
                   rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
                   have h1' : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop :=
                     tendsto_norm_atTop_iff_cobounded.2 tendsto_id
                   exact h1'.congr fun z => by simp [InteractingSLE.LP.reflectC]
                 have h2 : Tendsto (fun r => InteractingSLE.LP.reflectC (a.η r)) atTop (coclosedCompact ℂ) := by
                   rw [Filter.coclosedCompact_eq_cocompact]; exact hco.comp h1
                 exact OnePoint.tendsto_coe_infty.comp h2⟩
            exact N4_5ZK.not_alive_lt hneg_stage ((Continuous.neg hW).comp continuous_real_toNNReal) (by simp [N15_2.negDrive, hW0])
              hu'gt hu'_lt_life (by simp [InteractingSLE.LP.reflectC, ht₀_eq]) hex_u'
          have hsw_x : a.toDrive.swallows x t₀ := by
            have ht₀_ne : t₀ ≠ 0 := fun h0 => by
              rw [h0, hgen.1.1] at ht₀_eq; exact hxneg.ne (by exact_mod_cast ht₀_eq.symm)
            refine ⟨ht₀_ne, ht₀_lt.le, hnot_exp, fun v hv => ?_⟩
            by_contra hn
            have hnR : ¬ (N15_2.negDrive a.toDrive).exposed (-x) v := fun h =>
              hn ((N15_2.exposed_negDrive a.toDrive x v).1 h)
            obtain ⟨s', hs', r, hr, hsr⟩ := N4_5ZK.exists_visit_lt hγR (Continuous.neg hW) (by simp [N15_2.negDrive, hW0]) (neg_pos.2 hxneg)
              ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) hnR
            have hsr' : a.η s' = ((-r : ℝ) : ℂ) := by
              have := congrArg InteractingSLE.LP.reflectC hsr
              rw [InteractingSLE.LP.reflectC_reflectC] at this; simpa [InteractingSLE.LP.reflectC] using this
            have hs'_lt : s' < t₀ := lt_of_le_of_lt hs' hv
            have hr_lt : -r < x := lt_of_le_of_ne (by linarith) fun hEq => hmin s' hs'_lt (hEq ▸ hsr')
            exact trace_ne_of_real_swallowed_lt hW hW0 hgen.1 ht₀_lt hsr' (Or.inl ⟨hr_lt, hxneg⟩)
              (fun u hu => hmin u (lt_of_le_of_lt hu hs'_lt)) ht₀_eq
          obtain ⟨ρ₀, hρ₀⟩ := hx_site
          obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.1 hρ₀
          have hxi₀ : w.xL i₀ = x := by show ((w.atSide .left).get i₀).1 = x; rw [hi₀]
          -- Left contact via `N2_7Contact.contact_of_swallows` / `N2_7Life.contact_of_swallows_lt` on `negDrive`.
          have hVi₀ : a.toDrive.left w i₀ t₀ = a.W t₀ := by
            have hfp := hpath_ev.isForcePath
            have hswR : (N15_2.negDrive a.toDrive).swallows (-x) t₀ := by
              refine ⟨hsw_x.1, hsw_x.2.1, fun h => hsw_x.2.2.1 ((N15_2.exposed_negDrive _ _ _).1 h),
                fun v hv => (N15_2.exposed_negDrive _ _ _).2 (hsw_x.2.2.2 v hv)⟩
            have hcL := N2_7Life.contact_of_swallows_lt (N15_2.negDrive a.toDrive) (Continuous.neg hW)
              (by simp [N15_2.negDrive, hW0]) (hfr.2.1 .left i₀.val).neg (neg_pos.2 hxneg)
              (congrArg Neg.neg ((hfp.vL_zero i₀).trans hxi₀))
              (fun v hv => neg_le_neg (hfp.vL_le_w ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) i₀))
              (fun v hv => negPath_eq (hfp.vL_eq ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) i₀) hxi₀)
              (fun v hv => negPath_int (hfp.integrable_gapL ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) i₀))
              hswR
            exact neg_injective hcL.1
          have hfilter : Finset.univ.filter (fun i : Fin w.left.length => a.toDrive.left w i t₀ = a.W t₀) =
              Finset.univ.filter (fun i : Fin w.left.length => x ≤ w.xL i) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hVi
              by_contra hlt; push_neg at hlt
              have hex_i : a.toDrive.exposed (w.xL i) t₀ := by
                by_contra hn
                have hnR : ¬ (N15_2.negDrive a.toDrive).exposed (-w.xL i) t₀ := fun h =>
                  hn ((N15_2.exposed_negDrive a.toDrive (w.xL i) t₀).1 h)
                obtain ⟨s', hs', r, hr, hsr⟩ := N4_5ZK.exists_visit_lt hγR (Continuous.neg hW) (by simp [N15_2.negDrive, hW0])
                  (by linarith) ht₀_lt hnR
                have hsr' : a.η s' = ((-r : ℝ) : ℂ) := by
                  have := congrArg InteractingSLE.LP.reflectC hsr
                  rw [InteractingSLE.LP.reflectC_reflectC] at this; simpa [InteractingSLE.LP.reflectC] using this
                have hr_lt : -r < x := by linarith
                have hs'_lt : s' < t₀ := lt_of_le_of_ne hs' fun hEq => by
                  rw [hEq, ht₀_eq] at hsr'; exact hr_lt.ne (by exact_mod_cast hsr'.symm)
                exact trace_ne_of_real_swallowed_lt hW hW0 hgen.1 ht₀_lt hsr' (Or.inl ⟨hr_lt, hxneg⟩)
                  (fun u hu => hmin u (lt_of_le_of_lt hu hs'_lt)) ht₀_eq
              have hfp := hpath_ev.isForcePath
              exact N2_7Contact.not_exposed_of_contact_local (N15_2.negDrive a.toDrive) (Continuous.neg hW)
                (by simp [N15_2.negDrive, hW0]) (hfr.2.1 .left i.val).neg (by linarith)
                (congrArg Neg.neg (hfp.vL_zero i))
                (fun u hu => negPath_eq (hfp.vL_eq ((ENNReal.coe_le_coe.2 hu).trans_lt ht₀_lt) i) rfl)
                (negPath_int (hfp.integrable_gapL ht₀_lt i))
                (congrArg Neg.neg hVi) ((N15_2.exposed_negDrive _ _ _).2 hex_i)
            · intro hge
              have hi_ge : a.toDrive.left w i₀ t₀ ≤ a.toDrive.left w i t₀ := by
                rcases le_or_gt i i₀ with hij | hji
                · exact hpath_ev.isForcePath.antitone_vL ht₀_lt hij
                · have heq_x : w.xL i = x := le_antisymm (hxi₀ ▸ hw.1.1 hji.le) hge
                  -- Symmetric: same contact at `i` gives `V_i(t₀) = W(t₀) = V_{i₀}(t₀)`.
                  have hfp := hpath_ev.isForcePath
                  have hswR : (N15_2.negDrive a.toDrive).swallows (-x) t₀ :=
                    ⟨hsw_x.1, hsw_x.2.1, fun h => hsw_x.2.2.1 ((N15_2.exposed_negDrive _ _ _).1 h),
                      fun v hv => (N15_2.exposed_negDrive _ _ _).2 (hsw_x.2.2.2 v hv)⟩
                  have hcL := N2_7Life.contact_of_swallows_lt (N15_2.negDrive a.toDrive) (Continuous.neg hW) (by simp [N15_2.negDrive, hW0])
                    (hfr.2.1 .left i.val).neg (neg_pos.2 hxneg)
                    (congrArg Neg.neg ((hfp.vL_zero i).trans heq_x))
                    (fun v hv => neg_le_neg (hfp.vL_le_w ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) i))
                    (fun v hv => negPath_eq (hfp.vL_eq ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) i) heq_x)
                    (fun v hv => negPath_int (hfp.integrable_gapL ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) i))
                    hswR
                  have h1 : a.toDrive.left w i t₀ = a.W t₀ := neg_injective hcL.1
                  rw [h1, hVi₀]
              exact le_antisymm (hpath_ev.isForcePath.vL_le_w ht₀_lt i) (hVi₀.symm.trans_le hi_ge)
          have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin w.left.length => x ≤ w.xL i), w.ρL i =
              w.cum .left |x| := by
            rw [abs_of_neg hxneg, Word.cum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            have habs : |(w.left.get i).1| = -(w.left.get i).1 := abs_of_nonpos (hw.1.2.1 i)
            show (if x ≤ (w.left.get i).1 then (w.left.get i).2 else 0) =
              (if |(w.left.get i).1| ≤ -x then (w.left.get i).2 else 0)
            simp only [habs, neg_le_neg_iff]
          refine le_of_eq_of_le (Finset.sum_congr ?_ fun _ _ => rfl) (hsum_eq.trans_le hcum_le)
          ext i
          have := Finset.ext_iff.1 hfilter i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
          exact this
      filter_upwards [hae_E] with a ⟨hgood, hE⟩ hhit
      have hηc : Continuous a.η := hgood.1
      rw [PathMeasurable.path_eq_raw hgood] at hhit
      have ⟨h1, h2⟩ := hE hhit
      exact ⟨h1, (PathMeasurable.endPt_eq hηc).symm.trans h2⟩
  have hall := (ae_ball_iff hfin.countable).2 hper
  filter_upwards [hall] with a ha x hxm hx0 hhit
  exact ha x ⟨hxm, hx0⟩ hhit

/-- Build a `Boxes` placing equal radius `r` around the distinct real points in a `List ℝ`. -/
def boxesOfList (xs : List ℝ) (r : ℝ) : Boxes where
  n := xs.length
  x := fun i => xs.get i
  r := fun _ => r

theorem boxesOfList_valid {xs : List ℝ} (hnodup : xs.Nodup) (hnz : ∀ x ∈ xs, x ≠ 0)
    {r : ℝ} (hrpos : 0 < r)
    (hr0 : ∀ x ∈ xs, r < |x|)
    (hrsep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 2 * r < |x - y|) :
    (boxesOfList xs r).valid := by
  refine ⟨fun i => ⟨hrpos, hr0 _ (List.get_mem _ _)⟩, fun i j hij => ?_⟩
  have hne : xs.get i ≠ xs.get j := fun h => hij (hnodup.get_inj_iff.1 h)
  have h := hrsep _ (List.get_mem _ _) _ (List.get_mem _ _) hne
  rw [two_mul] at h
  exact h

theorem exists_measurable_alignAt (w v_n : Word) (ε : ℝ) :
    ∃ T : Set (Stage × Stage), MeasurableSet T ∧ (∀ p ∈ T, AlignAt w v_n ε p.1 p.2) ∧
      ∀ a b : Stage, (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) → a.generated →
        (Continuous b.W ∧ ∀ s i, Continuous (b.V s i)) → b.generated →
        AlignAt w v_n ε a b → (a, b) ∈ T := by
  obtain ⟨hW, -, hlife, hη, hbit, -⟩ := N1_1.stage_meas
  haveI : Countable Side := Function.Injective.countable
    (f := fun s : Side => match s with | .left => (0 : ℕ) | .right => 1)
    (by intro a b h; cases a <;> cases b <;> simp_all)
  let P : Set Stage := {a | (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) ∧ a ∈ PathMeasurable.good}
  have hP : MeasurableSet P := by
    refine MeasurableSet.inter ?_ PathMeasurable.measurableSet_good
    have h := measurableSet_eq_fun hbit (measurable_const (a := true))
    simp only [decide_eq_true_eq] at h
    exact h
  let ratio : Side × ℕ → ℝ≥0 := fun q => (position v_n q.1 q.2 / position w q.1 q.2).toNNReal
  let D : Set ℝ≥0 := insert 1 (range ratio)
  have hD : D.Countable := (countable_range ratio).insert 1
  let C : ℝ≥0 → Prop := fun d => 0 < d ∧ |(d : ℝ) - 1| ≤ ε ∧
    ((d : ℝ) = 1 ∨ ∃ s i, position w s i ≠ 0 ∧ (d : ℝ) = position v_n s i / position w s i)
  let U : ℝ≥0 → Set (Stage × Stage) := fun d => {p | C d ∧
    p.2.life = (d : ℝ≥0∞) ^ 2 * p.1.life ∧
    (∀ r : ℚ, (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
      p.2.η (d ^ 2 * (r : ℝ).toNNReal) = (d : ℂ) * p.1.η (r : ℝ).toNNReal ∧
      p.2.W (d ^ 2 * (r : ℝ).toNNReal) = d * p.1.W (r : ℝ).toNNReal) ∧
    ∀ s i, position w s i ≠ 0 →
      (Curve.ofRaw (PathMeasurable.raw p.1)).finish = realPt (position w s i) →
      position v_n s i = (d : ℝ) * position w s i}
  have hU : ∀ d, MeasurableSet (U d) := fun d => by
    have hη1 : ∀ t, Measurable fun p : Stage × Stage => p.1.η t :=
      fun t => ((measurable_pi_apply t).comp hη).comp measurable_fst
    have hη2 : ∀ t, Measurable fun p : Stage × Stage => p.2.η t :=
      fun t => ((measurable_pi_apply t).comp hη).comp measurable_snd
    have hW1 : ∀ t, Measurable fun p : Stage × Stage => p.1.W t :=
      fun t => ((measurable_pi_apply t).comp hW).comp measurable_fst
    have hW2 : ∀ t, Measurable fun p : Stage × Stage => p.2.W t :=
      fun t => ((measurable_pi_apply t).comp hW).comp measurable_snd
    have h2 : MeasurableSet {p : Stage × Stage | p.2.life = (d : ℝ≥0∞) ^ 2 * p.1.life} :=
      measurableSet_eq_fun (hlife.comp measurable_snd) ((hlife.comp measurable_fst).const_mul _)
    have h3 : MeasurableSet {p : Stage × Stage | ∀ r : ℚ,
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
        p.2.η (d ^ 2 * (r : ℝ).toNNReal) = (d : ℂ) * p.1.η (r : ℝ).toNNReal ∧
        p.2.W (d ^ 2 * (r : ℝ).toNNReal) = d * p.1.W (r : ℝ).toNNReal} := by
      rw [setOf_forall]
      refine MeasurableSet.iInter fun r => ?_
      have e : {p : Stage × Stage | (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
          p.2.η (d ^ 2 * (r : ℝ).toNNReal) = (d : ℂ) * p.1.η (r : ℝ).toNNReal ∧
          p.2.W (d ^ 2 * (r : ℝ).toNNReal) = d * p.1.W (r : ℝ).toNNReal} =
          {p : Stage × Stage | (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life}ᶜ ∪
          ({p : Stage × Stage | p.2.η (d ^ 2 * (r : ℝ).toNNReal) = (d : ℂ) * p.1.η (r : ℝ).toNNReal} ∩
           {p : Stage × Stage | p.2.W (d ^ 2 * (r : ℝ).toNNReal) = d * p.1.W (r : ℝ).toNNReal}) := by
        ext p; simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff, imp_iff_not_or]
      rw [e]
      exact (measurableSet_le measurable_const (hlife.comp measurable_fst)).compl.union
        ((measurableSet_eq_fun (hη2 _) ((hη1 _).const_mul _)).inter
          (measurableSet_eq_fun (hW2 _) ((hW1 _).const_mul _)))
    have h4 : MeasurableSet {p : Stage × Stage | ∀ s i, position w s i ≠ 0 →
        (Curve.ofRaw (PathMeasurable.raw p.1)).finish = realPt (position w s i) →
        position v_n s i = (d : ℝ) * position w s i} := by
      have hfin : Measurable fun p : Stage × Stage => (Curve.ofRaw (PathMeasurable.raw p.1)).finish :=
        ((N1_1.measurable_run 1).comp PathMeasurable.measurable_path').comp measurable_fst
      simp only [setOf_forall]
      refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun _ => ?_
      by_cases h : position v_n s i = (d : ℝ) * position w s i
      · simp [h]
      · have e : {p : Stage × Stage | (Curve.ofRaw (PathMeasurable.raw p.1)).finish =
              realPt (position w s i) → position v_n s i = (d : ℝ) * position w s i} =
            {p : Stage × Stage | (Curve.ofRaw (PathMeasurable.raw p.1)).finish =
              realPt (position w s i)}ᶜ := by
          ext p; simp only [mem_setOf_eq, mem_compl_iff, h, imp_false]
        rw [e]
        exact (hfin (measurableSet_singleton _)).compl
    exact (MeasurableSet.const (C d)).inter (h2.inter (h3.inter h4))
  refine ⟨(Prod.fst ⁻¹' P ∩ Prod.snd ⁻¹' P) ∩ ⋃ d ∈ D, U d,
    ((hP.preimage measurable_fst).inter (hP.preimage measurable_snd)).inter
      (MeasurableSet.biUnion hD fun d _ => hU d), ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨⟨hPa, hPb⟩, hmemU⟩
    simp only [mem_iUnion] at hmemU
    obtain ⟨d, _, ⟨hd0, hdε, hdr⟩, hl, hrat, hfin⟩ := hmemU
    refine ⟨d, hd0, hdε, hdr, hl, fun t ht => ?_, fun s i h0 hf => hfin s i h0 ?_⟩
    · have hηa : Continuous a.η := hPa.2.1
      have hηb : Continuous b.η := hPb.2.1
      have hWa : Continuous a.W := hPa.1.1
      have hWb : Continuous b.W := hPb.1.1
      have hclosed : IsClosed {x : ℝ≥0 | b.η (d ^ 2 * x) = (d : ℂ) * a.η x ∧
          b.W (d ^ 2 * x) = d * a.W x} :=
        (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
      have hmem : t ∈ closure {x : ℝ≥0 | x ≤ t ∧ ∃ r : ℚ, x = (r : ℝ).toNNReal} := by
        refine Metric.mem_closure_iff.2 fun e he => ?_
        rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with h0 | h0
        · exact ⟨0, ⟨zero_le, 0, by simp⟩, by rw [← h0, dist_self]; exact he⟩
        · have h1 : max ((t : ℝ) - e) 0 < (t : ℝ) := max_lt (by linarith) (by exact_mod_cast h0)
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h1
          have hr0 : 0 ≤ (r : ℝ) := (le_max_right _ _).trans hr1.le
          refine ⟨(r : ℝ).toNNReal, ⟨Real.toNNReal_le_iff_le_coe.2 hr2.le, r, rfl⟩, ?_⟩
          rw [NNReal.dist_eq, Real.coe_toNNReal _ hr0, abs_of_pos (sub_pos.2 hr2)]
          linarith [(le_max_left ((t : ℝ) - e) 0).trans_lt hr1]
      exact closure_minimal (show {x : ℝ≥0 | x ≤ t ∧ ∃ r : ℚ, x = (r : ℝ).toNNReal} ⊆ _ from fun x hx => by
        obtain ⟨hx, r, hr⟩ := hx
        subst hr
        exact hrat r ((ENNReal.coe_le_coe.2 hx).trans ht)) hclosed hmem
    · rwa [PathMeasurable.path_eq_raw hPa.2] at hf
  · intro a b hVa hga hVb hgb ⟨d, hd0, hdε, hdr, hl, heq, hfin⟩
    have hag := PathMeasurable.good_of_generated hga
    refine ⟨⟨⟨hVa, hag⟩, ⟨hVb, PathMeasurable.good_of_generated hgb⟩⟩, ?_⟩
    simp only [mem_iUnion]
    refine ⟨d, ?_, ⟨hd0, hdε, hdr⟩, hl, fun r hr => heq _ hr,
      fun s i h0 hf => hfin s i h0 (by rwa [PathMeasurable.path_eq_raw hag])⟩
    rcases hdr with h1 | ⟨s, i, -, h⟩
    · exact mem_insert_iff.2 (Or.inl (NNReal.coe_eq_one.1 h1))
    · exact mem_insert_iff.2 (Or.inr ⟨(s, i), by simp only [ratio, ← h, Real.toNNReal_coe]⟩)

theorem AlignAt.toAlign {w v_n : Word} {ε : ℝ} {a b : Stage} (h : AlignAt w v_n ε a b) :
    Align ε a b :=
  let ⟨d, hd, hε, _, hl, hηW, _⟩ := h
  ⟨d, hd, hε, hl, hηW⟩

/-- The smallest strictly increasing sequence built from `R` that dominates it. -/
def diagSeq (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => R 0
  | m + 1 => max (diagSeq R m + 1) (R (m + 1))

/-- A diagonal index: a strictly increasing `N ≥ R` and a map `mOf` with `N (mOf n) ≤ n` once
`N 0 ≤ n` and `m ≤ mOf n` whenever `N m ≤ n`. -/
theorem exists_diag_index (R : ℕ → ℕ) :
    ∃ N mOf : ℕ → ℕ, StrictMono N ∧ (∀ m, R m ≤ N m) ∧
      (∀ n, N 0 ≤ n → N (mOf n) ≤ n) ∧ (∀ m n, N m ≤ n → m ≤ mOf n) := by
  have hN : StrictMono (diagSeq R) := strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  refine ⟨diagSeq R, fun n => Nat.findGreatest (fun m => diagSeq R m ≤ n) n, hN, ?_, ?_, ?_⟩
  · intro m
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  · exact fun n hn => Nat.findGreatest_spec (P := fun m => diagSeq R m ≤ n) (Nat.zero_le n) hn
  · exact fun m n hmn => Nat.le_findGreatest ((hN.id_le m).trans hmn) hmn

set_option maxHeartbeats 8000000 in
/-- Strengthened Clause 1 of `IGBlueprint.n8_1` providing `AlignAt w (v n) (ε n)` on the exact same
coupling `J`. -/
theorem n8_1_clause1_exact {k : ℝ} (hk : ordinary k) {w : Word} {v : ℕ → Word}
    (hm : Moving w v) (has : AllowedSplits k w v) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => AlignAt w (v n) (ε n) p.1 p.2 ∧
        (p.1.life = ⊤ → ∀ q : ℚ, p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
          p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal)) := by
  haveI : IsProbabilityMeasure (stageLaw k w) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hm.1.1)
  haveI : ∀ n, IsProbabilityMeasure (stageLaw k (v n)) := fun n =>
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 (hm.2.1 n).1)
  haveI : IsProbabilityMeasure (chordal k w) :=
    (Measure.isProbabilityMeasure_map_iff (PathMeasurable.aemeasurable_path hk.1 hm.1.1)).2 inferInstance
  -- Uniform `limited N B` bound for `w` and all `v n` (and all dilations `N61_1.wdil _ (v n)`!)
  let N : ℕ := w.left.length + w.right.length
  let B : ℝ := 1 + (w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|)).foldr max 0
  have hBpos : 0 < B := by
    have : 0 ≤ (w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|)).foldr max 0 := by
      clear N B
      induction (w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|)) with
      | nil => exact le_rfl
      | cons a l ih => exact le_trans ih (le_max_right a _)
    linarith
  have hw_lim : w.limited N B := by
    refine ⟨le_rfl, fun s m hm_mem => ?_⟩
    have hmem_all : |m.2| ∈ w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|) := by
      cases s
      · exact List.mem_append_left _ (List.mem_map.2 ⟨m, hm_mem, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨m, hm_mem, rfl⟩)
    have hle_fold : ∀ {a : ℝ} {l : List ℝ}, a ∈ l → a ≤ l.foldr max 0 := by
      intro a l; induction l with
      | nil => intro h; cases h
      | cons b t ih =>
        intro h; rcases List.mem_cons.1 h with rfl | ht
        · exact le_max_left _ _
        · exact (ih ht).trans (le_max_right _ _)
    linarith [hle_fold hmem_all]
  have hlen : ∀ n s, ((v n).atSide s).length = (w.atSide s).length := fun n s => by
    have := congrArg List.length (hm.2.2.1 n s); simpa using this
  have hv_lim : ∀ n, (v n).limited N B := fun n => by
    refine ⟨by rw [show (v n).left.length = w.left.length from hlen n .left,
                   show (v n).right.length = w.right.length from hlen n .right], fun s m hm_mem => ?_⟩
    have hm_snd : m.2 ∈ ((v n).atSide s).map Prod.snd := List.mem_map.2 ⟨m, hm_mem, rfl⟩
    rw [hm.2.2.1 n s, List.mem_map] at hm_snd
    obtain ⟨m₀, hm₀, hm_eq⟩ := hm_snd
    rw [← hm_eq]; exact hw_lim.2 s m₀ hm₀
  obtain ⟨K_dist, _, hK_dist⟩ := IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le
  obtain ⟨C, hCpos, h61⟩ := (IGBlueprint.Lib.N6_1.n6_1_of_distortion k hk.1 hK_dist).2 N B hBpos
  -- Finite set `S_nz` of all nonzero marks of `w`.
  let S_nz : Finset ℝ := (w.left.map Prod.fst ++ w.right.map Prod.fst).toFinset.erase 0
  have hmem_S_nz : ∀ x : ℝ, x ∈ S_nz ↔ x ∈ w.marks ∧ x ≠ 0 := fun x => by
    simp only [S_nz, Finset.mem_erase, List.mem_toFinset, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨hx0, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩
      · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
        exact ⟨Or.inr (Or.inl ⟨i, by show (w.left.get i).1 = p.1; rw [hi]⟩), hx0⟩
      · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hp
        exact ⟨Or.inr (Or.inr ⟨j, by show (w.right.get j).1 = p.1; rw [hj]⟩), hx0⟩
    · rintro ⟨h | ⟨i, rfl⟩ | ⟨j, rfl⟩, hx0⟩
      · exact absurd h hx0
      · exact ⟨hx0, Or.inl ⟨w.left.get i, List.get_mem _ _, rfl⟩⟩
      · exact ⟨hx0, Or.inr ⟨w.right.get j, List.get_mem _ _, rfl⟩⟩
  -- Finite set of allowed hit labels `Λ : Finset (Option ℝ)`.
  let Λ : Finset (Option ℝ) := insert none ((S_nz.filter fun x => ¬ SplitAt w v x).image some)
  -- For each `ℓ ∈ Λ`, pick its moving coordinate `coord ℓ n` and positive scaling factor `d_scale ℓ n → 1`.
  have hcoord_ex : ∀ ℓ : Option ℝ, ℓ ∈ Λ →
      ∃ (d : ℕ → ℝ≥0), (∀ n, 0 < d n) ∧ Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1) ∧
        ∀ x : ℝ, ℓ = some x → ∀ n s i, position w s i = x → position (v n) s i = (d n : ℝ) * x := by
    intro ℓ hℓ
    cases ℓ with
    | none => exact ⟨fun _ => 1, fun _ => one_pos, tendsto_const_nhds, fun _ h => by cases h⟩
    | some x =>
      have hx_filt : x ∈ S_nz ∧ ¬ SplitAt w v x := by
        simpa [Λ] using hℓ
      obtain ⟨hxm, hx0⟩ := (hmem_S_nz x).1 hx_filt.1
      obtain ⟨f, hf_lim, hf_pos, hf_eq⟩ := moving_unsplit_coord hm hx0 hxm hx_filt.2
      refine ⟨fun n => (f n / x).toNNReal, fun n => Real.toNNReal_pos.2 (hf_pos n), ?_, fun x' hxx n s i hpos => ?_⟩
      · have h1 : Tendsto (fun n => f n / x) atTop (𝓝 (x / x)) := hf_lim.div_const x
        rw [div_self hx0] at h1
        refine h1.congr' (Eventually.of_forall fun n => (Real.coe_toNNReal _ (hf_pos n).le).symm)
      · cases Option.some.inj hxx
        rw [Real.coe_toNNReal _ (hf_pos n).le, div_mul_cancel₀ _ hx0]
        exact hf_eq n s i hpos
  choose d_scale hd_pos hd_lim hd_coord using fun ℓ : {ℓ // ℓ ∈ Λ} => hcoord_ex ℓ.1 ℓ.2
  -- Define `dScale ℓ n` for all `ℓ : Option ℝ` (explicitly `1` at `none` and outside `Λ`!)
  let dScale : Option ℝ → ℕ → ℝ≥0 := fun ℓ n => match ℓ with
    | none => 1
    | some x => if h : some x ∈ Λ then d_scale ⟨some x, h⟩ n else 1
  have hdScale_pos : ∀ ℓ n, 0 < dScale ℓ n := fun ℓ n => by
    cases ℓ with
    | none => exact one_pos
    | some x => dsimp only [dScale]; split_ifs with h; exact hd_pos ⟨some x, h⟩ n; exact one_pos
  have hdScale_lim : ∀ ℓ, Tendsto (fun n => (dScale ℓ n : ℝ)) atTop (𝓝 1) := fun ℓ => by
    cases ℓ with
    | none => exact tendsto_const_nhds
    | some x => dsimp only [dScale]; split_ifs with h; exact hd_lim ⟨some x, h⟩; exact tendsto_const_nhds
  -- Uniform error radius `ε n := ∑ ℓ ∈ Λ, |(dScale ℓ n : ℝ) - 1| → 0`.
  let ε : ℕ → ℝ := fun n => ∑ ℓ ∈ Λ, |(dScale ℓ n : ℝ) - 1|
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _ℓ ∈ Λ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum Λ fun ℓ _ => ?_
    have h := ((hdScale_lim ℓ).sub_const (1 : ℝ)).abs
    simpa using h
  have hε_ge : ∀ ℓ ∈ Λ, ∀ n, |(dScale ℓ n : ℝ) - 1| ≤ ε n := fun ℓ hℓ n =>
    Finset.single_le_sum (f := fun ℓ' => |(dScale ℓ' n : ℝ) - 1|) (fun _ _ => abs_nonneg _) hℓ
  -- Rescaled word `wTil ℓ n := N61_1.wdil (dScale ℓ n : ℝ)⁻¹ (v n)`.
  let wTil : Option ℝ → ℕ → Word := fun ℓ n => N61_1.wdil ((dScale ℓ n : ℝ)⁻¹) (v n)
  have hwTil_ready : ∀ ℓ n, (wTil ℓ n).ready := fun ℓ n =>
    wdil_ready (inv_pos.2 (NNReal.coe_pos.2 (hdScale_pos ℓ n))) (hm.2.1 n)
  have hwTil_lim : ∀ ℓ n, (wTil ℓ n).limited N B := fun ℓ n =>
    wdil_limited _ (hv_lim n)
  -- Disjoint measurable partition `E ℓ` of `Curve`.
  let E : Option ℝ → Set Curve := fun ℓ => match ℓ with
    | none => {c : Curve | ∀ x ∈ S_nz, realPt x ∉ c.trace}
    | some x => {c : Curve | c.finish = realPt x}
  have hE_meas : ∀ ℓ, MeasurableSet (E ℓ) := fun ℓ => by
    cases ℓ with
    | none =>
      have : E none = ⋂ x ∈ S_nz, {c : Curve | Disjoint c.trace {realPt x}} := by
        ext c; simp [E, Set.disjoint_singleton_right]
      rw [this]
      exact Finset.measurableSet_biInter S_nz fun x _ => N4_1.measurableSet_disjoint_trace isCompact_singleton
    | some x =>
      exact (N1_1.measurable_run 1) (measurableSet_singleton (realPt _))
  have hE_disj : (Λ : Set (Option ℝ)).PairwiseDisjoint E := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro c hc1 hc2
    cases ℓ₁ with
    | none =>
      cases ℓ₂ with
      | none => exact hne rfl
      | some x₂ =>
        have hx₂ : x₂ ∈ S_nz :=
          (show x₂ ∈ S_nz ∧ ¬SplitAt w v x₂ by simpa [Λ] using hℓ₂).1
        exact hc1 x₂ hx₂ ⟨1, unitInterval.one_mem, hc2⟩
    | some x₁ =>
      cases ℓ₂ with
      | none =>
        have hx₁ : x₁ ∈ S_nz :=
          (show x₁ ∈ S_nz ∧ ¬SplitAt w v x₁ by simpa [Λ] using hℓ₁).1
        exact hc2 x₁ hx₁ ⟨1, unitInterval.one_mem, hc1⟩
      | some x₂ =>
        have hEq : realPt x₁ = realPt x₂ := hc1.symm.trans hc2
        exact hne (congrArg some (Complex.ofReal_injective (OnePoint.coe_injective hEq)))
  -- Almost every `c ~ chordal k w` lies in `⋃ ℓ ∈ Λ, E ℓ`.
  have hE_cover : ∀ᵐ c ∂chordal k w, ∃ ℓ ∈ Λ, c ∈ E ℓ := by
    have hsplit_miss : ∀ᵐ c ∂chordal k w, ∀ x ∈ S_nz, SplitAt w v x → realPt x ∉ c.trace := by
      have hper : ∀ x ∈ S_nz, ∀ᵐ c ∂chordal k w, SplitAt w v x → realPt x ∉ c.trace := fun x _ => by
        by_cases hs : SplitAt w v x
        · filter_upwards [has x hs] with c hc _ hmem
          exact hc hmem
        · exact Eventually.of_forall fun _ h => absurd h hs
      filter_upwards [(ae_ball_iff S_nz.countable_toSet).2 hper] with c hc x hx hs
      exact hc x hx hs
    have hsep_c : ∀ᵐ c ∂chordal k w, ∀ x ∈ S_nz, realPt x ∈ c.trace → c.finish = realPt x := by
      have hae_s := ae_separated_hit_only_at_endPoint hk hm.1
      obtain ⟨G_w, hG_m, hG_map, hG_ae⟩ := N4_5ObservableMean.exists_stage_reader hk hm.1
      have hae_G := ae_of_ae_map hG_m.aemeasurable (hG_map.symm ▸ hae_s)
      filter_upwards [hae_G, hG_ae] with c hc hG x hx hhit
      obtain ⟨hxm, hx0⟩ := (hmem_S_nz x).1 hx
      have ⟨_, hend⟩ := hc x hxm hx0 (hG.1.symm ▸ hhit)
      rw [← hG.1, N62_4.finish_eq_endpoint hG.2.2.1, hend]
    filter_upwards [hsplit_miss, hsep_c] with c hsm hsc
    by_cases hex : ∃ x ∈ S_nz, realPt x ∈ c.trace
    · obtain ⟨x, hxS, hxc⟩ := hex
      have hns : ¬ SplitAt w v x := fun hs => hsm x hxS hs hxc
      exact ⟨some x, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hxS, hns⟩, rfl⟩),
        hsc x hxS hxc⟩
    · push_neg at hex
      exact ⟨none, Finset.mem_insert_self _ _, hex⟩
  -- For each `ℓ ∈ Λ`, build `boxList ℓ` = distinct elements of `S_nz` EXCEPT `ℓ`.
  let boxFinset : Option ℝ → Finset ℝ := fun ℓ => match ℓ with
    | none => S_nz
    | some x => S_nz.erase x
  let boxList : Option ℝ → List ℝ := fun ℓ => (boxFinset ℓ).toList
  let Lbox : Option ℝ → ℝ → Boxes := fun ℓ r => boxesOfList (boxList ℓ) r
  -- Choose `r₀ > 0` small enough that `(Lbox ℓ r).valid` for EVERY `ℓ ∈ Λ` and `0 < r < r₀`.
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ x ∈ S_nz, r₀ < |x|) ∧
      (∀ x ∈ S_nz, ∀ y ∈ S_nz, x ≠ y → 2 * r₀ < |x - y|) ∧
      (∀ x ∈ S_nz, 2 * r₀ ≤ |x|) := by
    let sepSet : Finset ℝ :=
      (S_nz.image fun x => |x| / 2) ∪
      ((S_nz ×ˢ S_nz).filter (fun p => p.1 ≠ p.2)).image (fun p => |p.1 - p.2| / 4)
    let r₀ : ℝ := (insert (1 : ℝ) sepSet).min' (Finset.insert_nonempty _ _)
    have hr₀_pos : 0 < r₀ := (Finset.lt_min'_iff _ _).2 fun z hz => by
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact one_pos
      · rcases Finset.mem_union.1 hz' with h1 | h2
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
          exact half_pos (abs_pos.2 ((hmem_S_nz x).1 hx).2)
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h2
          exact div_pos (abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)) four_pos
    refine ⟨r₀, hr₀_pos, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => by
      have hle : r₀ ≤ |x| / 2 := Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)))
      linarith⟩
    · have hle : r₀ ≤ |x| / 2 := Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)))
      have hxpos : 0 < |x| := abs_pos.2 ((hmem_S_nz x).1 hx).2
      linarith
    · have hle : r₀ ≤ |x - y| / 4 := Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩, rfl⟩)))
      have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
      linarith
  obtain ⟨r₀, hr₀_pos, hr₀_abs, hr₀_sep, hr₀_two⟩ := hr₀_ex
  have hLbox_valid : ∀ ℓ, ∀ r ∈ Ioo 0 r₀, (Lbox ℓ r).valid := fun ℓ r hr => by
    have hsub : ∀ x ∈ boxList ℓ, x ∈ S_nz := fun x hx => by
      have hx' : x ∈ boxFinset ℓ := Finset.mem_toList.1 hx
      cases ℓ with
      | none => exact hx'
      | some y => exact Finset.mem_of_mem_erase hx'
    exact boxesOfList_valid (Finset.nodup_toList _) (fun x hx => ((hmem_S_nz x).1 (hsub x hx)).2)
      hr.1 (fun x hx => hr.2.trans (hr₀_abs x (hsub x hx)))
      (fun x hx y hy hxy => lt_trans (by linarith [hr.2]) (hr₀_sep x (hsub x hx) y (hsub y hy) hxy))
  -- **Key `Boxes.comparison` lemma**: for each `ℓ ∈ Λ`, `r ∈ Ioo 0 r₀`, and `δ ∈ Ioc 0 (1/4)`,
  -- eventually in `n`, `(Lbox ℓ r).comparison w (wTil ℓ n) δ` holds.
  have hLbox_comp : ∀ ℓ ∈ Λ, ∀ r ∈ Ioo 0 r₀, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∀ᶠ n in atTop, (Lbox ℓ r).comparison w (wTil ℓ n) δ := by
    intro ℓ hℓ r hr δ hδpos hδle
    -- For every side `s` and index `i < (w.atSide s).length`, `position (wTil ℓ n) s i → position w s i`.
    have htend_idx : ∀ s : Side, ∀ i : Fin (w.atSide s).length,
        Tendsto (fun n => position (wTil ℓ n) s i.val) atTop (𝓝 (position w s i.val)) := fun s i => by
      have heq : ∀ n, position (wTil ℓ n) s i.val = (dScale ℓ n : ℝ)⁻¹ * position (v n) s i.val := fun n => by
        have hi : i.val < ((v n).atSide s).length := (hlen n s).symm ▸ i.2
        simp [position, wTil, wdil_atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp only [heq]
      have h1 : Tendsto (fun n => (dScale ℓ n : ℝ)⁻¹ * position (v n) s i.val) atTop (𝓝 (1⁻¹ * position w s i.val)) :=
        ((hdScale_lim ℓ).inv₀ one_ne_zero).mul (hm.2.2.2.2 s i.val)
      simpa using h1
    -- Hence eventually for ALL `(s, i)`, `|position (wTil ℓ n) s i - position w s i| < δ * r`.
    have hev_close : ∀ᶠ n in atTop, ∀ s : Side, ∀ i : Fin (w.atSide s).length,
        |position (wTil ℓ n) s i.val - position w s i.val| ≤ δ * r := by
      have hper : ∀ s : Side, ∀ᶠ n in atTop, ∀ i : Fin (w.atSide s).length,
          |position (wTil ℓ n) s i.val - position w s i.val| ≤ δ * r := fun s =>
        Filter.eventually_all.2 fun i =>
          ((htend_idx s i).sub_const _).abs.eventually
            (Iic_mem_nhds (by simpa using mul_pos hδpos hr.1))
      filter_upwards [hper .left, hper .right] with n hl hr' s
      cases s
      · exact hl
      · exact hr'
    filter_upwards [hev_close] with n hclose
    refine ⟨hLbox_valid ℓ r hr, hδpos.le, hδle, hm.1, hwTil_ready ℓ n, ?_, ?_, ?_, ?_⟩
    · -- `confined w δ`: every mark of `w` inside ball `i` IS `boxList ℓ[i]` (distance `0 ≤ δ * r`)!
      intro x hxm i hxi
      change |x - (boxList ℓ).get i| ≤ r at hxi
      change |x - (boxList ℓ).get i| ≤ δ * r
      have hx_eq : x = (boxList ℓ).get i := by
        by_contra hne
        have hbi_S : (boxList ℓ).get i ∈ S_nz := by
          have := Finset.mem_toList.1 (List.get_mem (boxList ℓ) i)
          cases ℓ with | none => exact this | some _ => exact Finset.mem_of_mem_erase this
        by_cases hx0 : x = 0
        · subst hx0; simp only [zero_sub, abs_neg] at hxi
          have := hr.2.trans (hr₀_abs _ hbi_S); linarith
        · have hxS := (hmem_S_nz x).2 ⟨hxm, hx0⟩
          have hsep := hr₀_sep x hxS _ hbi_S hne
          linarith [hr.2]
      rw [hx_eq, sub_self, abs_zero]; exact mul_nonneg hδpos.le hr.1.le
    · -- `confined (wTil ℓ n) δ`: every mark `y` of `wTil ℓ n` came from some index `(s, j)` with original
      -- position `x = position w s j`; since `|y - x| ≤ δ * r ≤ r/4` and distinct marks of `w` are `> 2r` apart,
      -- `x` MUST equal `boxList ℓ[i]`, hence `|y - boxList ℓ[i]| = |y - x| ≤ δ * r`.
      intro y hym i hyi
      change |y - (boxList ℓ).get i| ≤ r at hyi
      change |y - (boxList ℓ).get i| ≤ δ * r
      have hbi_S : (boxList ℓ).get i ∈ S_nz := by
        have := Finset.mem_toList.1 (List.get_mem (boxList ℓ) i)
        cases ℓ with | none => exact this | some _ => exact Finset.mem_of_mem_erase this
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, zero_sub, abs_neg] at hyi
        have := hr.2.trans (hr₀_abs _ hbi_S); linarith
      have hex_idx : ∃ (s : Side) (j : Fin (w.atSide s).length), position (wTil ℓ n) s j.val = y := by
        rcases hym with h | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact absurd h hy0
        · have hj' : j.val < w.left.length := by
            exact lt_of_lt_of_eq j.2 (by
              rw [show (wTil ℓ n).left.length = (v n).left.length from by simp [wTil, N61_1.wdil]]
              exact hlen n .left)
          refine ⟨.left, ⟨j.val, hj'⟩, ?_⟩
          simp [position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
        · have hj' : j.val < w.right.length := by
            exact lt_of_lt_of_eq j.2 (by
              rw [show (wTil ℓ n).right.length = (v n).right.length from by simp [wTil, N61_1.wdil]]
              exact hlen n .right)
          refine ⟨.right, ⟨j.val, hj'⟩, ?_⟩
          simp [position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
      obtain ⟨s, j, hjy⟩ := hex_idx
      set x := position w s j.val
      have hyx : |y - x| ≤ δ * r := hjy ▸ hclose s j
      have hx_eq : x = (boxList ℓ).get i := by
        by_contra hne
        have htri : |x - (boxList ℓ).get i| ≤ (1 + δ) * r := by
          have := abs_sub_le x y ((boxList ℓ).get i)
          rw [abs_sub_comm x y] at this
          nlinarith [hyx, hyi]
        by_cases hx0 : x = 0
        · rw [hx0, zero_sub, abs_neg] at htri
          have := hr₀_two _ hbi_S
          nlinarith [hr.1, hr.2, mul_le_mul_of_nonneg_right hδle hr.1.le]
        · have hxS : x ∈ S_nz := (hmem_S_nz x).2 ⟨Or.inr <| by
            cases s
            · exact Or.inl ⟨j, by
                simp [x, position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_eq_getElem (l := w.left) j.2]; rfl⟩
            · exact Or.inr ⟨j, by
                simp [x, position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_eq_getElem (l := w.right) j.2]; rfl⟩, hx0⟩
          have hsep := hr₀_sep x hxS _ hbi_S hne
          nlinarith [hr.1, hr.2, hδle]
      rw [← hx_eq]; exact hyx
    · -- `cum s 0`: exact equality for ALL `n`!
      intro s
      unfold Word.cum
      have hlen' : ((wTil ℓ n).atSide s).length = (w.atSide s).length := by
        rw [N61_1.length_atSide, hlen n s]
      refine (Finset.sum_equiv (Fin.castOrderIso hlen').toEquiv (fun _ => by simp) fun i _ => ?_).symm
      have hi_v : i.val < ((v n).atSide s).length := by simpa [wTil, wdil_atSide] using i.2
      have hi_w : i.val < (w.atSide s).length := (hlen n s) ▸ hi_v
      have hwt : (((wTil ℓ n).atSide s).get i).2 = ((w.atSide s).get (Fin.cast hlen' i)).2 := by
        have h1 : (((wTil ℓ n).atSide s).get i).2 = (((v n).atSide s).get ⟨i.val, hi_v⟩).2 := by
          simp [wTil, wdil_atSide, List.get_eq_getElem]
        rw [h1]
        have hmap := congrArg (fun l => l.getD i.val 0) (hm.2.2.1 n s)
        simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v,
          List.getElem?_eq_getElem hi_w] using hmap
      have h0iff : |(((wTil ℓ n).atSide s).get i).1| ≤ 0 ↔ |((w.atSide s).get (Fin.cast hlen' i)).1| ≤ 0 := by
        simp only [abs_nonpos_iff]
        have hpos_v : (((wTil ℓ n).atSide s).get i).1 = (dScale ℓ n : ℝ)⁻¹ * position (v n) s i.val := by
          simp [wTil, wdil_atSide, position, List.get_eq_getElem, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi_v]
        have hpos_w : ((w.atSide s).get (Fin.cast hlen' i)).1 = position w s i.val := by
          simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w]
        rw [hpos_v, hpos_w, mul_eq_zero, inv_eq_zero, NNReal.coe_eq_zero, eq_false (hdScale_pos ℓ n).ne', false_or]
        exact (hm.2.2.2.1 n s i.val).symm
      simp only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, hwt]
      exact if_congr h0iff rfl rfl
    · -- `cum s |z|` for `z ∈ s.ray` with `realPt z ∉ (Lbox ℓ r).union`:
      -- every index `i` has `|position (wTil ℓ n) s i| ≤ |z| ↔ |position w s i| ≤ |z|`.
      intro s z hzs hzout
      unfold Word.cum
      have hlen' : ((wTil ℓ n).atSide s).length = (w.atSide s).length := by
        rw [N61_1.length_atSide, hlen n s]
      refine (Finset.sum_equiv (Fin.castOrderIso hlen').toEquiv (fun _ => by simp) fun i _ => ?_).symm
      have hi_v : i.val < ((v n).atSide s).length := by simpa [wTil, wdil_atSide] using i.2
      have hi_w : i.val < (w.atSide s).length := (hlen n s) ▸ hi_v
      have hwt : (((wTil ℓ n).atSide s).get i).2 = ((w.atSide s).get (Fin.cast hlen' i)).2 := by
        have h1 : (((wTil ℓ n).atSide s).get i).2 = (((v n).atSide s).get ⟨i.val, hi_v⟩).2 := by
          simp [wTil, wdil_atSide, List.get_eq_getElem]
        rw [h1]
        have hmap := congrArg (fun l => l.getD i.val 0) (hm.2.2.1 n s)
        simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v,
          List.getElem?_eq_getElem hi_w] using hmap
      -- Show `|position (wTil ℓ n) s i| ≤ |z| ↔ |position w s i| ≤ |z|`.
      have hpos_v : (((wTil ℓ n).atSide s).get i).1 = position (wTil ℓ n) s i.val := by
        simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
      have hpos_w : ((w.atSide s).get (Fin.cast hlen' i)).1 = position w s i.val := by
        simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w]
      have hiff : |position (wTil ℓ n) s i.val| ≤ |z| ↔ |position w s i.val| ≤ |z| := by
        set x := position w s i.val
        set y := position (wTil ℓ n) s i.val
        by_cases hx0 : x = 0
        · have hy0 : y = 0 := by
            have hv0 := (hm.2.2.2.1 n s i.val).1 hx0
            simp [y, position, wTil, wdil_atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v] at hv0 ⊢
            right; exact hv0
          simp [hx0, hy0]
        · by_cases hxl : ℓ = some x
          · -- `x` is the aligned hit label! Its rescaled position `y` equals `x` EXACTLY!
            have hyx : y = x := by
              have hco := hd_coord ⟨ℓ, hℓ⟩ x hxl n s i.val rfl
              have hds : dScale ℓ n = d_scale ⟨ℓ, hℓ⟩ n := by
                have key : ∀ (o : Option ℝ) (ho : o ∈ Λ) (y' : ℝ), o = some y' →
                    dScale o n = d_scale ⟨o, ho⟩ n := by
                  intro o ho y' h
                  subst h
                  exact dif_pos ho
                exact key ℓ hℓ x hxl
              have hy_def : y = (dScale ℓ n : ℝ)⁻¹ * position (v n) s i.val := by
                simp [y, position, wTil, wdil_atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v]
              rw [hy_def, hds, hco, ← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (hd_pos ⟨ℓ, hℓ⟩ n).ne'), one_mul]
            rw [hyx]
          · -- `x ∈ boxFinset ℓ`, so `x = (boxList ℓ).get j` for some `j`, hence `|z - x| > r`!
            have hxS : x ∈ S_nz := (hmem_S_nz x).2 ⟨Or.inr <| by
              cases s
              · exact Or.inl ⟨⟨i.val, hi_w⟩, by
                simp [x, position, Word.atSide, Side.select, Word.xL,
                  List.get_eq_getElem, List.getD_eq_getElem?_getD]
                rw [List.getElem?_eq_getElem (l := w.left) hi_w]; rfl⟩
              · exact Or.inr ⟨⟨i.val, hi_w⟩, by
                simp [x, position, Word.atSide, Side.select, Word.xR,
                  List.get_eq_getElem, List.getD_eq_getElem?_getD]
                rw [List.getElem?_eq_getElem (l := w.right) hi_w]; rfl⟩, hx0⟩
            have hx_box : x ∈ boxList ℓ := Finset.mem_toList.2 <| by
              cases ℓ with
              | none => exact hxS
              | some x₀ => exact Finset.mem_erase.2 ⟨fun h => hxl (congrArg some h.symm), hxS⟩
            obtain ⟨j, hj⟩ := List.mem_iff_get.1 hx_box
            have hzx_gt : r < |z - x| := by
              by_contra hle; push_neg at hle
              apply hzout
              refine ⟨N9_8.realPt_mem_closure_half z, OnePoint.coe_ne_infty _, j, ?_⟩
              change ‖((z : ℝ) : ℂ) - (((boxList ℓ).get j : ℝ) : ℂ)‖ ≤ r
              rw [hj, ← Complex.ofReal_sub, Complex.norm_real]
              exact hle
            have hyx : |y - x| ≤ δ * r := hclose s ⟨i.val, hi_w⟩
            -- Both `x, y, z` have the same sign (side `s`).
            have hsame : |z - x| = |(|z| - |x|)| ∧ |y - x| = |(|y| - |x|)| := by
              cases s
              · have hz_neg : z < 0 := by have : 0 < (-1 : ℝ) * z := hzs; linarith
                have hx_le : x ≤ 0 := by
                  have this := hm.1.1.2.1 ⟨i.val, hi_w⟩
                  have e : x = w.xL ⟨i.val, hi_w⟩ := by
                    show ((w.atSide .left).getD i.val (0, 0)).1 = _
                    rw [List.getD_eq_getElem (w.atSide .left) (0, 0) hi_w]; rfl
                  rw [e]; exact this
                have hy_le : y ≤ 0 := by
                  have this := (hwTil_ready ℓ n).1.2.1 ⟨i.val, i.2⟩
                  have e : y = (wTil ℓ n).xL ⟨i.val, i.2⟩ := by
                    show (((wTil ℓ n).atSide .left).getD i.val (0, 0)).1 = _
                    rw [List.getD_eq_getElem ((wTil ℓ n).atSide .left) (0, 0) i.2]; rfl
                  rw [e]; exact this
                rw [abs_of_neg hz_neg, abs_of_nonpos hx_le, abs_of_nonpos hy_le]
                exact ⟨by rw [← abs_neg]; ring_nf, by rw [← abs_neg]; ring_nf⟩
              · have hz_pos : 0 < z := by simpa [Side.ray, Side.sign] using hzs
                have hx_ge : 0 ≤ x := by
                  have this := hm.1.1.2.2.2 ⟨i.val, hi_w⟩
                  have e : x = w.xR ⟨i.val, hi_w⟩ := by
                    show ((w.atSide .right).getD i.val (0, 0)).1 = _
                    rw [List.getD_eq_getElem (w.atSide .right) (0, 0) hi_w]; rfl
                  rw [e]; exact this
                have hy_ge : 0 ≤ y := by
                  have this := (hwTil_ready ℓ n).1.2.2.2 ⟨i.val, i.2⟩
                  have e : y = (wTil ℓ n).xR ⟨i.val, i.2⟩ := by
                    show (((wTil ℓ n).atSide .right).getD i.val (0, 0)).1 = _
                    rw [List.getD_eq_getElem ((wTil ℓ n).atSide .right) (0, 0) i.2]; rfl
                  rw [e]; exact this
                rw [abs_of_pos hz_pos, abs_of_nonneg hx_ge, abs_of_nonneg hy_ge]; exact ⟨rfl, rfl⟩
            have h1 : r < |(|z| - |x|)| := hsame.1 ▸ hzx_gt
            have h2 : |(|y| - |x|)| ≤ δ * r := hsame.2 ▸ hyx
            have h3 : δ * r < r := by nlinarith [hr.1, hδle]
            constructor <;> intro hle
            · by_contra hgt; push_neg at hgt
              rw [abs_of_neg (sub_neg.2 hgt)] at h1
              have := (abs_le.1 h2).1
              linarith
            · have hlt : |x| < |z| := lt_of_le_of_ne hle fun hEq => by
                rw [hEq, sub_self, abs_zero] at h1; exact hr.1.not_ge h1.le
              rw [abs_of_pos (sub_pos.2 hlt)] at h1
              have := (abs_le.1 h2).2
              linarith
      simp only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, hwt, hpos_v, hpos_w]
      exact if_congr hiff rfl rfl
  -- Now construct, for each `r ∈ Ioo 0 r₀` and `n`, the matched sub-coupling `J_r n`.
  -- First, for each `m : ℕ`, choose `r_m ∈ Ioo 0 r₀` so that `∑ ℓ ∈ Λ, chordal k w (E ℓ \ Miss (Lbox ℓ r_m)) < 1 / (2 * (m + 1))`.
  have hrm_ex : ∀ m : ℕ, ∃ r ∈ Ioo 0 r₀,
      (∑ ℓ ∈ Λ, (chordal k w (E ℓ \ N6_3Box.Miss (Lbox ℓ r))).toReal) < 1 / (2 * ((m : ℝ) + 1)) := by
    intro m
    -- As `j → ∞` (`r_j := r₀ / (j + 2)`), `E ℓ \ Miss (Lbox ℓ r_j)` decreases to a null set (in fact empty on `E ℓ`!)
    have hdec : ∀ ℓ ∈ Λ, Tendsto (fun j : ℕ => chordal k w (E ℓ \ N6_3Box.Miss (Lbox ℓ (r₀ / ((j : ℝ) + 2)))))
        atTop (𝓝 0) := fun ℓ hℓ => by
      let A : ℕ → Set Curve := fun j => E ℓ \ N6_3Box.Miss (Lbox ℓ (r₀ / ((j : ℝ) + 2)))
      have hA_m : ∀ j, MeasurableSet (A j) := fun j =>
        (hE_meas ℓ).diff (N6_3Box.measurableSet_miss _)
      have hA_anti : Antitone A := fun i j hij c hc => ⟨hc.1, fun hmiss => hc.2 <| by
        refine hmiss.mono_right ?_
        rintro z ⟨hz1, hz2, idx, hball⟩
        refine ⟨hz1, hz2, idx, hball.trans ?_⟩
        exact div_le_div_of_nonneg_left hr₀_pos.le (by positivity) (by gcongr)⟩
      have hnull : chordal k w (⋂ j : ℕ, A j) = 0 := by
        have hsep_c : ∀ᵐ c ∂chordal k w, ∀ x ∈ S_nz, realPt x ∈ c.trace → c.finish = realPt x := by
          have hae_s := ae_separated_hit_only_at_endPoint hk hm.1
          obtain ⟨G_w, hG_m, hG_map, hG_ae⟩ := N4_5ObservableMean.exists_stage_reader hk hm.1
          have hae_G := ae_of_ae_map hG_m.aemeasurable (hG_map.symm ▸ hae_s)
          filter_upwards [hae_G, hG_ae] with c hc hG x hx hhit
          obtain ⟨hxm, hx0⟩ := (hmem_S_nz x).1 hx
          have ⟨_, hend⟩ := hc x hxm hx0 (hG.1.symm ▸ hhit)
          rw [← hG.1, N62_4.finish_eq_endpoint hG.2.2.1, hend]
        refine measure_mono_null (t := {c : Curve | ∀ x ∈ S_nz, realPt x ∈ c.trace → c.finish = realPt x}ᶜ) ?_ hsep_c
        intro c hc hsep
        simp only [mem_iInter] at hc
        have hcE : c ∈ E ℓ := (hc 0).1
        -- For every `y ∈ boxList ℓ`, `realPt y ∉ c.trace`.
        have hnot_mem : ∀ y ∈ boxList ℓ, realPt y ∉ c.trace := fun y hy htr => by
          cases ℓ with
          | none => exact hcE y (Finset.mem_toList.1 hy) htr
          | some x =>
            have hy' := Finset.mem_erase.1 (Finset.mem_toList.1 hy)
            have hEq := (hsep y hy'.2 htr).symm.trans hcE
            exact hy'.1 (Complex.ofReal_injective (OnePoint.coe_injective hEq))
        -- For each `j`, `c.trace ∩ (Lbox ℓ (r₀/(j+2))).union` is nonempty! Pick `z_j ∈ c.trace` with `‖value z_j - y_j‖ ≤ r₀/(j+2)`.
        have hhit_j : ∀ j : ℕ, ∃ idx : Fin (boxList ℓ).length, ∃ z ∈ c.trace,
            z ≠ pole ∧ ‖value z - ((boxList ℓ).get idx : ℂ)‖ ≤ r₀ / ((j : ℝ) + 2) := fun j => by
          have hnd : ¬ Disjoint c.trace (Lbox ℓ (r₀ / ((j : ℝ) + 2))).union := (hc j).2
          rw [Set.not_disjoint_iff] at hnd
          obtain ⟨z, hzc, _, hzp, idx, hball⟩ := hnd
          exact ⟨idx, z, hzc, hzp, hball⟩
        choose idx_j z_j hz_tr hz_ne hz_ball using hhit_j
        -- By pigeonhole on finite `Fin (boxList ℓ).length`, some `idx₀` occurs infinitely often.
        have hex_inf : ∃ idx₀ : Fin (boxList ℓ).length, ∀ N : ℕ, ∃ j ≥ N, idx_j j = idx₀ := by
          by_contra hall; push_neg at hall
          let M := Finset.univ.sup fun i : Fin (boxList ℓ).length => (hall i).choose
          have hlt := (hall (idx_j M)).choose_spec M (Finset.le_sup (f := fun i => (hall i).choose) (Finset.mem_univ _))
          exact hlt rfl
        obtain ⟨idx₀, hinf⟩ := hex_inf
        -- Then `realPt ((boxList ℓ).get idx₀) ∈ closure c.trace = c.trace`, contradiction.
        have htr_closed : IsClosed c.trace :=
          (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run c)).isClosed
        apply hnot_mem _ (List.get_mem _ idx₀)
        rw [← htr_closed.closure_eq, mem_closure_iff_nhds]
        intro U hU
        have hpre := (OnePoint.continuous_coe.tendsto ((boxList ℓ).get idx₀ : ℂ)).eventually hU
        obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 hpre
        obtain ⟨N, hN⟩ := exists_nat_gt (r₀ / δ)
        obtain ⟨j, hjN, hjidx⟩ := hinf N
        refine ⟨z_j j, ?_, hz_tr j⟩
        have hval_eq : z_j j = pt (value (z_j j)) := by
          cases hzj : z_j j with
          | none => exact absurd hzj (hz_ne j)
          | some w => rfl
        rw [hval_eq]
        refine hδ ?_
        have hle := hz_ball j
        rw [hjidx] at hle
        rw [Complex.dist_eq]
        refine lt_of_le_of_lt hle ?_
        rw [div_lt_iff₀ (by positivity)]
        have : r₀ / δ < (j : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast le_trans hjN (Nat.le_add_right j 2))
        have := (div_lt_iff₀ hδpos).1 this
        linarith
      have ht := MeasureTheory.tendsto_measure_iInter_atTop (μ := chordal k w) (s := A)
        (fun j => (hA_m j).nullMeasurableSet) hA_anti ⟨0, measure_ne_top _ _⟩
      rw [hnull] at ht
      exact ht
    have hsum_tend : Tendsto (fun j : ℕ => ∑ ℓ ∈ Λ, (chordal k w (E ℓ \ N6_3Box.Miss (Lbox ℓ (r₀ / ((j : ℝ) + 2))))).toReal)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _ℓ ∈ Λ, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum Λ fun ℓ hℓ => ?_
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hdec ℓ hℓ)
      simpa [Function.comp_def] using h
    obtain ⟨j, hj⟩ := (hsum_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1))))).exists
    exact ⟨r₀ / ((j : ℝ) + 2), ⟨div_pos hr₀_pos (by positivity),
      div_lt_self hr₀_pos (by linarith : (1 : ℝ) < (j : ℝ) + 2)⟩, hj⟩
  choose r_seq hr_mem hr_err using hrm_ex
  -- For each `m : ℕ`, choose `N_m : ℕ` so that for all `n ≥ N_m`:
  --   (a) for all `ℓ ∈ Λ`, `(Lbox ℓ (r_seq m)).comparison w (wTil ℓ n) (δ_m)` with `Λ.card * C * δ_m < 1 / (2 * (m + 1))`
  --   (b) for distinct `x₁, x₂ ∈ S_nz`, `dScale (some x₁) n * x₁ ≠ dScale (some x₂) n * x₂`
  --   (c) for every `x ∈ S_nz` (`some x ∈ Λ`), `realPt (dScale (some x) n * x) ∈ (Lbox none (r_seq m)).union`.
  let δ_seq : ℕ → ℝ := fun m => min (1 / 4) (1 / (4 * ((Λ.card : ℝ) + 1) * C * ((m : ℝ) + 1)))
  have hδ_pos : ∀ m, 0 < δ_seq m := fun m => lt_min (by norm_num) (by positivity)
  have hδ_le : ∀ m, δ_seq m ≤ 1 / 4 := fun m => min_le_left _ _
  have hNm_ex : ∀ m : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (∀ ℓ ∈ Λ, (Lbox ℓ (r_seq m)).comparison w (wTil ℓ n) (δ_seq m)) ∧
      (∀ x₁ x₂ : ℝ, some x₁ ∈ Λ → some x₂ ∈ Λ → x₁ ≠ x₂ →
        (dScale (some x₁) n : ℝ) * x₁ ≠ (dScale (some x₂) n : ℝ) * x₂) ∧
      (∀ x : ℝ, some x ∈ Λ → realPt ((dScale (some x) n : ℝ) * x) ∈ (Lbox none (r_seq m)).union) := by
    intro m
    have hev1 : ∀ᶠ n in atTop, ∀ ℓ ∈ Λ, (Lbox ℓ (r_seq m)).comparison w (wTil ℓ n) (δ_seq m) :=
      Filter.eventually_all_finset Λ |>.2 fun ℓ hℓ => hLbox_comp ℓ hℓ (r_seq m) (hr_mem m) (δ_seq m) (hδ_pos m) (hδ_le m)
    have hev2 : ∀ᶠ n in atTop, ∀ x₁ x₂ : ℝ, some x₁ ∈ Λ → some x₂ ∈ Λ → x₁ ≠ x₂ →
        (dScale (some x₁) n : ℝ) * x₁ ≠ (dScale (some x₂) n : ℝ) * x₂ := by
      have hper : ∀ p : (Option ℝ × Option ℝ), p ∈ Λ ×ˢ Λ →
          ∀ᶠ n in atTop, ∀ x₁ x₂, p.1 = some x₁ → p.2 = some x₂ → x₁ ≠ x₂ →
            (dScale (some x₁) n : ℝ) * x₁ ≠ (dScale (some x₂) n : ℝ) * x₂ := fun p _ => by
        cases h1 : p.1 with
        | none => exact Eventually.of_forall fun _ _ _ h => nomatch h
        | some x₁ =>
          cases h2 : p.2 with
          | none => exact Eventually.of_forall fun _ _ _ _ h => nomatch h
          | some x₂ =>
            by_cases hne : x₁ = x₂
            · exact Eventually.of_forall fun _ _ _ h1' h2' h => by
                cases Option.some.inj h1'; cases Option.some.inj h2'; exact absurd hne h
            · have ht : Tendsto (fun n => (dScale (some x₁) n : ℝ) * x₁ - (dScale (some x₂) n : ℝ) * x₂)
                  atTop (𝓝 (1 * x₁ - 1 * x₂)) :=
                ((hdScale_lim (some x₁)).mul_const x₁).sub ((hdScale_lim (some x₂)).mul_const x₂)
              have hne0 : (1 : ℝ) * x₁ - 1 * x₂ ≠ 0 := by simp [sub_ne_zero, hne]
              refine (ht.eventually_ne hne0).mono fun n hn x₁' x₂' h1' h2' _ => ?_
              cases Option.some.inj h1'; cases Option.some.inj h2'
              exact sub_ne_zero.1 hn
      refine ((Filter.eventually_all_finset (Λ ×ˢ Λ)).2 hper).mono fun n hn x₁ x₂ h1 h2 hne =>
        hn (some x₁, some x₂) (Finset.mem_product.2 ⟨h1, h2⟩) x₁ x₂ rfl rfl hne
    have hev3 : ∀ᶠ n in atTop, ∀ x : ℝ, some x ∈ Λ →
        realPt ((dScale (some x) n : ℝ) * x) ∈ (Lbox none (r_seq m)).union := by
      have hper : ∀ ℓ ∈ Λ, ∀ᶠ n in atTop, ∀ x : ℝ, ℓ = some x →
          realPt ((dScale (some x) n : ℝ) * x) ∈ (Lbox none (r_seq m)).union := fun ℓ hℓ => by
        cases ℓ with
        | none => exact Eventually.of_forall fun _ _ h => nomatch h
        | some x =>
          have hxS : x ∈ S_nz := (show x ∈ S_nz ∧ ¬SplitAt w v x by simpa [Λ] using hℓ).1
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 hxS : x ∈ boxList none)
          have ht : Tendsto (fun n => |(dScale (some x) n : ℝ) * x - x|) atTop (𝓝 |1 * x - x|) :=
            (((hdScale_lim (some x)).mul_const x).sub_const x).abs
          simp only [one_mul, sub_self, abs_zero] at ht
          refine (ht.eventually (Iic_mem_nhds (hr_mem m).1)).mono fun n hn x' hx' => ?_
          cases Option.some.inj hx'
          refine ⟨N9_8.realPt_mem_closure_half _, OnePoint.coe_ne_infty _, idx, ?_⟩
          change ‖(((dScale (some x) n : ℝ) * x : ℝ) : ℂ) - (((boxList none).get idx : ℝ) : ℂ)‖ ≤ r_seq m
          rw [hidx, ← Complex.ofReal_sub, Complex.norm_real]
          exact hn
      refine ((Filter.eventually_all_finset Λ).2 hper).mono fun n hn x hx => hn (some x) hx x rfl
    exact eventually_atTop.1 (hev1.and (hev2.and hev3))
  choose N_raw hN_raw using hNm_ex
  -- A strictly increasing `N_seq ≥ N_raw` and the diagonal index `mOf n → ∞`.
  obtain ⟨N_seq, mOf, hN_mono, hN_ge, hmOf_le, hmOf_ge⟩ := exists_diag_index N_raw
  -- Now build the matched sub-coupling `J_match n` for every `n`.
  obtain ⟨G_w, hGw_m, hGw_map, hGw_ae⟩ := N4_5ObservableMean.exists_stage_reader hk hm.1
  choose G_til hGtil_m hGtil_map hGtil_ae using fun (ℓ : Option ℝ) (n : ℕ) =>
    N4_5ObservableMean.exists_stage_reader hk (hwTil_ready ℓ n)
  let Φ : Option ℝ → ℕ → Curve → Stage × Stage := fun ℓ n c =>
    (G_w c, N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2) (G_til ℓ n c))
  have hΦ_m : ∀ ℓ n, Measurable (Φ ℓ n) := fun ℓ n =>
    hGw_m.prodMk ((N61_1.measurable_sdil (pow_ne_zero 2 (inv_ne_zero (hdScale_pos ℓ n).ne'))).comp (hGtil_m ℓ n))
  let subC : Option ℝ → ℕ → Measure Curve := fun ℓ n =>
    let A := E ℓ ∩ N6_3Box.Miss (Lbox ℓ (r_seq (mOf n)))
    infMeasure ((chordal k w).restrict A) ((chordal k (wTil ℓ n)).restrict A)
  let J_match : ℕ → Measure (Stage × Stage) := fun n =>
    if N_seq 0 ≤ n then ∑ ℓ ∈ Λ, (subC ℓ n).map (Φ ℓ n) else 0
  -- Verify:
  --   (1) `(J_match n).map Prod.fst ≤ stageLaw k w`
  --   (2) `(J_match n).map Prod.snd ≤ stageLaw k (v n)`
  --   (3) `J_match n {p | ¬ Align (ε n) p.1 p.2} = 0`
  --   (4) `1 - J_match n univ → 0`.
  haveI hP_til : ∀ ℓ n, IsProbabilityMeasure (chordal k (wTil ℓ n)) := fun ℓ n => by
    haveI := StageLaw.isProbabilityMeasure_of_isStageLaw
      (N2_6.isStageLaw_stageLaw hk.1 (hwTil_ready ℓ n).1)
    exact (Measure.isProbabilityMeasure_map_iff
      (PathMeasurable.aemeasurable_path hk.1 (hwTil_ready ℓ n).1)).2 inferInstance
  haveI hsubC_fin : ∀ ℓ n, IsFiniteMeasure (subC ℓ n) := fun ℓ n => by
    dsimp only [subC]; exact isFiniteMeasure_of_le _ infMeasure_le_left
  have hJ1 : ∀ n, (J_match n).map Prod.fst ≤ stageLaw k w := fun n => by
    dsimp only [J_match]; split_ifs with hn
    swap; · rw [Measure.map_zero]; exact Measure.zero_le _
    rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    have hdisj_fst : (Λ : Set (Option ℝ)).PairwiseDisjoint (fun ℓ => Stage.path ⁻¹' E ℓ) :=
      fun ℓ₁ h1 ℓ₂ h2 hne => (hE_disj h1 h2 hne).preimage Stage.path
    have hmeas_fst : ∀ ℓ ∈ Λ, MeasurableSet {a : Stage | Curve.ofRaw (PathMeasurable.raw a) ∈ E ℓ} :=
      fun ℓ _ => (hE_meas ℓ).preimage PathMeasurable.measurable_path'
    refine sum_le_of_pairwise_disjoint hmeas_fst
      (fun ℓ₁ h1 ℓ₂ h2 hne => (hE_disj h1 h2 hne).preimage _) fun ℓ hℓ => ?_
    rw [Measure.map_map measurable_fst (hΦ_m ℓ n)]
    show (subC ℓ n).map G_w ≤ (stageLaw k w).restrict {a | Curve.ofRaw (PathMeasurable.raw a) ∈ E ℓ}
    have hle1 : subC ℓ n ≤ (chordal k w).restrict (E ℓ) :=
      infMeasure_le_left.trans (Measure.restrict_mono inter_subset_left le_rfl)
    calc (subC ℓ n).map G_w
        ≤ ((chordal k w).restrict (E ℓ)).map G_w := Measure.map_mono hle1 hGw_m
      _ ≤ (stageLaw k w).restrict {a | Curve.ofRaw (PathMeasurable.raw a) ∈ E ℓ} := by
          refine Measure.le_iff.2 fun S hS => ?_
          rw [Measure.map_apply hGw_m hS, Measure.restrict_apply (hGw_m hS),
              Measure.restrict_apply hS, ← hGw_map, Measure.map_apply hGw_m (hS.inter (hmeas_fst ℓ hℓ))]
          refine measure_mono_ae ?_
          filter_upwards [hGw_ae] with c hc ⟨hSc, hcE⟩
          refine ⟨hSc, ?_⟩
          have hraw := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hc.2.2.1)
          show Curve.ofRaw (PathMeasurable.raw (G_w c)) ∈ E ℓ
          rw [← hraw, hc.1]
          exact hcE
  have hJ2 : ∀ n, (J_match n).map Prod.snd ≤ stageLaw k (v n) := fun n => by
    dsimp only [J_match]; split_ifs with hn
    swap; · rw [Measure.map_zero]; exact Measure.zero_le _
    have hspec := hN_raw (mOf n) n ((hN_ge (mOf n)).trans (hmOf_le n hn))
    rw [Measure.map_finset_sum measurable_snd.aemeasurable]
    -- Disjoint target sets `B_snd n ℓ` in `Stage`.
    let B_snd : Option ℝ → Set Stage := fun ℓ => match ℓ with
      | none => {b : Stage | ∀ x : ℝ, some x ∈ Λ →
          realPt ((dScale (some x) n : ℝ) * x) ∉ (Curve.ofRaw (PathMeasurable.raw b)).trace}
      | some x => {b : Stage | (Curve.ofRaw (PathMeasurable.raw b)).finish =
          realPt ((dScale (some x) n : ℝ) * x)}
    have hBm : ∀ ℓ ∈ Λ, MeasurableSet (B_snd ℓ) := fun ℓ _ => by
      cases ℓ with
      | none =>
        let F : Option ℝ → Set Stage := fun ℓ' => match ℓ' with
          | none => univ
          | some x => {b : Stage | Disjoint (Curve.ofRaw (PathMeasurable.raw b)).trace
              {realPt ((dScale (some x) n : ℝ) * x)}}
        have e : B_snd none = ⋂ ℓ' ∈ Λ, F ℓ' := by
          ext b; simp only [B_snd, mem_setOf_eq, mem_iInter]
          constructor
          · intro h ℓ' hℓ'
            cases ℓ' with
            | none => exact mem_univ _
            | some x => exact Set.disjoint_singleton_right.2 (h x hℓ')
          · intro h x hx; exact Set.disjoint_singleton_right.1 (h (some x) hx)
        rw [e]
        refine Finset.measurableSet_biInter Λ fun ℓ' _ => ?_
        cases ℓ' with
        | none => exact MeasurableSet.univ
        | some x => exact (N4_1.measurableSet_disjoint_trace isCompact_singleton).preimage PathMeasurable.measurable_path'
      | some x =>
        exact ((N1_1.measurable_run 1).comp PathMeasurable.measurable_path') (measurableSet_singleton _)
    have hBdisj : (Λ : Set (Option ℝ)).PairwiseDisjoint B_snd := by
      intro ℓ₁ h1 ℓ₂ h2 hne
      rw [Function.onFun, Set.disjoint_left]
      intro b hb1 hb2
      cases ℓ₁ with
      | none =>
        cases ℓ₂ with
        | none => exact hne rfl
        | some x₂ => exact hb1 x₂ h2 ⟨1, unitInterval.one_mem, hb2⟩
      | some x₁ =>
        cases ℓ₂ with
        | none => exact hb2 x₁ h1 ⟨1, unitInterval.one_mem, hb1⟩
        | some x₂ =>
          have hEq := hb1.symm.trans hb2
          exact hspec.2.1 x₁ x₂ h1 h2 (fun h => hne (congrArg some h))
            (Complex.ofReal_injective (OnePoint.coe_injective hEq))
    refine sum_le_of_pairwise_disjoint hBm hBdisj fun ℓ hℓ => ?_
    rw [Measure.map_map measurable_snd (hΦ_m ℓ n)]
    have hc_ne : (dScale ℓ n)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (hdScale_pos ℓ n).ne')
    have hsdil_m : Measurable (N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2)) := N61_1.measurable_sdil hc_ne
    have hpush : (chordal k (wTil ℓ n)).map (N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2) ∘ G_til ℓ n) = stageLaw k (v n) := by
      rw [← Measure.map_map hsdil_m (hGtil_m ℓ n), hGtil_map ℓ n,
          map_sdil_inv_sq_stageLaw hk.1 (hwTil_ready ℓ n).1 (hdScale_pos ℓ n)]
      -- `N61_1.wdil d (N61_1.wdil d⁻¹ (v n)) = v n`.
      have hwdil_inv : N61_1.wdil (dScale ℓ n : ℝ) (wTil ℓ n) = v n := by
        cases hvn : v n with
        | mk L R =>
          simp only [wTil, N61_1.wdil, List.map_map, hvn]
          have hd0 : (dScale ℓ n : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (hdScale_pos ℓ n).ne'
          congr 1 <;> refine List.map_id'' (fun p => ?_) _ <;>
            simp [Function.comp_def, mul_inv_cancel_left₀ hd0]
      rw [hwdil_inv]
    have hle2 : subC ℓ n ≤ (chordal k (wTil ℓ n)).restrict (E ℓ ∩ N6_3Box.Miss (Lbox ℓ (r_seq (mOf n)))) :=
      infMeasure_le_right
    calc (subC ℓ n).map (N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2) ∘ G_til ℓ n)
        ≤ ((chordal k (wTil ℓ n)).restrict (E ℓ ∩ N6_3Box.Miss (Lbox ℓ (r_seq (mOf n))))).map
            (N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2) ∘ G_til ℓ n) := Measure.map_mono hle2 (hsdil_m.comp (hGtil_m ℓ n))
      _ ≤ (stageLaw k (v n)).restrict (B_snd ℓ) := by
          refine Measure.le_iff.2 fun S hS => ?_
          rw [Measure.map_apply (hsdil_m.comp (hGtil_m ℓ n)) hS,
              Measure.restrict_apply ((hsdil_m.comp (hGtil_m ℓ n)) hS),
              Measure.restrict_apply hS, ← hpush,
              Measure.map_apply (hsdil_m.comp (hGtil_m ℓ n)) (hS.inter (hBm ℓ hℓ))]
          refine measure_mono_ae ?_
          filter_upwards [hGtil_ae ℓ n] with c hc ⟨hSc, hcE, hcMiss⟩
          refine ⟨hSc, ?_⟩
          set b₀ := G_til ℓ n c
          set b := N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2) b₀
          have hgen_b : b.generated := N61_1.generated_sdil hc_ne hc.2.2.1
          have hraw_b : Curve.ofRaw (PathMeasurable.raw b) = b.path :=
            (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen_b)).symm
          have hpath_b : b.path = c.map (dilation (dScale ℓ n : ℝ)) := by
            have h1 := N61_1.path_sdil hc_ne hc.2.2.1
            rw [inv_sqrt_inv_sq (hdScale_pos ℓ n), hc.1] at h1
            exact h1
          show b ∈ B_snd ℓ
          cases ℓ with
          | none =>
            show ∀ x : ℝ, some x ∈ Λ →
              realPt ((dScale (some x) n : ℝ) * x) ∉ (Curve.ofRaw (PathMeasurable.raw b)).trace
            intro x hx hmem
            rw [hraw_b, hpath_b] at hmem
            have hd1 : (dScale none n : ℝ) = 1 := rfl
            have hdil_id : dilation (1 : ℝ) = id := by
              funext z; cases z with | none => rfl | some w => simp [dilation, atInfinity] <;> rfl
            have hmap_id : c.map id = c := by
              have h1 : c = Curve.ofRaw c.rep := (N17_2Chart.ofRaw_rep c).symm
              conv_lhs => rw [h1]
              rw [N17_2Chart.map_ofRaw isCompact_univ (fun _ => Set.mem_univ _) continuous_id.continuousOn]
              exact N17_2Chart.ofRaw_rep c
            rw [hd1, hdil_id, hmap_id] at hmem
            exact Set.disjoint_left.1 hcMiss hmem (hspec.2.2 x hx)
          | some x =>
            show (Curve.ofRaw (PathMeasurable.raw b)).finish = realPt ((dScale (some x) n : ℝ) * x)
            rw [hraw_b, hpath_b]
            -- `(c.map (dilation d)).finish = dilation d c.finish = dilation d (realPt x) = realPt (d * x)`.
            have hfin : (c.map (dilation (dScale (some x) n : ℝ))).finish =
                dilation (dScale (some x) n : ℝ) c.finish := by
              rw [N61_1.map_eq_ofRaw (N61_1.continuous_dilation (NNReal.coe_ne_zero.2 (hdScale_pos (some x) n).ne')),
                  N4_3Rep.finish_ofRaw]
              change dilation (dScale (some x) n : ℝ) (c.rep 1) = _
              exact congrArg _ (N61_1.run_of_mem (A := c) unitInterval.one_mem).symm
            rw [hfin, hcE, N61_1.dilation_realPt]
  have hJalign : ∀ n, J_match n {p : Stage × Stage | ¬ (AlignAt w (v n) (ε n) p.1 p.2 ∧
      (p.1.life = ⊤ → ∀ q : ℚ, p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
        p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal))} = 0 := fun n => by
    dsimp only [J_match]; split_ifs with hn
    swap; · simp
    refine le_antisymm ?_ (bot_le)
    have hsub_add : ∀ s : Finset (Option ℝ), ∀ μ : Option ℝ → Measure (Stage × Stage), ∀ S : Set (Stage × Stage),
        (∑ ℓ ∈ s, μ ℓ) S ≤ ∑ ℓ ∈ s, μ ℓ S := by
      intro s μ S
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply]
        exact add_le_add le_rfl ih
    refine (hsub_add Λ _ _).trans ?_
    rw [Finset.sum_eq_zero]
    intro ℓ hℓ
    obtain ⟨T, hTm, hTsub, hTmem⟩ := exists_measurable_alignAt w (v n) (ε n)
    obtain ⟨Z, hZm, hZ⟩ : ∃ Z : Set (Stage × Stage), MeasurableSet Z ∧ ∀ p, p ∈ Z ↔
        (p.1.life = ⊤ → ∀ q : ℚ, p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
          p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal) := by
      obtain ⟨hW, -, hlife, hη, -, -⟩ := N1_1.stage_meas
      have hηt : ∀ t, Measurable (fun a : Stage => a.η t) := fun t => (measurable_pi_apply t).comp hη
      have hWt : ∀ t, Measurable (fun a : Stage => a.W t) := fun t => (measurable_pi_apply t).comp hW
      refine ⟨{p | p.1.life = ⊤}ᶜ ∪ ⋂ q : ℚ,
        ({p | p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal} ∩
          {p | p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal}), ?_, fun p => ?_⟩
      · exact (measurableSet_eq_fun (hlife.comp measurable_fst) measurable_const).compl.union
          (MeasurableSet.iInter fun q =>
            (measurableSet_eq_fun ((hηt _).comp measurable_snd) ((hηt _).comp measurable_fst)).inter
              (measurableSet_eq_fun ((hWt _).comp measurable_snd) ((hWt _).comp measurable_fst)))
      · rw [mem_union, mem_iInter, imp_iff_not_or]
        rfl
    refine le_antisymm ?_ (bot_le)
    refine (measure_mono (show {p : Stage × Stage | ¬ (AlignAt w (v n) (ε n) p.1 p.2 ∧
        (p.1.life = ⊤ → ∀ q : ℚ, p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
          p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal))} ⊆ (T ∩ Z)ᶜ from
      fun p hp hpT => hp ⟨hTsub p hpT.1, (hZ p).1 hpT.2⟩)).trans ?_
    rw [Measure.map_apply (hΦ_m ℓ n) (hTm.inter hZm).compl]
    have hae1 : ∀ᵐ c ∂subC ℓ n, (G_w c).path = c ∧ (G_w c).toDrive.frozen w ∧ (G_w c).generated ∧
        N2_8.SimpleStage (G_w c) ∧ (G_w c).W 0 = 0 :=
      Filter.Eventually.filter_mono (MeasureTheory.ae_mono (infMeasure_le_left.trans Measure.restrict_le_self))
        (hGw_ae.mono fun c hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
    have hae2 : ∀ᵐ c ∂subC ℓ n, (G_til ℓ n c).path = c ∧ (G_til ℓ n c).toDrive.frozen (wTil ℓ n) ∧
        (G_til ℓ n c).generated ∧ N2_8.SimpleStage (G_til ℓ n c) ∧ (G_til ℓ n c).W 0 = 0 :=
      Filter.Eventually.filter_mono (MeasureTheory.ae_mono (infMeasure_le_right.trans Measure.restrict_le_self))
        ((hGtil_ae ℓ n).mono fun c hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
    have haeE : ∀ᵐ c ∂subC ℓ n, c ∈ E ℓ :=
      Filter.Eventually.filter_mono (MeasureTheory.ae_mono infMeasure_le_left) (ae_restrict_mem ((hE_meas ℓ).inter (N6_3Box.measurableSet_miss _)) |>.mono fun _ h => h.1)
    have hgood : ∀ᵐ c ∂subC ℓ n, Φ ℓ n c ∈ T ∩ Z := by
      filter_upwards [hae1, hae2, haeE] with c h1 h2 hcE
      have hc_ne : (dScale ℓ n)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (hdScale_pos ℓ n).ne')
      have hfro := N61_1.frozen_sdil hc_ne h2.2.1
      have key := align_of_same_path_sdil_explicit h1.2.2.1 h2.2.2.1 h1.2.2.2.1 h2.2.2.2.1
        h1.2.1.1 h2.2.1.1 h1.2.2.2.2 h2.2.2.2.2 (h1.1.trans h2.1.symm) (hdScale_pos ℓ n)
      refine ⟨hTmem (Φ ℓ n c).1 (Φ ℓ n c).2 ⟨h1.2.1.1, h1.2.1.2.1⟩ h1.2.2.1
        ⟨hfro.1, hfro.2.1⟩ (N61_1.generated_sdil hc_ne h2.2.2.1) ?_, (hZ _).2 fun htop q => ?_⟩
      swap
      · have htop' : (G_w c).life = ⊤ := htop
        cases ℓ with
        | some x =>
          exfalso
          have hfin : (G_w c).path.finish = pole := StrongMarkov.path_finish' h1.2.2.1 htop'
          rw [h1.1] at hfin
          exact OnePoint.coe_ne_infty _ (hcE.symm.trans hfin)
        | none =>
          have h := key.2 (q : ℝ).toNNReal (by rw [htop']; exact le_top)
          have hd1 : dScale none n = 1 := rfl
          have e1 : (dScale none n) ^ 2 * (q : ℝ).toNNReal = (q : ℝ).toNNReal := by
            rw [hd1, one_pow, one_mul]
          rw [e1] at h
          obtain ⟨hηq, hWq⟩ := h
          rw [show (((dScale none n : ℝ≥0) : ℝ) : ℂ) = 1 by rw [hd1]; simp, one_mul] at hηq
          rw [show ((dScale none n : ℝ≥0) : ℝ) = 1 by rw [hd1]; simp, one_mul] at hWq
          exact ⟨hηq, hWq⟩
      obtain ⟨hl0, hηW0⟩ := key
      exact ⟨dScale ℓ n, hdScale_pos ℓ n, hε_ge ℓ hℓ n, by
        cases ℓ with
        | none => left; rfl
        | some x =>
          right
          have hxS : x ∈ S_nz := (show x ∈ S_nz ∧ ¬SplitAt w v x by simpa [Λ] using hℓ).1
          obtain ⟨hmem_x, hx0⟩ := (hmem_S_nz x).1 hxS
          obtain ⟨s₀, i₀, hpos0⟩ : ∃ s₀ i₀, position w s₀ i₀ = x := by
            rcases hmem_x with h0 | ⟨i, hi⟩ | ⟨j, hj⟩
            · exact absurd h0 hx0
            · refine ⟨.left, i.1, ?_⟩
              show ((w.left).getD i.1 (0, 0)).1 = x
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
              exact hi
            · refine ⟨.right, j.1, ?_⟩
              show ((w.right).getD j.1 (0, 0)).1 = x
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
              exact hj
          refine ⟨s₀, i₀, hpos0.symm ▸ hx0, ?_⟩
          have hcoord := hd_coord ⟨some x, hℓ⟩ x rfl n s₀ i₀ hpos0
          have h1 : (dScale (some x) n : ℝ) * position w s₀ i₀ = position (v n) s₀ i₀ := by
            simpa [dScale, hℓ, hpos0] using hcoord.symm
          exact eq_div_of_mul_eq (hpos0.symm ▸ hx0) h1,
        hl0, hηW0, fun s' i hpos0 hfin => by
        rw [show (Φ ℓ n c).1 = G_w c from rfl, h1.1] at hfin
        cases ℓ with
        | none =>
          exfalso
          have hmem_Snz : position w s' i ∈ S_nz := (hmem_S_nz _).2 ⟨by
            have hilt : i < (w.atSide s').length := by
              by_contra h; unfold position at hpos0
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)] at hpos0; exact hpos0 rfl
            cases s' with
            | left =>
              refine Or.inr (Or.inl ⟨⟨i, hilt⟩, ?_⟩)
              show _ = ((w.left).getD i (0, 0)).1
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < w.left.length from hilt)]
              rfl
            | right =>
              refine Or.inr (Or.inr ⟨⟨i, hilt⟩, ?_⟩)
              show _ = ((w.right).getD i (0, 0)).1
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < w.right.length from hilt)]
              rfl, hpos0⟩
          exact hcE _ hmem_Snz ⟨1, unitInterval.one_mem, hfin⟩
        | some x =>
          have hxeq : x = position w s' i :=
            Complex.ofReal_injective (OnePoint.coe_injective (hcE.symm.trans hfin))
          subst hxeq
          simpa [dScale, hℓ] using hd_coord ⟨some (position w s' i), hℓ⟩ (position w s' i) rfl n s' i rfl⟩
    exact (ae_iff.1 hgood).le
  -- Bound `1 - J_match n univ → 0` using `n6_1` and `N6_3Box.stopped_restrict`.
  have hrem_lim : Tendsto (fun n => 1 - J_match n univ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨m, hm_lt⟩ : ∃ m : ℕ, ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ η := by
      by_cases htop : η = ⊤
      · subst htop; exact ⟨0, le_top⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hη.ne' htop)
        refine ⟨m, ?_⟩
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal hm.le
    rw [eventually_atTop]
    refine ⟨N_seq m, fun n hn => ?_⟩
    have hn0 : N_seq 0 ≤ n := (hN_mono.monotone (Nat.zero_le m)).trans hn
    have hm_le : m ≤ mOf n := hmOf_ge m n hn
    set m' := mOf n
    have hspec := hN_raw m' n ((hN_ge m').trans (hmOf_le n hn0))
    -- Compute `(J_match n univ).toReal = ∑ ℓ ∈ Λ, (subC ℓ n univ).toReal`.
    have hJ_univ : J_match n univ = ∑ ℓ ∈ Λ, subC ℓ n univ := by
      simp only [J_match, hn0, ↓reduceIte, Measure.coe_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Measure.map_apply (hΦ_m ℓ n) MeasurableSet.univ, preimage_univ]
    have hJ_le_one : J_match n univ ≤ 1 := by
      have := hJ1 n univ
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
        measure_univ (μ := stageLaw k w)] at this
      exact this
    -- For each `ℓ ∈ Λ`, apply `sub_infMeasure_univ_le_tv` + `N6_3Box.stopped_restrict` + `h61`.
    have hper_ℓ : ∀ ℓ ∈ Λ,
        (chordal k w (E ℓ ∩ N6_3Box.Miss (Lbox ℓ (r_seq m')))).toReal - (subC ℓ n univ).toReal ≤
        C * δ_seq m' := fun ℓ hℓ => by
      set L := Lbox ℓ (r_seq m')
      set A := E ℓ ∩ N6_3Box.Miss L
      haveI : IsFiniteMeasure (L.stopped k w) := by unfold Boxes.stopped; infer_instance
      haveI : IsFiniteMeasure (L.stopped k (wTil ℓ n)) := by unfold Boxes.stopped; infer_instance
      have hAm : MeasurableSet A := (hE_meas ℓ).inter (N6_3Box.measurableSet_miss L)
      have h1 := sub_infMeasure_univ_le_tv (μ := (chordal k w).restrict A) (ν := (chordal k (wTil ℓ n)).restrict A)
      have h2 : tv ((chordal k w).restrict A) ((chordal k (wTil ℓ n)).restrict A) ≤
          tv (L.stopped k w) (L.stopped k (wTil ℓ n)) := by
        have hEq1 : (chordal k w).restrict A = ((L.stopped k w).restrict (N6_3Box.Miss L)).restrict (E ℓ) := by
          rw [N6_3Box.stopped_restrict, Measure.restrict_restrict (hE_meas ℓ)]
        have hEq2 : (chordal k (wTil ℓ n)).restrict A = ((L.stopped k (wTil ℓ n)).restrict (N6_3Box.Miss L)).restrict (E ℓ) := by
          rw [N6_3Box.stopped_restrict, Measure.restrict_restrict (hE_meas ℓ)]
        rw [hEq1, hEq2]
        exact (tv_restrict_le (hE_meas ℓ)).trans (tv_restrict_le (N6_3Box.measurableSet_miss L))
      have h3 : tv (L.stopped k w) (L.stopped k (wTil ℓ n)) ≤ C * δ_seq m' :=
        h61 L w (wTil ℓ n) (δ_seq m') (hspec.1 ℓ hℓ) hw_lim (hwTil_lim ℓ n)
      have hu : ((chordal k w).restrict A univ).toReal = (chordal k w A).toReal := by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact (hu ▸ h1).trans (h2.trans h3)
    -- Sum over `ℓ ∈ Λ` and combine with `∑ ℓ ∈ Λ, chordal k w (E ℓ) = 1`.
    have hsum_E : (∑ ℓ ∈ Λ, (chordal k w (E ℓ)).toReal) = 1 := by
      have hbi : chordal k w (⋃ ℓ ∈ Λ, E ℓ) = 1 := by
        refine le_antisymm (measure_mono (subset_univ _) |>.trans_eq measure_univ) ?_
        rw [← measure_univ (μ := chordal k w)]
        refine measure_mono_ae ?_
        filter_upwards [hE_cover] with c ⟨ℓ, hℓ, hc⟩ _
        exact mem_biUnion hℓ hc
      rw [measure_biUnion_finset hE_disj (fun ℓ _ => hE_meas ℓ)] at hbi
      have := congrArg ENNReal.toReal hbi
      rw [ENNReal.toReal_sum (fun ℓ _ => measure_ne_top _ _), ENNReal.toReal_one] at this
      exact this
    have hsum_split : ∀ ℓ ∈ Λ, (chordal k w (E ℓ)).toReal =
        (chordal k w (E ℓ ∩ N6_3Box.Miss (Lbox ℓ (r_seq m')))).toReal +
        (chordal k w (E ℓ \ N6_3Box.Miss (Lbox ℓ (r_seq m')))).toReal := fun ℓ _ => by
      have hadd := measure_inter_add_diff (E ℓ) (N6_3Box.measurableSet_miss (Lbox ℓ (r_seq m'))) (μ := chordal k w)
      have := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
      exact this.symm
    have hreal_bound : 1 - (J_match n univ).toReal ≤ 1 / ((m : ℝ) + 1) := by
      have hJu : (J_match n univ).toReal = ∑ ℓ ∈ Λ, (subC ℓ n univ).toReal := by
        rw [hJ_univ, ENNReal.toReal_sum fun ℓ _ => measure_ne_top _ _]
      rw [hJu]
      conv_lhs => rw [← hsum_E]
      rw [← Finset.sum_sub_distrib]
      have hle_sum : (∑ ℓ ∈ Λ, ((chordal k w (E ℓ)).toReal - (subC ℓ n univ).toReal)) ≤
          (∑ ℓ ∈ Λ, (chordal k w (E ℓ \ N6_3Box.Miss (Lbox ℓ (r_seq m')))).toReal) +
          (Λ.card : ℝ) * (C * δ_seq m') := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        linarith [hsum_split ℓ hℓ, hper_ℓ ℓ hℓ]
      have h1 := hr_err m'
      have h2 : (Λ.card : ℝ) * (C * δ_seq m') ≤ 1 / (2 * ((m' : ℝ) + 1)) := by
        have hδm : δ_seq m' ≤ 1 / (4 * ((Λ.card : ℝ) + 1) * C * ((m' : ℝ) + 1)) := min_le_right _ _
        calc (Λ.card : ℝ) * (C * δ_seq m')
            ≤ ((Λ.card : ℝ) + 1) * (C * (1 / (4 * ((Λ.card : ℝ) + 1) * C * ((m' : ℝ) + 1)))) := by
              have hC0 : 0 ≤ C := hCpos.le
              have hδ0 : 0 ≤ δ_seq m' := (hδ_pos m').le
              have hL0 : (0 : ℝ) ≤ Λ.card := Nat.cast_nonneg _
              nlinarith [mul_le_mul_of_nonneg_left hδm hC0]
          _ = 1 / (4 * ((m' : ℝ) + 1)) := by
              field_simp [hCpos.ne', (show (Λ.card : ℝ) + 1 ≠ 0 by positivity), (show (m' : ℝ) + 1 ≠ 0 by positivity)]
          _ ≤ 1 / (2 * ((m' : ℝ) + 1)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hm_inv : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hm_le 1)
      have hhalf : 1 / (2 * ((m' : ℝ) + 1)) + 1 / (2 * ((m' : ℝ) + 1)) = 1 / ((m' : ℝ) + 1) := by
        field_simp <;> ring
      linarith
    have heq_sub : 1 - J_match n univ = ENNReal.ofReal (1 - (J_match n univ).toReal) := by
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hJ_le_one)]
    rw [heq_sub]
    exact (ENNReal.ofReal_le_ofReal hreal_bound).trans hm_lt
  choose J hJc _ hJerr using fun n => exists_coupling_extending (hJ1 n) (hJ2 n)
  refine ⟨J, ε, hJc, hε_lim, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem_lim
    (fun _ => bot_le) (fun n => hJerr n {p | AlignAt w (v n) (ε n) p.1 p.2 ∧
      (p.1.life = ⊤ → ∀ q : ℚ, p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
        p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal)} (hJalign n))

/-- The couplings of `n8_1_clause1_exact`, with the alignment alone. -/
theorem n8_1_clause1_aligned {k : ℝ} (hk : ordinary k) {w : Word} {v : ℕ → Word}
    (hm : Moving w v) (has : AllowedSplits k w v) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => AlignAt w (v n) (ε n) p.1 p.2) := by
  obtain ⟨J, ε, hJ, hε, hHP⟩ := n8_1_clause1_exact hk hm has
  exact ⟨J, ε, hJ, hε, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHP
    (fun _ => bot_le) (fun n => measure_mono fun p hp h => hp h.1)⟩

/-- The first clause of `IGBlueprint.n8_1`: for `ordinary k`, `Moving w v` and
`AllowedSplits k w v` there are couplings `J n` of `stageLaw k w` and `stageLaw k (v n)` and
`ε n → 0` such that `Align (ε n)` holds with probability tending to one. -/
theorem n8_1_clause1 {k : ℝ} (hk : ordinary k) {w : Word} {v : ℕ → Word}
    (hm : Moving w v) (has : AllowedSplits k w v) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => Align (ε n) p.1 p.2) := by
  obtain ⟨J, ε, hJ, hε, hHP⟩ := n8_1_clause1_aligned hk hm has
  exact ⟨J, ε, hJ, hε, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHP
    (fun _ => bot_le) (fun n => measure_mono fun p hp h => hp h.toAlign)⟩

end IGBlueprint.Lib.N8_1StageAlign
