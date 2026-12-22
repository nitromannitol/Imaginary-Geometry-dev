/-
Node 8.2, up side, card 32a: a step of the changed pass keeps the far mark as the last left entry.
At the start this is the single extra ray of the changed wall.  A connector step keeps it surely,
and a long step keeps it outside an event whose probability tends to zero as the mark goes far.
-/
import IGBlueprint.Lib.N8_2ArcStep
import IGBlueprint.Lib.N8_2Up

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode connectX idCode)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)
open IGBlueprint.Lib.N42_1StageChartCode (chartCode)
open IGBlueprint.Lib.N42_1WordReads (rewordC)
open IGBlueprint.Lib.N8_2Up (farLeft)
open IGBlueprint.Lib.N8_2FarInv (dropFar dropFar_farLeft)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- The far mark is the last left entry, strictly beyond every other left mark, and left of the
tip. -/
def LastFar (b : ℝ) (z : CodedCursor) : Prop :=
  z.2.1 = N8_2Up.farLeft (N8_2FarInv.dropFar z.2.1) (farOf z) b ∧ farOf z < 0 ∧
    ∀ p ∈ (N8_2FarInv.dropFar z.2.1).left, farOf z < p.1

theorem lastFar_of {z : CodedCursor} {b x : ℝ} {l : List (ℝ × ℝ)}
    (h : z.2.1.left = l ++ [(x, b)]) (hx : x < 0) (hl : ∀ p ∈ l, x < p.1) : LastFar b z := by
  have hf : farOf z = x := by
    unfold farOf
    rw [h, List.getLast?_concat, Option.getD_some]
  have hd : (dropFar z.2.1).left = l := by
    show z.2.1.left.dropLast = l
    rw [h, List.dropLast_concat]
  refine ⟨?_, hf ▸ hx, fun p hp => ?_⟩
  · rw [hf]
    have e : farLeft (dropFar z.2.1) x b = ⟨(dropFar z.2.1).left ++ [(x, b)], z.2.1.right⟩ := rfl
    rw [e, hd, ← h]
  · rw [hf]
    exact hl p (hd ▸ hp)

/-- The changed wall starts with its far mark as the last left entry. -/
theorem start_lastFar {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) {c : ℝ}
    (hc : 0 < c ∧ ∀ i, w.pos i < c) (h : HField) :
    LastFar (-2 * w.top) (startState k (w.changeTop c) h).1 := by
  have hb : ∀ x ∈ w.steps, x.1 < c := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hx
    rw [← hi]
    exact hc.2 i
  refine lastFar_of (l := (passWord k .left w).left) (x := -c) ?_ (neg_lt_zero.2 hc.1) ?_
  · show (passWord k .left (w.changeTop c)).left = _
    rw [N8_2Up.passWord_changeTop k w hb]
    rfl
  · intro p hp
    have e : (passWord k .left w).left =
        ((w.change fun x => -2 + x).marks .left) := by
      simp [passWord, Side.select]
    rw [e] at hp
    unfold Wall.marks at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact neg_lt_zero.2 hc.1
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show y ∈ w.steps.map _ from hy)
      have := hb x hx
      simp only [Side.sign]
      linarith

/-! ## The far force point stays beyond the others -/

/-- Two solutions of the boundary flow driven by `W`.  The farther one keeps distance `m` from the
driver, so their gap at most halves while the nearer one moves by at most `m / 2`. -/
private theorem gap_pos {V U W : ℝ≥0 → ℝ} {x ξ m : ℝ} {T : ℝ≥0} (hT : 0 < T)
    (hV : Continuous V) (hU : Continuous U) (hm : 0 < m) (hx : ξ < x)
    (hVW : ∀ s < T, V s ≤ W s) (hUW : ∀ s < T, U s ≤ W s - m)
    (hVe : ∀ s < T, V s = x + ∫ r in (0:ℝ)..s, 2 / (V r.toNNReal - W r.toNNReal))
    (hUe : ∀ s < T, U s = ξ + ∫ r in (0:ℝ)..s, 2 / (U r.toNNReal - W r.toNNReal))
    (hVi : ∀ s < T, IntervalIntegrable (fun r : ℝ => 2 / (V r.toNNReal - W r.toNNReal)) volume 0 s)
    (hUi : ∀ s < T, IntervalIntegrable (fun r : ℝ => 2 / (U r.toNNReal - W r.toNNReal)) volume 0 s) :
    U T < V T := by
  have hsub : ∀ {f : ℝ → ℝ}, (∀ s < T, IntervalIntegrable f volume 0 (s:ℝ)) →
      ∀ u s : ℝ≥0, u ≤ s → s < T →
        IntervalIntegrable f volume u s ∧
        ∫ r in (u:ℝ)..s, f r = (∫ r in (0:ℝ)..s, f r) - ∫ r in (0:ℝ)..u, f r := by
    intro f hf u s hus hs
    have h1 := hf u (hus.trans_lt hs)
    have h2 := hf s hs
    exact ⟨h1.symm.trans h2, (intervalIntegral.integral_interval_sub_left h2 h1).symm⟩
  have hmem : ∀ u s : ℝ≥0, u ≤ s → s < T → ∀ r ∈ Icc (u:ℝ) s, r.toNNReal < T := by
    intro u s _ hs r hr
    refine lt_of_le_of_lt ?_ hs
    exact Real.toNNReal_le_iff_le_coe.2 hr.2
  have hD0 : V 0 - U 0 = x - ξ := by
    rw [hVe 0 hT, hUe 0 hT]
    simp
  -- one short time step loses at most half of the gap
  have hstep : ∀ u s : ℝ≥0, u ≤ s → s < T → V u - V s ≤ m / 2 → 0 < V u - U u →
      (V u - U u) / 2 ≤ V s - U s := by
    intro u s hus hs hVm hD
    obtain ⟨t, ht, hmax⟩ := (isCompact_Icc (a := u) (b := s)).exists_isMaxOn
      (nonempty_Icc.2 hus) (hV.sub hU).continuousOn
    have hMu : V u - U u ≤ V t - U t := hmax (left_mem_Icc.2 hus)
    have hM : 0 < V t - U t := hD.trans_le hMu
    have htT : t < T := ht.2.trans_lt hs
    obtain ⟨iV, eV⟩ := hsub hVi t s ht.2 hs
    obtain ⟨iU, eU⟩ := hsub hUi t s ht.2 hs
    have hdiff : (V t - U t) - (V s - U s) =
        ∫ r in (t:ℝ)..s, (2 / (U r.toNNReal - W r.toNNReal) -
          2 / (V r.toNNReal - W r.toNNReal)) := by
      rw [intervalIntegral.integral_sub iU iV, eU, eV, hVe t htT, hVe s hs, hUe t htT, hUe s hs]
      ring
    have hle : (∫ r in (t:ℝ)..s, (2 / (U r.toNNReal - W r.toNNReal) -
          2 / (V r.toNNReal - W r.toNNReal))) ≤
        ∫ r in (t:ℝ)..s, (V t - U t) / m * -(2 / (V r.toNNReal - W r.toNNReal)) := by
      refine intervalIntegral.integral_mono_on (NNReal.coe_le_coe.2 ht.2) (iU.sub iV)
        (iV.neg.const_mul _) fun r hr => ?_
      have hrT := hmem t s ht.2 hs r hr
      have htr : t ≤ r.toNNReal :=
        (Real.le_toNNReal_iff_coe_le (t.2.trans hr.1)).2 hr.1
      have hrs : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
      have hDr : V r.toNNReal - U r.toNNReal ≤ V t - U t :=
        hmax ⟨ht.1.trans htr, hrs⟩
      obtain ⟨g, hg⟩ : ∃ g, g = W r.toNNReal - V r.toNNReal := ⟨_, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d, d = W r.toNNReal - U r.toNNReal := ⟨_, rfl⟩
      have hg0 : 0 ≤ g := by rw [hg]; exact sub_nonneg.2 (hVW _ hrT)
      have hdm : m ≤ d := by rw [hd]; linarith [hUW _ hrT]
      have hd0 : 0 < d := hm.trans_le hdm
      have e1 : V r.toNNReal - W r.toNNReal = -g := by rw [hg]; ring
      have e2 : U r.toNNReal - W r.toNNReal = -d := by rw [hd]; ring
      have hdg : d - g ≤ V t - U t := by rw [hd, hg]; linarith
      rw [e1, e2, div_neg, div_neg, neg_neg]
      rcases hg0.lt_or_eq with hgp | hgz
      · have h1 : (d - g) / d ≤ (V t - U t) / m := by
          rcases le_total (d - g) 0 with h | h
          · exact (div_nonpos_of_nonpos_of_nonneg h hd0.le).trans (div_nonneg hM.le hm.le)
          · exact div_le_div₀ hM.le hdg hm hdm
        have h2 : -(2 / d) - -(2 / g) = (d - g) / d * (2 / g) := by
          field_simp
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (div_nonneg zero_le_two hg0)
      · rw [← hgz, div_zero, neg_zero, sub_zero, mul_zero]
        exact neg_nonpos.2 (div_nonneg zero_le_two hd0.le)
    have hint : (∫ r in (t:ℝ)..s, (V t - U t) / m * -(2 / (V r.toNNReal - W r.toNNReal))) =
        (V t - U t) / m * (V t - V s) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, eV, hVe t htT,
        hVe s hs]
      ring
    have hVt : V t ≤ V u := by
      obtain ⟨-, eV'⟩ := hsub hVi u t ht.1 htT
      have h0 : (∫ r in (u:ℝ)..t, 2 / (V r.toNNReal - W r.toNNReal)) ≤ 0 := by
        have h := intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.2 ht.1)
          (f := fun r : ℝ => -(2 / (V r.toNNReal - W r.toNNReal))) fun r hr =>
          neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos zero_le_two
            (sub_nonpos.2 (hVW _ (hmem u t ht.1 htT r hr))))
        rw [intervalIntegral.integral_neg] at h
        linarith
      rw [eV'] at h0
      rw [hVe t htT, hVe u (hus.trans_lt hs)]
      linarith
    have h3 : (V t - U t) / m * (V t - V s) ≤ (V t - U t) / 2 := by
      refine (mul_le_mul_of_nonneg_left (show V t - V s ≤ m / 2 by linarith)
        (div_nonneg hM.le hm.le)).trans_eq ?_
      field_simp
    have h4 := (hdiff.trans_le hle).trans (hint.trans_le h3)
    linarith
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc (a := (0:ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous hV.continuousOn)
    (m / 2) (half_pos hm)
  have hiter : ∀ n : ℕ, ∀ s < T, (s:ℝ) ≤ n * δ → (x - ξ) * (1/2) ^ n ≤ V s - U s := by
    intro n
    induction n with
    | zero =>
      intro s hs h
      have h0 : s = 0 := by
        have : (s:ℝ) = 0 := le_antisymm (by simpa using h) s.2
        exact_mod_cast this
      rw [h0, hD0, pow_zero, mul_one]
    | succ n ih =>
      intro s hs h
      have hus : s - δ.toNNReal ≤ s := tsub_le_self
      have huT : s - δ.toNNReal < T := hus.trans_lt hs
      have hcoe : ((s - δ.toNNReal : ℝ≥0) : ℝ) = max ((s:ℝ) - δ) 0 := by
        rw [NNReal.coe_sub_def, Real.coe_toNNReal δ hδ.le]
      have hu : ((s - δ.toNNReal : ℝ≥0) : ℝ) ≤ n * δ := by
        rw [hcoe]
        refine max_le ?_ (mul_nonneg n.cast_nonneg hδ.le)
        push_cast at h
        linarith
      have hih := ih _ huT hu
      have hpos : 0 < V (s - δ.toNNReal) - U (s - δ.toNNReal) :=
        (mul_pos (sub_pos.2 hx) (pow_pos (by norm_num) n)).trans_le hih
      have hdist : dist (s - δ.toNNReal) s ≤ δ := by
        rw [NNReal.dist_eq, hcoe, abs_le]
        have h1 := le_max_left ((s:ℝ) - δ) 0
        have h2 : max ((s:ℝ) - δ) 0 ≤ s := max_le (by linarith) s.2
        constructor <;> linarith
      have hVd := hunif _ ⟨zero_le, huT.le⟩ s ⟨zero_le, hs.le⟩ hdist
      rw [Real.dist_eq] at hVd
      have h := hstep _ s hus hs ((le_abs_self _).trans hVd) hpos
      rw [pow_succ, ← mul_assoc]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((T:ℝ) / δ)
  have hall : ∀ s < T, (x - ξ) * (1/2) ^ n ≤ V s - U s := fun s hs =>
    hiter n s hs ((NNReal.coe_le_coe.2 hs.le).trans ((div_le_iff₀ hδ).1 hn))
  haveI : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT⟩
  have hlim : (x - ξ) * (1/2) ^ n ≤ V T - U T :=
    ge_of_tendsto ((hV.sub hU).continuousWithinAt (s := Iio T) (x := T))
      (by filter_upwards [self_mem_nhdsWithin] with s hs using hall s hs)
  have := mul_pos (sub_pos.2 hx) (pow_pos (show (0:ℝ) < 1/2 by norm_num) n)
  linarith

/-- Under the stage law of the lifted word, the far force point ends left of the tip and strictly
beyond the other left force points, as soon as the driver stays in a ball not reaching it. -/
theorem far_last_ae {k : ℝ} (hk : ordinary k) {v : Word} {ξ b : ℝ}
    (hw : (farLeft v ξ b).ready) (hL : ∀ p ∈ v.left, ξ < p.1) (R : ℝ) :
    ∀ᵐ a ∂stageLaw k (farLeft v ξ b), a.life < ⊤ →
      (∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life → |a.W q| ≤ R) → ξ < -R →
      lastPt v.left.length a < 0 ∧
        ∀ i : Fin v.left.length, lastPt v.left.length a < lastPt i a := by
  have hA : MeasurableSet {a : Stage | a.life < ⊤} :=
    measurableSet_lt PathMeasurable.measurable_life measurable_const
  have hB : Measurable fun a : Stage =>
      ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life → |a.W q| ≤ R :=
    Measurable.forall fun q =>
      (measurableSet_setOf.1 (measurableSet_le measurable_const
        PathMeasurable.measurable_life)).imp
      (measurableSet_setOf.1 (measurableSet_le (measurable_stage_W q).abs measurable_const))
  have hC : Measurable fun a : Stage => lastPt v.left.length a < 0 ∧
      ∀ i : Fin v.left.length, lastPt v.left.length a < lastPt i a :=
    (measurableSet_setOf.1 (measurableSet_lt (measurable_lastPt _) measurable_const)).and
      (Measurable.forall fun i : Fin v.left.length =>
        measurableSet_setOf.1 (measurableSet_lt (measurable_lastPt _) (measurable_lastPt i)))
  have hmeas : MeasurableSet {a : Stage | a.life < ⊤ →
      (∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life → |a.W q| ≤ R) → ξ < -R →
      lastPt v.left.length a < 0 ∧
        ∀ i : Fin v.left.length, lastPt v.left.length a < lastPt i a} :=
    measurableSet_setOf.2 ((measurableSet_setOf.1 hA).imp (hB.imp (measurable_const.imp hC)))
  obtain ⟨e, X, ⟨hXm, ⟨Fl, B, hSC⟩, hfg⟩, hlaw⟩ :
      IsStageLaw k (farLeft v ξ b) (stageLaw k (farLeft v ξ b)) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 _ hw.1).2.exists
  rw [← hlaw.2, ae_map_iff hXm.aemeasurable hmeas]
  filter_upwards [hfg, hSC.2.2.2.2.2] with ω h1 h2
  intro hl hR hξ
  have hp := h2.isForcePath
  have hlen : v.left.length < (farLeft v ξ b).left.length := by simp [N8_2Up.farLeft]
  let j : Fin (farLeft v ξ b).left.length := ⟨v.left.length, hlen⟩
  have hxj : (farLeft v ξ b).xL j = ξ := by simp [Word.xL, N8_2Up.farLeft, j]
  have hl0 : (X ω).life ≠ 0 := fun h0 => hw.2 (hp.threshold_of_eq_zero h0)
  have ht0 : 0 < (X ω).life.toNNReal := ENNReal.toNNReal_pos hl0 hl.ne
  have htl : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hl.ne
  have hlt : ∀ s : ℝ≥0, s < (X ω).life.toNNReal → (s : ℝ≥0∞) < (X ω).life := fun s hs => by
    rw [← htl]; exact ENNReal.coe_lt_coe.2 hs
  have hR' : ∀ s ≤ (X ω).life.toNNReal, |(X ω).W s| ≤ R := fun s hs =>
    le_of_rat (f := fun u => |(X ω).W u|) h1.1.1.abs fun q hq =>
      hR q (by rw [← htl]; exact ENNReal.coe_le_coe.2 (hq.trans hs))
  have hint : ∀ i : Fin (farLeft v ξ b).left.length, ∀ s : ℝ≥0, s < (X ω).life.toNNReal →
      IntervalIntegrable (fun r : ℝ => 2 / ((X ω).V .left i r.toNNReal - (X ω).W r.toNNReal))
        volume 0 s := by
    intro i s hs
    refine ((hp.integrable_gapL (hlt s hs) i).const_mul (-2)).congr (fun r _ => ?_)
    show -2 * ((X ω).W r.toNNReal - (X ω).V .left i r.toNNReal)⁻¹ =
      2 / ((X ω).V .left i r.toNNReal - (X ω).W r.toNNReal)
    rw [div_eq_mul_inv, ← neg_sub ((X ω).W r.toNNReal) ((X ω).V .left i r.toNNReal), inv_neg]
    ring
  have hle : ∀ i : Fin (farLeft v ξ b).left.length, ∀ s : ℝ≥0, s < (X ω).life.toNNReal →
      (X ω).V .left i s ≤ (X ω).W s := fun i s hs => hp.vL_le_w (hlt s hs) i
  have heq : ∀ i : Fin (farLeft v ξ b).left.length, ∀ s : ℝ≥0, s < (X ω).life.toNNReal →
      (X ω).V .left i s = (farLeft v ξ b).xL i +
        ∫ r in (0:ℝ)..s, 2 / ((X ω).V .left i r.toNNReal - (X ω).W r.toNNReal) :=
    fun i s hs => hp.vL_eq (hlt s hs) i
  have hcont : ∀ i : ℕ, Continuous ((X ω).V .left i) := fun i => h1.1.2.1 _ _
  have hfar : ∀ s : ℝ≥0, s < (X ω).life.toNNReal → (X ω).V .left v.left.length s ≤ ξ := by
    intro s hs
    have h0 : (∫ r in (0:ℝ)..s,
        2 / ((X ω).V .left v.left.length r.toNNReal - (X ω).W r.toNNReal)) ≤ 0 := by
      have h := intervalIntegral.integral_nonneg (μ := volume) (show (0:ℝ) ≤ s from s.2)
        (f := fun r : ℝ => -(2 / ((X ω).V .left v.left.length r.toNNReal - (X ω).W r.toNNReal)))
        fun r hr => neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.2
          (hle j _ (lt_of_le_of_lt (Real.toNNReal_le_iff_le_coe.2 hr.2) hs))))
      rw [intervalIntegral.integral_neg] at h
      linarith
    have h := heq j s hs
    rw [hxj] at h
    change (X ω).V .left v.left.length s = ξ + _ at h
    linarith
  have hfarT : (X ω).V .left v.left.length (X ω).life.toNNReal ≤ ξ := by
    haveI : (𝓝[<] (X ω).life.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    exact le_of_tendsto ((hcont v.left.length).continuousWithinAt (s := Iio _))
      (by filter_upwards [self_mem_nhdsWithin] with s hs using hfar s hs)
  have hlast : ∀ n : ℕ, lastPt n (X ω) =
      (X ω).V .left n (X ω).life.toNNReal - (X ω).W (X ω).life.toNNReal := by
    intro n
    unfold lastPt
    rw [StageLaw.reg_eq (hcont n), StageLaw.reg_eq h1.1.1]
  refine ⟨?_, fun i => ?_⟩
  · rw [hlast]
    have := abs_le.1 (hR' _ le_rfl)
    linarith
  · rw [hlast, hlast]
    refine sub_lt_sub_right ?_ _
    have hi : (i:ℕ) < (farLeft v ξ b).left.length := i.2.trans hlen
    have hxi : (farLeft v ξ b).xL ⟨i, hi⟩ = v.xL i := by
      show ((v.left ++ [(ξ, b)])[(i:ℕ)]'hi).1 = (v.left[(i:ℕ)]'i.2).1
      exact congrArg Prod.fst (List.getElem_append_left i.2)
    have hξi : ξ < v.xL i := hL _ (List.getElem_mem i.2)
    refine gap_pos (W := (X ω).W) (x := v.xL i) (ξ := ξ) (m := -(ξ + R)) ht0 (hcont i)
      (hcont v.left.length) (by linarith) hξi (hle ⟨i, hi⟩) (fun s hs => ?_)
      (fun s hs => ?_) (heq j |> fun h s hs => hxj ▸ h s hs) (hint ⟨i, hi⟩) (hint j)
    · have h1 := hfar s hs
      have h2 := (abs_le.1 (hR' s hs.le)).1
      linarith
    · have h := heq ⟨i, hi⟩ s hs
      rw [hxi] at h
      exact h

/-! ## One step keeps the far mark last -/

theorem rewordC_farLeft_left (a : Stage) (v : Word) (ξ b : ℝ) (t : ℝ≥0) :
    (rewordC a (farLeft v ξ b) t).left =
      (rewordC a v t).left ++
        [(StageLaw.reg (a.V .left v.left.length) t - StageLaw.reg a.W t, b)] := by
  have e := dropFar_rewordC a v ξ b t
  have e' : (rewordC a (farLeft v ξ b) t).left.dropLast = (rewordC a v t).left :=
    congrArg Word.left e
  have hlen : (farLeft v ξ b).left.length = v.left.length + 1 := by simp [N8_2Up.farLeft]
  have hne : (rewordC a (farLeft v ξ b) t).left ≠ [] := by
    refine List.ne_nil_of_length_pos ?_
    simp [N42_1WordReads.rewordC, hlen]
  rw [← e']
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  congr 1
  congr 1
  rw [List.getLast_eq_getElem]
  unfold N42_1WordReads.rewordC
  dsimp only
  rw [List.getElem_ofFn]
  have hi : (List.ofFn fun i : Fin (farLeft v ξ b).left.length =>
      (StageLaw.reg (a.V .left i) t - StageLaw.reg a.W t, (farLeft v ξ b).ρL i)).length - 1 =
      v.left.length := by simp [hlen]
  refine Prod.ext ?_ ?_
  · show StageLaw.reg (a.V .left ((List.ofFn _).length - 1)) t - _ = _
    rw [hi]
  · show ((v.left ++ [(ξ, b)])[(List.ofFn _).length - 1]'_).2 = b
    simp only [hi]
    rw [List.getElem_append_right le_rfl]
    simp

private theorem lastFar_next {v : Word} {ξ b : ℝ} (hξ0 : ξ < 0) (hL : ∀ p ∈ v.left, ξ < p.1)
    (F : C(K, Sph)) (past : Curve) (a : Stage)
    (h : a.life < ⊤ → lastPt v.left.length a < 0 ∧
      ∀ i : Fin v.left.length, lastPt v.left.length a < lastPt i a) :
    LastFar b (next (farLeft v ξ b) F past a) := by
  unfold next
  split_ifs with hl
  · exact lastFar_of (l := v.left) (x := ξ) rfl hξ0 hL
  · obtain ⟨h0, hlt⟩ := h (lt_top_iff_ne_top.2 hl)
    refine lastFar_of (l := (rewordC a v a.life.toNNReal).left) (x := lastPt v.left.length a)
      (rewordC_farLeft_left a v ξ b _) h0 fun p hp => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact hlt i

/-- A connector step, or the stop before the last connector, keeps the far mark surely. -/
private theorem lastFar_nonready {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered)
    (hrdy : ¬ v.ready) {ξ b : ℝ} (hb : b ≠ 0) (hw : (farLeft v ξ b).ordered) (hξ0 : ξ < 0)
    (hL : ∀ p ∈ v.left, ξ < p.1) (hR : ∀ p ∈ v.right, ξ < p.1) (F : C(K, Sph)) (past : Curve)
    (h : HField) :
    LastFar b (holdFar k ((F, farLeft v ξ b, false, past), h)).1 := by
  have hnr : ¬ (farLeft v ξ b).ready := fun h =>
    hrdy ((N8_2Lift.ready_farLeft_iff (fun p hp => (hL p hp).le) hξ0).1 h)
  have hE' := N8_2Up.connectSites_farLeft v hξ0 b
  have hfar : lastConn (dropCur (F, farLeft v ξ b, false, past)) ↔
      lastConn (F, v, false, past) := by
    have : dropCur (F, farLeft v ξ b, false, past) = (F, v, false, past) := by
      show (F, dropFar (farLeft v ξ b), false, past) = _
      rw [dropFar_farLeft]
    rw [this]
  by_cases hE : v.sites .left ∩ Side.left.ray = ∅
  · rw [holdFar, if_pos (hfar.2 ⟨rfl, hrdy, hE⟩)]
    exact lastFar_of (l := v.left) (x := ξ) rfl hξ0 hL
  have h2 : ¬ lastConn (dropCur (F, farLeft v ξ b, false, past)) := fun h => hE (hfar.1 h).2.2
  have hne : (v.sites .left ∩ Side.left.ray).Nonempty := Set.nonempty_iff_ne_empty.2 hE
  have hE'ne : (farLeft v ξ b).sites .left ∩ Side.left.ray ≠ ∅ := by
    rw [hE']; exact (Set.insert_nonempty _ _).ne_empty
  obtain ⟨x, hx⟩ : ∃ x, x = connectX .left v := ⟨_, rfl⟩
  have hx' : connectX .left (farLeft v ξ b) = x := by
    rw [hx]
    unfold N7_3Geometry.connectX
    rw [hE', N8_2Up.sInf_abs_insert hne (N8_2Up.abs_le_of_far hL)]
  have hfin : (v.sites .left ∩ Side.left.ray).Finite := by
    refine (v.left.finite_toSet.image Prod.fst).subset ?_
    rintro e ⟨⟨c, hc⟩, -⟩
    exact ⟨(e, c), hc, rfl⟩
  obtain ⟨e, heE, he⟩ := (hne.image abs).csInf_mem (hfin.image abs)
  have he0 : e < 0 := by
    have h3 : 0 < Side.left.sign * e := heE.2
    simp only [Side.sign] at h3
    linarith
  have hxe : x = e := by
    rw [hx]
    unfold N7_3Geometry.connectX
    rw [← he, abs_of_neg he0]
    simp [Side.sign]
  have hxlt : ξ < x := by
    obtain ⟨⟨c, hc⟩, -⟩ := heE
    rw [hxe]
    exact hL _ hc
  have hroot : N42_1RootCode.root k (farLeft v ξ b) x =
      farLeft (N42_1RootCode.root k v x) (ξ - x) b := by
    rw [N7_3Pocket.root_eq hw, N7_3Pocket.root_eq hv]
    exact N8_2NewRoot.newRootFar k hk v ξ b x hb hξ0 hxlt hL hR
  have hstep : (holdFar k ((F, farLeft v ξ b, false, past), h)).1 =
      (compCode (F, N42_1RecordOperations.translateCode x),
        farLeft (N42_1RootCode.root k v x) (ξ - x) b, false,
        past.join (mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))) := by
    rw [holdFar, if_neg h2]
    unfold stepCode
    dsimp only
    rw [if_neg (by simp : ¬ (false = true)), if_neg hnr, if_neg hE'ne, hx', hroot]
  rw [hstep]
  refine lastFar_of (l := (N42_1RootCode.root k v x).left) (x := ξ - x) rfl
    (sub_neg.2 hxlt) fun p hp => ?_
  rw [N7_3Pocket.root_eq hv] at hp
  unfold Word.atNewRoot Steps.word at hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
  show ξ - x < InteractingSLE.flowLineXL (v.heights k) v.breaks x i
  unfold InteractingSLE.flowLineXL
  refine Fin.cases ?_ (fun i => ?_) i
  · exact sub_neg.2 hxlt
  · refine (sub_lt_sub_right ?_ x : ξ - x < _ - x)
    have h1 := (Finset.mem_filter.1 (((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet
      (v.heights k) v.breaks).filter (· < x)).orderEmbOfFin_mem rfl (Fin.rev i))).1
    have h3 := (Finset.mem_filter.1 h1).1
    rcases Finset.mem_insert.1 h3 with h4 | h4
    · exact h4 ▸ hξ0
    · obtain ⟨q, hq, hqy⟩ := List.mem_map.1 (List.mem_toFinset.1 h4)
      rw [← hqy]
      exact (List.mem_append.1 hq).elim (hL q) (hR q)

private theorem ready_left_mark {w : Word} (hrdy : w.ready) (htot : w.total .left ≤ -2) :
    ∃ i : Fin w.left.length, w.xL i < 0 ∧ ∀ j : Fin w.left.length, j ≤ i := by
  have hlen : 0 < w.left.length := by
    by_contra h0
    have he : w.left = [] := List.eq_nil_of_length_eq_zero (by omega)
    have : w.total .left = 0 := by
      have : w.atSide .left = [] := he
      unfold Word.total
      rw [Finset.sum_eq_zero]
      intro i _
      exact absurd i.2 (by simp [this])
    linarith
  let i : Fin w.left.length := ⟨w.left.length - 1, by omega⟩
  have hmax : ∀ j : Fin w.left.length, j ≤ i := fun j => by
    have := j.2
    exact Fin.le_def.2 (by simp only [i]; omega)
  refine ⟨i, ?_, hmax⟩
  have hanti : Antitone w.xL := hrdy.1.1
  have hle : ∀ j, w.xL j ≤ 0 := hrdy.1.2.1
  refine lt_of_le_of_ne (hle i) fun h0 => hrdy.2 (Or.inl ?_)
  have hall : ∀ j : Fin w.left.length, w.xL j = 0 := fun j =>
    le_antisymm (hle j) (h0 ▸ hanti (hmax j))
  have hfil : Finset.univ.filter (fun j : Fin w.left.length => w.xL j = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => hall j
  rw [hfil]
  exact htot

private theorem measurableEq_Data (v : Word) : MeasurableEq (Data v) := by
  refine ⟨?_⟩
  have h : Set.diagonal (Data v) = {p | p.1.1 = p.2.1} ∩ ({p | ∀ q, p.1.2.1 q = p.2.2.1 q} ∩
      ({p | ∀ i q, p.1.2.2.1 i q = p.2.2.2.1 i q} ∩
      ({p | ∀ i q, p.1.2.2.2.1 i q = p.2.2.2.2.1 i q} ∩
      {p | ∀ q, p.1.2.2.2.2 q = p.2.2.2.2.2 q}))) := by
    ext p
    simp only [Set.mem_diagonal_iff, Set.mem_inter_iff, Set.mem_setOf_eq, Prod.ext_iff, funext_iff]
  rw [h]
  refine (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
  · refine measurableSet_setOf.2 (Measurable.forall fun q =>
      measurableSet_setOf.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop)))
  · refine measurableSet_setOf.2 (Measurable.forall fun i => Measurable.forall fun q =>
      measurableSet_setOf.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop)))
  · refine measurableSet_setOf.2 (Measurable.forall fun i => Measurable.forall fun q =>
      measurableSet_setOf.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop)))
  · refine measurableSet_setOf.2 (Measurable.forall fun q =>
      measurableSet_setOf.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop)))

/-- **Card 32a.** One step of the changed pass keeps the far mark as the last left entry, outside
an event whose probability tends to zero as the mark goes to `-∞`. -/
theorem step_keeps_far {k : ℝ} (hk : ordinary k) {v : Word} (hv : N7_3Base.PassWordOK k .left v)
    (htot : v.total .left < -2) {b : ℝ} (hb : b ≠ 0) {ξ : ℕ → ℝ} (hξ : Tendsto ξ atTop atBot)
    (hvξ : ∀ n, N7_3Base.PassWordOK k .left (N8_2Up.farLeft v (ξ n) b)) (F : C(K, Sph))
    (past : Curve) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ n,
      ((N8_2Up.farLeft v (ξ n) b).field k) {h |
        ¬ LastFar b (holdFar k ((F, N8_2Up.farLeft v (ξ n) b, false, past), h)).1} ≤ δ n := by
  classical
  haveI := N7_3Base.isProbabilityMeasure_word_field hk.1 v
  have hlist : ∀ l : List (ℝ × ℝ), ∀ᶠ n in atTop, ∀ p ∈ l, ξ n < p.1 := fun l =>
    (l.finite_toSet.eventually_all).2 fun p _ => hξ.eventually (eventually_lt_atBot p.1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hξ.eventually (eventually_lt_atBot (-1))).and
    (hlist v.left)).and (hlist v.right))
  suffices h : ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ n, N ≤ n →
      ((farLeft v (ξ n) b).field k) {h |
        ¬ LastFar b (holdFar k ((F, farLeft v (ξ n) b, false, past), h)).1} ≤ e n by
    obtain ⟨e, he, hc⟩ := h
    refine ⟨fun n => if N ≤ n then e n else 1, he.congr' ?_, fun n => ?_⟩
    · filter_upwards [eventually_ge_atTop N] with n hn
      rw [if_pos hn]
    · show _ ≤ (if N ≤ n then e n else 1)
      split_ifs with h
      · exact hc n h
      · haveI := N7_3Base.isProbabilityMeasure_word_field hk.1 (farLeft v (ξ n) b)
        exact prob_le_one
  have hξ0 : ∀ n, N ≤ n → ξ n < 0 := fun n hn => (hN n hn).1.1.trans (by norm_num)
  by_cases hrdy : v.ready
  swap
  · refine ⟨fun _ => 0, tendsto_const_nhds, fun n hn => ?_⟩
    have he : {h : HField |
        ¬ LastFar b (holdFar k ((F, farLeft v (ξ n) b, false, past), h)).1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hh (lastFar_nonready hk.1 hv.1 hrdy hb (hvξ n).1
        (hξ0 n hn) (hN n hn).1.2 (hN n hn).2 F past h)
    rw [he, measure_empty]
  have hμv : (v.field k).map (fun h : HField => sampleStage (k, v, h)) = stageLaw k v :=
    map_sample hk hrdy
  have hprob : IsProbabilityMeasure (stageLaw k v) := by
    rw [← hμv]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_sample k v).aemeasurable).2
      inferInstance
  have htotR : -2 < v.total .right := by
    obtain ⟨r, hr, he⟩ := N6_3.exists_cum_eq_total v .right
    have h : avoid k ≤ v.cum .right r := hv.2 r hr
    rw [he] at h
    unfold avoid at h
    linarith [hk.1]
  have hfin : ∀ᵐ a ∂stageLaw k v, a.life < ⊤ := by
    obtain ⟨i, hi, hmax⟩ := ready_left_mark hrdy htot.le
    exact N8_2Mirror.leftFiniteLife hk.1 v hrdy i hi hmax htot.le htotR
  have hbad := tendsto_Good_compl hk.1 hv.1 hfin
  haveI := measurableEq_Data v
  have hrdyN : ∀ n, (farLeft v (ξ (n + N)) b).ready := fun n =>
    (N8_2Lift.ready_farLeft_iff (fun p hp => ((hN _ (Nat.le_add_left N n)).1.2 p hp).le)
      (hξ0 _ (Nat.le_add_left N n))).2 hrdy
  have htv := fun R : ℕ => N8_2TV.farStage_tv_on (N8_2FarSetup.farStage hk.1) (c := b)
    (x := fun n => ξ (n + N)) hrdy hrdyN (hξ.comp (tendsto_add_atTop_nat N)) (R : ℝ)
  choose δ hδ hTV using htv
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ → ℝ≥0∞, β = fun (R n : ℕ) =>
      if ξ n < -(R:ℝ) then 2 * stageLaw k v (stepGood v R)ᶜ + δ R (n - N) else 1 := ⟨_, rfl⟩
  refine ⟨fun n => ⨅ R, β R n, ?_, fun n hn => le_iInf fun R => ?_⟩
  · refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨R, hR⟩ := ((ENNReal.tendsto_nhds_zero.1 hbad) _ hε4).exists
    have hδ' := ENNReal.tendsto_nhds_zero.1 ((hδ R).comp (tendsto_sub_atTop_nat N))
      (ε/2) (ENNReal.div_pos hε.ne' (by norm_num))
    filter_upwards [hδ', hξ.eventually (eventually_lt_atBot (-(R:ℝ)))] with n h1 h2
    refine (iInf_le _ R).trans ?_
    rw [hβ]
    dsimp only
    rw [if_pos h2]
    have h3 : 2 * stageLaw k v (stepGood v R)ᶜ ≤ ε / 2 := by
      refine (mul_le_mul_right hR 2).trans_eq ?_
      have h4 : ε / 4 = ε / 2 / 2 := by
        rw [show (4:ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
          mul_assoc]
      rw [two_mul, h4]
      exact ENNReal.add_halves _
    exact (add_le_add h3 h1).trans_eq (ENNReal.add_halves _)
  haveI := N7_3Base.isProbabilityMeasure_word_field hk.1 (farLeft v (ξ n) b)
  rw [hβ]
  dsimp only
  split_ifs with hR
  swap
  · exact prob_le_one
  obtain ⟨m, hm⟩ : ∃ m, n = m + N := ⟨n - N, (Nat.sub_add_cancel hn).symm⟩
  have hmN : n - N = m := by omega
  rw [hmN]
  have hw : (farLeft v (ξ n) b).ready := by rw [hm]; exact hrdyN m
  have hμf : ((farLeft v (ξ n) b).field k).map
      (fun h : HField => sampleStage (k, farLeft v (ξ n) b, h)) =
        stageLaw k (farLeft v (ξ n) b) := map_sample hk hw
  have hT : TVLe ((stageLaw k (farLeft v (ξ n) b)).map (stepObs v))
      ((stageLaw k v).map (stepObs v)) (δ R m + stageLaw k v (stepGood v R)ᶜ) := by
    have h := hTV R (stepGood v R) (measurableSet_stepGood v R) (Data v) (stepObs v)
      (measurable_stepObs v) (fun a a' ha hag => stepGood_agree ha hag) m
    rw [← hm] at h
    exact h
  have hB : stageLaw k (farLeft v (ξ n) b) (stepGood v R)ᶜ ≤
      2 * stageLaw k v (stepGood v R)ᶜ + δ R m := by
    have h3 : stageLaw k (farLeft v (ξ n) b) (stepGood v R)ᶜ ≤
        (stageLaw k (farLeft v (ξ n) b)).map (stepObs v) (Small v R)ᶜ := by
      rw [Measure.map_apply (measurable_stepObs v) (measurableSet_Small v R).compl]
      refine measure_mono_ae ?_
      filter_upwards [ae_Regular hk.1 hw.1] with a ha
      intro hG hS
      exact hG ⟨ha.1, hS⟩
    have h4 : (stageLaw k v).map (stepObs v) (Small v R)ᶜ ≤ stageLaw k v (stepGood v R)ᶜ := by
      rw [Measure.map_apply (measurable_stepObs v) (measurableSet_Small v R).compl]
      exact measure_mono fun a ha hG => ha hG.2
    have h5 := hT ((Small v R)ᶜ.indicator 1)
      (measurable_one.indicator (measurableSet_Small v R).compl)
      (fun x => indicator_le_self' (fun _ _ => zero_le) x)
    rw [lintegral_indicator_one (measurableSet_Small v R).compl,
      lintegral_indicator_one (measurableSet_Small v R).compl] at h5
    refine h3.trans (h5.trans ((add_le_add h4 le_rfl).trans_eq ?_))
    rw [two_mul, add_comm (δ R m), add_assoc]
  have hsub : ∀ᵐ h ∂(farLeft v (ξ n) b).field k,
      ¬ LastFar b (holdFar k ((F, farLeft v (ξ n) b, false, past), h)).1 →
      sampleStage (k, farLeft v (ξ n) b, h) ∈ (stepGood v R)ᶜ := by
    have hae : ∀ᵐ a ∂stageLaw k (farLeft v (ξ n) b),
        a ∈ Regular (farLeft v (ξ n) b) ∧ (a.life < ⊤ →
          (∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life → |a.W q| ≤ R) → ξ n < -(R:ℝ) →
          lastPt v.left.length a < 0 ∧
            ∀ i : Fin v.left.length, lastPt v.left.length a < lastPt i a) :=
      (ae_Regular hk.1 hw.1).and (far_last_ae hk hw (hN n hn).1.2 R)
    rw [← hμf] at hae
    filter_upwards [ae_of_ae_map (measurable_sample k _).aemeasurable hae] with h ha
    intro hne hG
    obtain ⟨haR, hlast⟩ := ha
    obtain ⟨-, hq⟩ := (mem_Good haR).1 hG
    apply hne
    rw [holdFar_ready hrdy hw]
    exact lastFar_next (hξ0 n hn) (hN n hn).1.2 F past _
      fun hl => hlast hl (fun q hq' => (hq q hq').1) hR
  refine le_trans (measure_mono_ae (t := (fun h => sampleStage (k, farLeft v (ξ n) b, h)) ⁻¹'
    (stepGood v R)ᶜ) ?_) ?_
  · filter_upwards [hsub] with h hh
    exact hh
  · rw [← Measure.map_apply (measurable_sample k _) (measurableSet_stepGood v R).compl, hμf]
    exact hB

end IGBlueprint.Lib.N8_2Arc
