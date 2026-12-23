import IGBlueprint.Lib.N10_6FinDer
import IGBlueprint.Lib.N10_6FinCost
import IGBlueprint.Lib.N10_6FinTv
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N7_1Final

/-!
# Node 10.6, part G: the cost of a reversal

`reverse_cost`: the reversal of a chord with two force points is absolutely continuous with respect
to the chord with the exchanged word, with a power cost which does not depend on the positions. For
`k = 4` the two laws agree (node 7.1). For `k < 4` the density is a product of powers of two side
derivatives (node 6.5, a hypothesis here); these lie between `1 / 48` and `48 / h` off the event
that the chord comes within the relative distance `h` of one of the two points, and this event has
probability at most `C h^a` for both laws (node 10.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N15_3
open N9_2 (approaches)

/-! ### The caps for bounded words -/

/-- The boundary estimate on both sides for words with bounded cumulatives. -/
theorem cap_both {k B r : ℝ} (hk : ordinary k) (hB : 0 ≤ B) (hr : -2 < r) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ w : Word, w.ready →
      (∀ s z, 0 ≤ z → r ≤ w.cum s z ∧ w.cum s z ≤ B) → ∀ x : ℝ, x ≠ 0 →
      ∀ h ∈ Ioo (0 : ℝ) (1 / 8), chordal k w (approaches x h) ≤ ENNReal.ofReal (C * h ^ a) := by
  obtain ⟨a, C, ha, hC, hcap⟩ := N10_1.cap_estimate k B r r hk hB hr
  have key : ∀ w : Word, w.ready → (∀ s z, 0 ≤ z → r ≤ w.cum s z ∧ w.cum s z ≤ B) →
      ∀ x : ℝ, 0 < x → ∀ h ∈ Ioo (0 : ℝ) (1 / 8),
        chordal k w (approaches x h) ≤ ENNReal.ofReal (C * h ^ a) := by
    intro w hw hc x hx h hh
    have h1 := hcap w hw (fun z hz => (hc _ z hz).2) x hx (fun z hz => (hc _ z hz.1).1)
      (fun z hz => (hc _ z (by linarith)).1) h hh
    have := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
    rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k w) _)]
    exact ENNReal.ofReal_le_ofReal h1
  refine ⟨a, C, ha, hC, fun w hw hc x hx h hh => ?_⟩
  rcases hx.lt_or_gt with hx | hx
  swap
  · exact key w hw hc x hx h hh
  have h1 := key w.swap (N5_4.swap_ready w hw) (fun s z hz => by
    rw [N5_4.cum_swap]; exact hc _ z hz) (-x) (neg_pos.2 hx) h hh
  rw [chordal_swap hk.1 hw.1] at h1
  refine le_trans ?_ ((Measure.le_map_apply (measurable_cmap iso_mirror).aemeasurable _).trans h1)
  refine measure_mono ?_
  rintro c ⟨z, hz, hzb⟩
  refine ⟨-(star z), ?_, ?_⟩
  · show pt (-(star z)) ∈ (cmap iso_mirror c).trace
    rw [← mirror_pt, ← map_eq_cmap iso_mirror, N7_1C.trace_map _ iso_mirror.continuous]
    exact ⟨pt z, hz, rfl⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hzb ⊢
    have e : -(star z) - ((-x : ℝ) : ℂ) = -star (z - (x : ℂ)) := by
      simp
      ring
    rw [e, norm_neg, norm_star, abs_neg]
    exact hzb

/-! ### The end exchange near a point -/

theorem approach_flip {c : Curve} {x h : ℝ} (hx : x ≠ 0) (hh : h < 1 / 2)
    (H : changeEnds c ∈ approaches (-x⁻¹) h) : c ∈ approaches x (2 * h) := by
  obtain ⟨z, hz, hzb⟩ := H
  have hxa : 0 < |x| := abs_pos.2 hx
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [Metric.mem_ball, dist_eq_norm, abs_neg, abs_inv] at hzb
  have e1 : z - ((-x⁻¹ : ℝ) : ℂ) = z + (x : ℂ)⁻¹ := by push_cast; ring
  rw [e1] at hzb
  have hn : ‖(x : ℂ)⁻¹‖ = |x|⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hlow : |x|⁻¹ / 2 < ‖z‖ := by
    have h1 : ‖(x : ℂ)⁻¹‖ ≤ ‖z + (x : ℂ)⁻¹‖ + ‖z‖ := by
      have : (x : ℂ)⁻¹ = (z + (x : ℂ)⁻¹) - z := by ring
      calc ‖(x : ℂ)⁻¹‖ = ‖(z + (x : ℂ)⁻¹) - z‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    rw [hn] at h1
    have h2 : h * |x|⁻¹ < 1 / 2 * |x|⁻¹ := mul_lt_mul_of_pos_right hh (inv_pos.2 hxa)
    linarith
  have hz0 : 0 < ‖z‖ := lt_trans (by positivity) hlow
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hz' : pt z ∈ (changeEnds c).trace := hz
  rw [N6_6Pocket.trace_changeEnds] at hz'
  obtain ⟨q, hq, hqe⟩ := hz'
  have hq' : q = pt (-z⁻¹) := by
    rw [← N3_2.exchange_exchange q, hqe, N6_3.exchange_pt hzne]
  refine ⟨-z⁻¹, by rw [hq'] at hq; exact hq, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have e2 : -z⁻¹ - (x : ℂ) = -(z⁻¹ * x * (z + (x : ℂ)⁻¹)) := by field_simp; ring
  rw [e2, norm_neg, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hh0 : 0 < h := by
    have h3 : 0 < h * |x|⁻¹ := (norm_nonneg _).trans_lt hzb
    exact (pos_iff_pos_of_mul_pos h3).2 (inv_pos.2 hxa)
  have h4 : ‖z‖⁻¹ < 2 * |x| := by
    rw [inv_lt_comm₀ hz0 (by positivity), mul_inv]
    linarith
  calc ‖z‖⁻¹ * |x| * ‖z + (x : ℂ)⁻¹‖ < ‖z‖⁻¹ * |x| * (h * |x|⁻¹) :=
        mul_lt_mul_of_pos_left hzb (by positivity)
    _ = ‖z‖⁻¹ * h := by field_simp
    _ < 2 * |x| * h := mul_lt_mul_of_pos_right h4 hh0
    _ = 2 * h * |x| := by ring

/-! ### The powers -/

theorem rpow_between {q D e : ℝ} (hq : 1 ≤ q) (h1 : q⁻¹ ≤ D) (h2 : D ≤ q) :
    q ^ (-|e|) ≤ D ^ e ∧ D ^ e ≤ q ^ |e| := by
  have hq0 : 0 < q := by linarith
  have hD : 0 < D := (inv_pos.2 hq0).trans_le h1
  have hl1 : Real.log D ≤ Real.log q := Real.log_le_log hD h2
  have hl2 : -Real.log q ≤ Real.log D := by
    rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.2 hq0) h1
  have h3 : |Real.log D * e| ≤ Real.log q * |e| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨hl2, hl1⟩) (abs_nonneg _)
  rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hD]
  constructor
  · refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 h3).1
    linarith
  · exact Real.exp_le_exp.2 (abs_le.1 h3).2

variable {L R x y : ℝ}

theorem powers_two (k : ℝ) (hx : 0 < x) (hy : 0 < y) (c : Curve) :
    powers k (.two L R x y) c = sideD c (-y⁻¹) ^ reversalExponent k (-R) *
      sideD c (-(-x)⁻¹) ^ reversalExponent k (-L) := by
  have h1 : sideTilt k (Word.two L R x y).right c =
      ∏ _i : Fin 1, sideD c (-y⁻¹) ^ reversalExponent k (-R) :=
    Finset.prod_congr rfl fun i _ => by
      rw [Subsingleton.elim (α := Fin 1) i 0]
      exact ite_eq_right hy.ne'
  have h2 : sideTilt k (Word.two L R x y).left c =
      ∏ _i : Fin 1, sideD c (-(-x)⁻¹) ^ reversalExponent k (-L) :=
    Finset.prod_congr rfl fun i _ => by
      rw [Subsingleton.elim (α := Fin 1) i 0]
      exact ite_eq_right (neg_ne_zero.2 hx.ne')
  rw [powers, h1, h2, Fin.prod_univ_one, Fin.prod_univ_one]

theorem two_legal (hx : 0 < x) (hy : 0 < y) (hL : -2 < L) (hR : -2 < R) :
    (Word.two L R x y).legal := by
  refine ⟨two_ordered hx hy, ?_⟩
  rintro (_ | _) z _
  · rw [two_cum_left hx]; split_ifs
    exacts [hL, by norm_num]
  · rw [two_cum_right hy]; split_ifs
    exacts [hR, by norm_num]

theorem two_atMostOne : (Word.two L R x y).atMostOne := by
  rintro (_ | _) a ⟨⟨u, ha⟩, -⟩ b ⟨⟨v, hb⟩, -⟩
  · have h1 := congrArg Prod.fst (List.mem_singleton.1 (show (a, u) ∈ [(-x, L)] from ha))
    have h2 := congrArg Prod.fst (List.mem_singleton.1 (show (b, v) ∈ [(-x, L)] from hb))
    exact h1.trans h2.symm
  · have h1 := congrArg Prod.fst (List.mem_singleton.1 (show (a, u) ∈ [(y, R)] from ha))
    have h2 := congrArg Prod.fst (List.mem_singleton.1 (show (b, v) ∈ [(y, R)] from hb))
    exact h1.trans h2.symm

theorem two_bounds (hx : 0 < x) (hy : 0 < y) (s : Side) (z : ℝ) :
    min 0 (min L R) ≤ (Word.two L R x y).cum s z ∧
      (Word.two L R x y).cum s z ≤ max 0 (max L R) := by
  cases s
  · rw [two_cum_left hx]; split_ifs
    exacts [⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_right _ _)⟩, ⟨min_le_left _ _, le_max_left _ _⟩]
  · rw [two_cum_right hy]; split_ifs
    exacts [⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩, ⟨min_le_left _ _, le_max_left _ _⟩]

/-! ### The cost -/

/-- **The cost of a reversal.** -/
theorem reverse_cost
    (h65 : ∀ (k : ℝ) (w : Word), flowing k → w.legal → w.atMostOne → ReversalByPowers k w)
    {k : ℝ} (hk : ordinary k) (hL : -2 < L) (hR : -2 < R) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ε, ReverseCost k L R ε C δ := by
  rcases hk.2.eq_or_lt with h4 | h4
  · subst h4
    refine ⟨1, 1, one_pos, one_pos, fun ε x y hxy => ?_⟩
    intro v A p _ _ hAp
    have h1 := (N7_1Final.n7_1.2.1 v (two_legal hxy.1 hxy.2.1 hL hR) two_atMostOne).2
    rw [h1, one_mul, Real.rpow_one]
    exact hAp
  have hr : -2 < min 0 (min L R) := lt_min (by norm_num) (lt_min hL hR)
  obtain ⟨a, C₁, ha, hC₁, hcap⟩ := cap_both (B := max 0 (max L R)) hk (le_max_left _ _) hr
  set e₁ := reversalExponent k (-R) with he₁
  set e₂ := reversalExponent k (-L) with he₂
  obtain ⟨C, δ, hC, hδ, -, hcost⟩ := tilt_cost (a := a) (C₀ := 2 * (C₁ * 2 ^ a))
    (m := |e₁| + |e₂|) ha (by positivity) (by positivity)
  refine ⟨C, δ, hC, hδ, fun ε x y hxy => ?_⟩
  obtain ⟨hx, hy, -, -⟩ := hxy
  intro v A p hA hp hAp
  have hv : v.legal := two_legal hx hy hL hR
  have hvc : v.check.legal := N7_1K.legal_check hv
  have hvr := N5_2.ready_of_legal hv
  have hvcr := N5_2.ready_of_legal hvc
  have i1 : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  have i2 : IsProbabilityMeasure (chordal k v.check) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hvc.1
  have me := N17_2Rev.measurable_changeEnds
  have i3 : IsProbabilityMeasure (reverseLaw (chordal k v)) :=
    (Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 i1
  have hbv : ∀ s z, 0 ≤ z → min 0 (min L R) ≤ v.cum s z ∧ v.cum s z ≤ max 0 (max L R) :=
    fun s z _ => two_bounds hx hy s z
  have hbc : ∀ s z, 0 ≤ z →
      min 0 (min L R) ≤ v.check.cum s z ∧ v.check.cum s z ≤ max 0 (max L R) := by
    intro s z hz
    obtain ⟨t, ht, e⟩ := N7_1K.cum_check v s.opp hz
    rw [show s.opp.opp = s by cases s <;> rfl] at e
    rw [e]
    exact hbv _ t ht
  have hy0 : y ≠ 0 := hy.ne'
  have hx0 : -x ≠ 0 := neg_ne_zero.2 hx.ne'
  have hy1 : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy0)
  have hx1 : -(-x)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx0)
  refine hcost (chordal k v.check) (reverseLaw (chordal k v)) (powers k v)
    (h65 k v ⟨hk.1, h4⟩ hv two_atMostOne)
    (fun h => (approaches (-y⁻¹) h)ᶜ ∩ (approaches (-(-x)⁻¹) h)ᶜ)
    (fun h => (N10_1.measurableSet_approaches _ _).compl.inter
      (N10_1.measurableSet_approaches _ _).compl) ?_ A p hA hp hAp
  intro h hh
  have hh0 : 0 < h := hh.1
  have hh8 : h ∈ Ioo (0 : ℝ) (1 / 8) := ⟨hh.1, by linarith [hh.2]⟩
  have hh2 : 2 * h ∈ Ioo (0 : ℝ) (1 / 8) := ⟨by linarith, by linarith [hh.2]⟩
  have hsum : ENNReal.ofReal (C₁ * (2 * h) ^ a) + ENNReal.ofReal (C₁ * (2 * h) ^ a) =
      ENNReal.ofReal (2 * (C₁ * 2 ^ a) * h ^ a) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) hh0.le]
    congr 1; ring
  have hle : ENNReal.ofReal (C₁ * h ^ a) ≤ ENNReal.ofReal (C₁ * (2 * h) ^ a) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hh0.le (by linarith) ha.le) hC₁.le)
  rw [compl_inter, compl_compl, compl_compl]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsum]
    exact (measure_union_le _ _).trans (add_le_add ((hcap _ hvcr hbc _ hy1 h hh8).trans hle)
      ((hcap _ hvcr hbc _ hx1 h hh8).trans hle))
  · rw [← hsum]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [reverseLaw, Measure.map_apply me (N10_1.measurableSet_approaches _ _)]
      exact (measure_mono fun c hc => approach_flip hy0 (by linarith [hh.2]) hc).trans
        (hcap _ hvr hbv _ hy0 _ hh2)
    · rw [reverseLaw, Measure.map_apply me (N10_1.measurableSet_approaches _ _)]
      exact (measure_mono fun c hc => approach_flip hx0 (by linarith [hh.2]) hc).trans
        (hcap _ hvr hbv _ hx0 _ hh2)
  · filter_upwards [N4_5I.C3a k v.check hk hvcr hvc] with c hg hcG
    have hch : halfChord c := ⟨hg.2.1, hg.2.2.1, hg.2.2.2.1⟩
    have hq1 : 1 ≤ 48 / h := by rw [le_div_iff₀ hh0]; linarith [hh.2]
    have hD : ∀ u : ℝ, u ≠ 0 → c ∈ (approaches u h)ᶜ → (48 / h)⁻¹ ≤ sideD c u ∧
        sideD c u ≤ 48 / h := by
      intro u hu hcu
      have hoff : ∀ z ∈ Metric.ball (u : ℂ) (h * |u|), pt z ∉ c.trace :=
        fun z hz hzt => hcu ⟨z, hzt, hz⟩
      refine ⟨?_, N9_3Fin.sideD_le hg.1 hch hu hh0 hoff⟩
      refine le_trans ?_ (sideD_ge hg.1 hch
        (hoff _ (Metric.mem_ball_self (mul_pos hh0 (abs_pos.2 hu)))))
      rw [inv_div]
      linarith [hh.2]
    obtain ⟨p1, p2⟩ := hD _ hy1 hcG.1
    obtain ⟨q1, q2⟩ := hD _ hx1 hcG.2
    have b1 := rpow_between (e := e₁) hq1 p1 p2
    have b2 := rpow_between (e := e₂) hq1 q1 q2
    have hq0 : 0 < 48 / h := by linarith
    rw [powers_two k hx hy, ← he₁, ← he₂, neg_add, Real.rpow_add hq0, Real.rpow_add hq0]
    exact ⟨mul_le_mul b1.1 b2.1 (by positivity) (le_trans (by positivity) b1.1),
      mul_le_mul b1.2 b2.2 (le_trans (by positivity) b2.1) (by positivity)⟩

end IGBlueprint.Lib.N10_6Fin
