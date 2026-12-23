import IGBlueprint.Lib.N36_3Close
import IGBlueprint.Lib.N36_3GapField
import IGBlueprint.Lib.N20_1J
import IGBlueprint.Lib.N29_1Near
import IGBlueprint.Lib.RadSewB
import IGBlueprint.Lib.GapContraction
import IGBlueprint.Lib.N24_1SurvivorCond
import IGBlueprint.Lib.N35_2Legal
import IGBlueprint.Lib.N21_1PairWindowRestart

/-!
# Node 36.3: the force point flows back to the birth tip

While the gap is interior the force point is carried by the Loewner flow, so its pull back does not
depend on the time; as the time decreases to the birth of the excursion it tends to the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew

/-- A force point in the Loewner flow, with its gap `V - W` in `[0, 2π]`. -/
structure ForceOn (W V : Angle) : Prop where
  hW : Continuous W
  hV : Continuous V
  range : ∀ t, V t - W t ∈ Icc 0 (2 * π)
  int : ∀ t : ℝ≥0, V t = V 0 + cotInt (fun s => V s - W s) t
  able : ∀ t : ℝ≥0, IntervalIntegrable
    (fun u : ℝ => Real.cot ((V u.toNNReal - W u.toNNReal) / 2)) volume 0 t

/-- While the gap is interior the pull back of the force point does not depend on the time. -/
theorem force_const {W V : Angle} (h : ForceOn W V) (hgen : ∀ t, diskGenerated W t) {s u : ℝ≥0}
    (hmid : ∀ t ∈ Icc s (s + u), V t - W t ∈ Ioo 0 (2 * π)) :
    radialInv W (s + u) (cis (V (s + u))) = radialInv W s (cis (V s)) := by
  set V' : Angle := fun x => V (s + x) with hV'
  set W' : Angle := shiftW W s with hW'
  have hW'c : Continuous W' := continuous_shiftW h.hW s
  have hV'c : Continuous V' := h.hV.comp (continuous_const.add continuous_id)
  have hXc : Continuous fun x : ℝ≥0 => V' x - W' x := hV'c.sub hW'c
  -- the gap stays in a compact band
  obtain ⟨α, hα, hαπ, hband⟩ : ∃ α : ℝ, 0 < α ∧ α < π ∧
      ∀ t ≤ u, V' t - W' t ∈ Icc α (2 * π - α) := by
    have hm : ContinuousOn (fun x : ℝ≥0 => min (V' x - W' x) (2 * π - (V' x - W' x)))
        (Icc 0 u) := (hXc.min (continuous_const.sub hXc)).continuousOn
    obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 bot_le) hm
    have hx : V' x0 - W' x0 ∈ Ioo 0 (2 * π) :=
      hmid (s + x0) ⟨le_self_add, add_le_add_right hx0.2 s⟩
    set m := min (V' x0 - W' x0) (2 * π - (V' x0 - W' x0)) with hm0
    have hm1 : 0 < m := lt_min hx.1 (sub_pos.2 hx.2)
    refine ⟨min m (π / 2), lt_min hm1 (half_pos Real.pi_pos),
      (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos), fun t ht => ?_⟩
    have h1 : m ≤ min (V' t - W' t) (2 * π - (V' t - W' t)) := hmin ⟨bot_le, ht⟩
    have h2 := (min_le_left m (π / 2)).trans h1
    exact ⟨h2.trans (min_le_left _ _), by linarith [h2.trans (min_le_right _ _)]⟩
  have hint : ∀ t ≤ u, V' t = V' 0 + cotInt (fun x => V' x - W' x) t := by
    intro t _
    simp only [hV', hW', shiftW, add_zero]
    rw [h.int (s + t), h.int s, add_assoc]
    congr 1
    unfold cotInt
    set f : ℝ → ℝ := fun v => Real.cot ((V v.toNNReal - W v.toNNReal) / 2) with hf
    have e : ∫ v in (0 : ℝ)..t, Real.cot ((V (s + v.toNNReal) - W (s + v.toNNReal)) / 2) =
        ∫ v in (s : ℝ)..(s + t : ℝ≥0), f v := by
      have h1 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t) f (s : ℝ)
      rw [add_zero, ← NNReal.coe_add] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le t.coe_nonneg] at hv
      simp only [hf, toNNReal_add hv.1]
    have h2 := intervalIntegral.integral_add_adjacent_intervals (h.able s)
      ((h.able s).symm.trans (h.able (s + t)))
    rw [e, ← h2]
  have hd := N20_1J.deriv_of_int (α := α) (β' := 2 * π - α) (T := u) hV'c hW'c hα (by linarith)
    hband hint
  have htend := (N20_1J.inv_circle (W := W') (T := u) (θ := fun r : ℝ => V' r.toNNReal)
    (hW'c.comp continuous_real_toNNReal).continuousOn hd hα hαπ fun r hr => by
      have hr' : r.toNNReal ≤ u := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]; exact hr.2
      exact hband _ hr').1
  simp only [Real.toNNReal_coe, Real.toNNReal_zero] at htend
  have hV0 : V' 0 = V s := by simp [hV']
  rw [hV0] at htend
  have hVu : V' u = V (s + u) := rfl
  rw [hVu] at htend
  set a := cis (V (s + u)) with ha
  have hcl : a ∈ closure D := mem_closure_D_cis _
  have : (𝓝[D] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto (radialInv W (s + u)) (𝓝[D] a) (𝓝 (radialInv W (s + u) a)) :=
    (((hgen (s + u)).1 a hcl).mono subset_closure).tendsto
  have h2 : Tendsto (radialInv W' u) (𝓝[D] a) (𝓝[closure D] (cis (V s))) :=
    tendsto_nhdsWithin_iff.2 ⟨htend, eventually_nhdsWithin_of_forall fun z hz =>
      subset_closure (radialInv_mem_D hW'c hz)⟩
  have h3 := ((hgen s).1 (cis (V s)) (mem_closure_D_cis _)).tendsto.comp h2
  refine tendsto_nhds_unique h1 (h3.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_))
  exact (radialInv_add h.hW hz).symm

/-- **The force point flows back to the tip at the birth of the excursion.** -/
theorem force_birth {W V : Angle} (h : ForceOn W V) (hgen : ∀ t, diskGenerated W t) {σ r : ℝ≥0}
    (hσr : σ ≤ r) (hend : V σ - W σ = 0 ∨ V σ - W σ = 2 * π)
    (hmid : ∀ s ∈ Ioc σ r, V s - W s ∈ Ioo 0 (2 * π)) :
    radialInv W r (cis (V r)) = radialTip W σ := by
  have hper : ∀ x : ℝ, cis (x + 2 * π) = cis x := fun x => by
    unfold cis
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcis : cis (V σ) = cis (W σ) := by
    rcases hend with e | e
    · rw [sub_eq_zero.1 e]
    · rw [show V σ = W σ + 2 * π by linarith, hper]
  rcases hσr.eq_or_lt with rfl | hlt
  · rw [hcis]
    rfl
  set x := radialInv W r (cis (V r)) with hx
  have hconst : ∀ s ∈ Ioc σ r, x = radialInv W s (cis (V s)) := by
    intro s hs
    have e : s + (r - s) = r := add_tsub_cancel_of_le hs.2
    have h1 := force_const h hgen (s := s) (u := r - s) fun t ht => by
      rw [e] at ht
      exact hmid t ⟨hs.1.trans_le ht.1, ht.2⟩
    rwa [e] at h1
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hF := (hgen σ).1
  have hwσ : cis (W σ) ∈ closure D := mem_closure_D_cis _
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousWithinAt_iff.1 (hF _ hwσ) ε hε
  set κ : ℝ := min (1 / 4) (δ / 80) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  -- a time `s` just after `σ`
  have hcisc : Continuous fun t : ℝ≥0 => cis (V t) := by
    have : Continuous cis := by
      unfold cis
      fun_prop
    exact this.comp h.hV
  obtain ⟨η, hη, hηP⟩ : ∃ η > 0, ∀ t : ℝ≥0, dist t σ < η →
      |W t - W σ| < κ ∧ dist (cis (V t)) (cis (V σ)) < δ / 4 := by
    have h1 : ∀ᶠ t in 𝓝 σ, |W t - W σ| < κ :=
      (h.hW.tendsto σ).eventually (Metric.ball_mem_nhds _ hκ0)
    have h2 : ∀ᶠ t in 𝓝 σ, dist (cis (V t)) (cis (V σ)) < δ / 4 :=
      (hcisc.tendsto σ).eventually (Metric.ball_mem_nhds _ (by positivity))
    exact Metric.eventually_nhds_iff.1 (h1.and h2)
  set c : ℝ≥0 := min (r - σ) (min (η / 2).toNNReal (κ ^ 2).toNNReal) with hc
  have hc0 : 0 < c := lt_min (tsub_pos_of_lt hlt)
    (lt_min (Real.toNNReal_pos.2 (by positivity)) (Real.toNNReal_pos.2 (by positivity)))
  have hcη : (c : ℝ) ≤ η / 2 := by
    have : c ≤ (η / 2).toNNReal := (min_le_right _ _).trans (min_le_left _ _)
    exact (NNReal.coe_le_coe.2 this).trans_eq (Real.coe_toNNReal _ (by positivity))
  have hcκ : (c : ℝ) ≤ κ ^ 2 := by
    have : c ≤ (κ ^ 2).toNNReal := (min_le_right _ _).trans (min_le_right _ _)
    exact (NNReal.coe_le_coe.2 this).trans_eq (Real.coe_toNNReal _ (by positivity))
  have hnear : ∀ t : ℝ≥0, t ≤ c → |W (σ + t) - W σ| < κ ∧
      dist (cis (V (σ + t))) (cis (V σ)) < δ / 4 := by
    intro t ht
    refine hηP _ ?_
    rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg t.coe_nonneg]
    exact lt_of_le_of_lt ((NNReal.coe_le_coe.2 ht).trans hcη) (half_lt_self hη)
  have hs : σ + c ∈ Ioc σ r := ⟨lt_add_of_pos_right _ hc0,
    (add_le_add_right (min_le_left _ _) σ).trans_eq (add_tsub_cancel_of_le hσr)⟩
  set W' : Angle := shiftW W σ with hW'
  have hW'c : Continuous W' := continuous_shiftW h.hW σ
  have hosc : ∀ v ∈ Icc (0 : ℝ) c, |W' v.toNNReal - W' 0| ≤ κ := by
    intro v hv
    have hv' : v.toNNReal ≤ c := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hv.1]; exact hv.2
    simp only [hW', shiftW, add_zero]
    exact (hnear _ hv').1.le
  have hinc := N29_1.radialInv_near_of_osc hW'c hκ0 (min_le_left _ _) hcκ hosc
  set b := cis (V (σ + c)) with hb
  have hbcl : b ∈ closure D := mem_closure_D_cis _
  have : (𝓝[D] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hbcl
  have h1 : Tendsto (radialInv W (σ + c)) (𝓝[D] b) (𝓝 x) := by
    rw [hconst _ hs]
    exact (((hgen (σ + c)).1 b hbcl).mono subset_closure).tendsto
  refine le_of_tendsto (h1.dist tendsto_const_nhds) ?_
  have hev : ∀ᶠ z in 𝓝[D] b, dist z b < δ / 4 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds b (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with z hz hzD
  have hmem : radialInv W' c z ∈ D := radialInv_mem_D hW'c hzD
  have h2 : dist (radialInv W' c z) (cis (W σ)) < δ := by
    have h3 : dist (radialInv W' c z) z ≤ 20 * κ := by
      rw [dist_eq_norm]; exact hinc z hzD
    have h4 : dist b (cis (W σ)) < δ / 4 := by
      rw [← hcis]; exact (hnear c le_rfl).2
    have h5 : 20 * κ ≤ δ / 4 := by
      have := min_le_right (1 / 4 : ℝ) (δ / 80)
      rw [← hκ] at this
      linarith
    have h6 := dist_triangle4 (radialInv W' c z) z b (cis (W σ))
    linarith
  rw [radialInv_add h.hW hzD]
  exact (hFδ (subset_closure hmem) h2).le

/-- A bare branch carries its force point in the flow. -/
theorem ae_birthPoint {K : ℝ} (hK : 0 < K) (z : SeedList) (hG : ∀ q, interiorGraph K .bare (z q))
    (k : ℕ) : ∀ᵐ h ∂Word.bare.field K, BirthPoint K z h k := by
  set a := Word.bare.circular K (z k) with ha
  have hlen : a.data.length = 3 := rfl
  set j : a.Idx := ⟨1, by omega⟩ with hj
  have hturn : a.turns j = 0 := rfl
  have hleg := (hG k).1
  rw [← ha] at hleg
  have hflow : ∀ᵐ r ∂radial K 0 a, r.life = ⊤ ∧ ∀ t : ℝ≥0,
      noCollisionTime (r.gap a j) t ∧ r.V j.val t = a.v j + cotInt (r.gap a j) t := by
    obtain ⟨P, hP, F, X, hX, hXc, hL⟩ :=
      N21_1Pair.exists_radialCode_experiment (μ := 0) hK hleg.1 (N35_2.legal_not_killed hleg)
    letI : IsProbabilityMeasure P := hP
    rw [← hL]
    apply N21_1Pair.ae_radial_of_experiment hX.2.1 hXc
    filter_upwards [hX.2.2.2.2] with c hx
    have hlife := N35_2.life_top_of_legal hleg hx
    exact ⟨hlife, fun t => (hx.2 t (by simp [hlife])).2.2.1 j⟩
  have hsol := N24_1.ae_radial_solves_all (μ := 0) hK hleg
  have hlaw := radialTarget_law hK (hG k)
  rw [← ha, HasLawOn] at hlaw
  rw [← hlaw.2] at hflow hsol
  filter_upwards [ae_of_ae_map hlaw.1 hflow, ae_of_ae_map hlaw.1 hsol] with h h1 h2
  intro σ r hσr hend hmid
  set R := radialTarget K .bare (z k) h with hR
  have hX : ∀ t, R.V 1 t - R.W t = R.gap a j t := fun t => by
    have h0 : a.offset j = 0 := by simp [CircleWord.offset, hturn]
    have hj1 : j.val = 1 := rfl
    simp only [Radial.gap, h0, hj1, add_zero]
  have hgap : ∀ t, gapAt R 1 t = 2 * π - (R.V 1 t - R.W t) := fun t => by
    unfold gapAt fullTurn
    ring
  have hforce : ForceOn R.W (R.V 1) := by
    have hfun : (fun s => R.V 1 s - R.W s) = R.gap a j := funext hX
    refine ⟨h2.2.1, h2.2.2.1 1, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · have := (h2.2.2.2.2.2 j t (by rw [h1.1]; exact le_top)).range t
      rw [hX]
      simpa only [Real.toNNReal_coe] using this
    · have e0 : R.V 1 0 = a.v j := h2.2.2.2.2.1 j
      rw [e0, hfun]
      exact (h1.2 t).2
    · have hXc : Continuous (R.gap a j) := by
        rw [← hfun]
        exact (h2.2.2.1 1).sub h2.2.1
      have := GapContraction.intervalIntegrable_cot hXc (h1.2 t).1
      rw [← hfun] at this
      exact this
  have hgen : ∀ t, diskGenerated R.W t := fun t =>
    h2.1.2 t (by rw [h1.1]; exact ENNReal.coe_lt_top)
  refine force_birth hforce hgen hσr ?_ fun s hs => ?_
  · rcases hend with e | e
    · rw [hgap] at e
      exact Or.inr (by linarith)
    · rw [hgap] at e
      unfold fullTurn at e
      exact Or.inl (by linarith)
  · have := hmid s hs
    rw [hgap] at this
    unfold fullTurn at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

end IGBlueprint.Lib.N36_3
