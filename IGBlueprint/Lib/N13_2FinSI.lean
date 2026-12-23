import IGBlueprint.Lib.N13_2FinSH

/-!
# Node 13.2: both end segments of a chord follow given stubs

`across`: a point at a level has a short extension to the other side. `rev_pos`: positivity through the reversal.
`zz_rev`: the reversal of a stub followed by a path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (trace_join simple_join map_facts start_mem finish_mem)
open IGBlueprint.Lib.N42_1Fin (start_join finish_join)
open IGBlueprint.Lib.N8_2Fin (join_assoc' map_join')
open IGBlueprint.Lib.N17_2Chart (mem_half)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### Extensions across a level -/

/-- A short radial segment. -/
theorem radial {z : ℂ} (hz : z ∈ H) {s : ℝ} (hs : s ≠ 0) {V : Set Sph} (hV : IsOpen V) (h : pt z ∈ V) :
    ∃ q : Curve, q.start = pt z ∧ q.finish ≠ pt z ∧ q.trace ⊆ V ∧ q.Simple ∧
      ∀ p ∈ q.trace, p ≠ pt z → ∃ w ∈ H, p = pt w ∧ 0 < s * (Real.log ‖w‖ - Real.log ‖z‖) := by
  have hz0 : z ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hc : Continuous fun x : ℝ => (Real.exp (s * x) : ℂ) * z := by fun_prop
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), pt ((Real.exp (s * x) : ℂ) * z) ∈ V :=
    ((OnePoint.continuous_coe.comp hc).tendsto 0).eventually (hV.mem_nhds (by
      show pt ((Real.exp (s * 0) : ℂ) * z) ∈ V
      rw [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]; exact h))
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hg : Continuous fun t : ℝ => (Real.exp (s * (η / 2 * t)) : ℂ) * z := hc.comp (continuous_const.mul continuous_id)
  have hinj : Function.Injective fun t : ℝ => (Real.exp (s * (η / 2 * t)) : ℂ) * z := fun x y e => by
    have h3 := mul_right_cancel₀ hz0 e
    have h4 := Real.exp_injective (by exact_mod_cast h3)
    exact mul_left_cancel₀ (by positivity : η / 2 ≠ 0) (mul_left_cancel₀ hs h4)
  have e0 : (Real.exp (s * (η / 2 * 0)) : ℂ) * z = z := by simp
  refine ⟨cv _ hg, ?_, ?_, ?_, cv_simple _ hinj.injOn, ?_⟩
  · rw [cv_start, e0]
  · rw [cv_finish]
    exact fun e => one_ne_zero (hinj ((pt_injective e).trans e0.symm))
  · rw [cv_trace]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine h2 (?_ : dist (η / 2 * t) 0 < η)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) ht.1)]
    nlinarith [ht.2]
  · rw [cv_trace]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ hne
    have ht0 : 0 < t := ht.1.lt_of_ne fun e => hne (by rw [← e]; exact congrArg pt e0)
    refine ⟨_, ?_, rfl, ?_⟩
    · show 0 < ((Real.exp (s * (η / 2 * t)) : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_pos (Real.exp_pos _) hz
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.log_mul (Real.exp_pos _).ne' hzn.ne', Real.log_exp]
      have : 0 < s * s := mul_self_pos.2 hs
      have h5 : 0 < η / 2 * t := by positivity
      nlinarith [mul_pos this h5]

theorem level_eq {h : ℝ} {p : Sph} (hp : p ∈ atLevel h) : level p = h := by
  obtain ⟨h0, h1⟩ := level_ne hp
  exact le_antisymm (not_lt.1 fun h2 => hp.1 (.inr ⟨h0, h2⟩)) (not_lt.1 fun h2 => hp.2 (.inr ⟨h1, h2⟩))

theorem level_pt (w : ℂ) : level (pt w) = Real.log ‖w‖ := rfl

/-- A point of the half-plane at a level, with an extension to the other side. -/
theorem across {h s : ℝ} (hs : s ≠ 0) {p : Sph} (hp : p ∈ atLevel h) (hpH : p ∈ half) {V : Set Sph} (hV : IsOpen V)
    (hpV : p ∈ V) : ∃ q : Curve, q.start = p ∧ q.finish ≠ p ∧ q.trace ⊆ V ∧ q.Simple ∧
      ∀ x ∈ q.trace, x ≠ q.start → x ≠ pt 0 ∧ x ≠ pole ∧ 0 < s * (level x - h) := by
  have hpp : pt (value p) = p := N17_2Chart.pt_value fun e => pole_half (e ▸ hpH)
  obtain ⟨q, q0, q1, q2, q3, q4⟩ := radial (z := value p) (mem_half.1 (hpp.symm ▸ hpH)) hs hV (hpp.symm ▸ hpV)
  rw [hpp] at q0 q1
  refine ⟨q, q0, q1, q2, q3, fun x hx hne => ?_⟩
  obtain ⟨w, hw, rfl, h1⟩ := q4 x hx (by rw [hpp, ← q0]; exact hne)
  refine ⟨fun e => ?_, OnePoint.coe_ne_infty w, ?_⟩
  · rw [pt_injective e] at hw; exact lt_irrefl (0 : ℝ) hw
  · rw [level_pt]
    have h2 := level_eq hp
    rw [← hpp, level_pt] at h2
    rwa [h2] at h1

/-- An extension inside the half-plane. -/
theorem ext_sub {c q : Curve} (hcq : c.finish = q.start) (hs : (c.join q).Simple) (hc : c.run '' Ioc 0 1 ⊆ half)
    (hq : q.trace ⊆ half) : (c.join q).run '' Ioc 0 1 ⊆ half := by
  rintro _ ⟨t, ht, rfl⟩
  have h1 : (c.join q).run t ∈ (c.join q).trace := ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
  rw [trace_join hcq] at h1
  rcases h1 with ⟨u, hu, e⟩ | h1
  · rcases hu.1.eq_or_lt with h2 | h2
    · have h3 : (c.join q).run 0 = c.run 0 := start_join hcq
      rw [← h2, ← h3] at e
      exact absurd (hs ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ e) ht.1.ne
    · rw [← e]; exact hc ⟨u, ⟨h2, hu.2⟩, rfl⟩
  · exact hq h1

/-! ### Reversal -/

/-- **Positivity through the reversal.** -/
theorem rev_pos {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (hσ : ∀ s j, avoid k ≤ σ s j) {E : Set Curve}
    (h : chordal k (S.turn.word (turnV σ)) {Z | changeEnds Z ∈ E} ≠ 0) : chordal k (S.word σ) E ≠ 0 := by
  intro h0
  obtain ⟨b, hb, R⟩ := rev_int hk hσ
  set T := toMeasurable (chordal k (S.word σ)) E with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT0 : chordal k (S.word σ) T = 0 := by rw [hT, measure_toMeasurable, h0]
  obtain ⟨m, e⟩ := R (T.indicator 1) (measurable_one.indicator hTm).aemeasurable
  rw [lintegral_indicator_one hTm, hT0] at e
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 := (lintegral_eq_zero_iff' m).1 ((mul_eq_zero.1 e.symm).resolve_left hb0)
  refine h (measure_mono_null (fun Z hZ => ?_) (ae_iff.1 h1))
  show ¬ (rw' k S σ (changeEnds Z) * T.indicator 1 (changeEnds Z) = 0)
  rw [show T.indicator (1 : Curve → ℝ≥0∞) (changeEnds Z) = 1 from
    Set.indicator_of_mem (show changeEnds Z ∈ T from subset_toMeasurable _ _ hZ) _, mul_one]
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

theorem through_congr {c : Curve} {A B : Set Sph} (h : ∀ t ∈ unitInterval, c.run t ∈ A ↔ c.run t ∈ B) :
    c.through A = c.through B := by
  unfold Curve.through Curve.firstTime
  congr 3
  ext t
  exact and_congr_right fun ht => h t ht

/-- The reversed path, in the chart seen from infinity. -/
theorem zz_rev {b : Curve} {h : SphereMap} {r : Side → ℝ → ℝ} (sb : Stub b) (hs : Slit b h r) {Z : Curve}
    (hZ : Middle Z) : (zz b h (changeEnds Z)).rev = (Z.map (Mx id h)).join b.rev ∧
      (Z.map (Mx id h)).finish = b.rev.start := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have hC := N9_4Fin.middle_ends hZ
  obtain ⟨z1, z2, z3, z4⟩ := zz_facts sb hs hC
  have hf := mx_fine N7_3Fin.Emb.id rfl sb hs
  have hr : (changeEnds Z).rev = Z.map exchange := by
    show (Z.rev.map exchange).rev = _
    rw [N3_2.rev_map hK (by rw [N10_7Fin.rev_trace]; exact hZ.1.2.2) Fine.exch.cont, N6_5Fin.rev_rev]
  constructor
  · show (b.join ((changeEnds Z).map h)).rev = _
    rw [rev_join z1 sb.simple z2 z3, N3_2.rev_map hK hC.1.2.2 (hs.fine sb).cont, hr,
      N17_2Chart.map_map hK hK hZ.1.2.2 Fine.exch.cont Fine.exch.maps (hs.fine sb).cont]
    rfl
  · rw [(hf.path hZ).2.2.1, mx_pole hs, N31_6.start_rev]
    rfl

end IGBlueprint.Lib.N13_2Fin
