import IGBlueprint.Lib.N10_6Boxes
import IGBlueprint.Lib.N10_6Side
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N6_5Word
import IGBlueprint.Lib.N6_6PocketSpec
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N7_1Core
import IGBlueprint.Lib.N7_2Root
import IGBlueprint.Lib.N7_4PassChart
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 10.6: the cost of the reversal

The reversed law of the word with one mark on each side is a tilt of the law of the new word by powers
of two side derivatives. On the event that the curve stays away from the two inverted marks at relative
distance `h`, each side derivative lies between constant multiples of `h` and `1/h`. The complement has
probability at most a power of `h` under both laws. A choice of `h` as a power of the given
probability balances the two errors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_6

open IGBlueprint IGBlueprint.Lib

/-! ### Two facts on real powers -/

theorem rpow_bounds {D t e : ℝ} (hD : 1 ≤ D) (h1 : D⁻¹ ≤ t) (h2 : t ≤ D) :
    D ^ (-|e|) ≤ t ^ e ∧ t ^ e ≤ D ^ |e| := by
  have hD0 : 0 < D := by linarith
  have ht : 0 < t := (inv_pos.2 hD0).trans_le h1
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he]
    constructor
    · rw [Real.rpow_neg hD0.le, ← Real.inv_rpow hD0.le]
      exact Real.rpow_le_rpow (inv_pos.2 hD0).le h1 he
    · exact Real.rpow_le_rpow ht.le h2 he
  · rw [abs_of_nonpos he, neg_neg]
    constructor
    · exact Real.rpow_le_rpow_of_nonpos ht h2 he
    · rw [Real.rpow_neg hD0.le, ← Real.inv_rpow hD0.le]
      exact Real.rpow_le_rpow_of_nonpos (inv_pos.2 hD0) h1 he

/-- The choice of the distance as a power of the probability. -/
theorem balance_pos {D M α : ℝ} (hD : 1 ≤ D) (hM : 0 ≤ M) (hα : 0 < α) {p q : ℝ} (hp : 0 < p)
    (hq : q ≤ 1) (H : ∀ h : ℝ, 0 < h → h < 1/32 → q ≤ D * (h ^ α + h ^ (-M) * p)) :
    q ≤ (D * (1 + 64 ^ M)) * p ^ (α / (M + α)) := by
  have hS : 0 < M + α := by linarith
  have h64 : (0 : ℝ) < 64 ^ M := Real.rpow_pos_of_pos (by norm_num) _
  have hB : 1 ≤ D * (1 + 64 ^ M) := one_le_mul_of_one_le_of_one_le hD (by linarith)
  rcases le_total 1 p with h1 | h1
  · exact hq.trans (one_le_mul_of_one_le_of_one_le hB
      (Real.one_le_rpow h1 (div_nonneg hα.le hS.le)))
  · obtain ⟨t, ht, ht1, hpt, hδ⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ p = t ^ (M + α) ∧
        p ^ (α / (M + α)) = t ^ α := by
      refine ⟨p ^ (1 / (M + α)), Real.rpow_pos_of_pos hp _,
        Real.rpow_le_one hp.le h1 (div_nonneg zero_le_one hS.le), ?_, ?_⟩
      · rw [← Real.rpow_mul hp.le, one_div, inv_mul_cancel₀ hS.ne', Real.rpow_one]
      · rw [← Real.rpow_mul hp.le]
        congr 1
        ring
    have h := H (t / 64) (by positivity) (by linarith)
    have e1 : (t / 64) ^ α ≤ t ^ α :=
      Real.rpow_le_rpow (by positivity) (by linarith) hα.le
    have e2 : (t / 64) ^ (-M) * p = 64 ^ M * t ^ α := by
      rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 64), hpt,
        Real.rpow_add ht, Real.rpow_neg ht.le]
      have h2 : (t ^ M : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp
    have hD0 : 0 ≤ D := by linarith
    calc q ≤ D * ((t / 64) ^ α + (t / 64) ^ (-M) * p) := h
      _ ≤ D * (t ^ α + 64 ^ M * t ^ α) := by
        rw [e2]
        exact mul_le_mul_of_nonneg_left (by linarith) hD0
      _ = (D * (1 + 64 ^ M)) * p ^ (α / (M + α)) := by rw [hδ]; ring

theorem balance {D M α : ℝ} (hD : 1 ≤ D) (hM : 0 ≤ M) (hα : 0 < α) {p q : ℝ} (hp : 0 ≤ p)
    (hq : q ≤ 1) (H : ∀ h : ℝ, 0 < h → h < 1/32 → q ≤ D * (h ^ α + h ^ (-M) * p)) :
    q ≤ (D * (1 + 64 ^ M)) * p ^ (α / (M + α)) := by
  rcases hp.eq_or_lt with rfl | hp
  · have hδ : 0 ≤ α / (M + α) := div_nonneg hα.le (by linarith)
    have hc : Continuous fun p : ℝ => (D * (1 + 64 ^ M)) * p ^ (α / (M + α)) :=
      continuous_const.mul (Real.continuous_rpow_const hδ)
    refine ge_of_tendsto (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)) ?_
    refine eventually_mem_nhdsWithin.mono fun p (hp : 0 < p) => ?_
    refine balance_pos hD hM hα hp hq fun h h0 h1 => (H h h0 h1).trans ?_
    have h2 : 0 ≤ h ^ (-M) := (Real.rpow_pos_of_pos h0 _).le
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h3 : 0 ≤ h ^ (-M) * p := mul_nonneg h2 hp.le
    linarith
  · exact balance_pos hD hM hα hp hq H

/-! ### A tilt on an event with bounded weight -/

theorem tilt_bound {X : Type} [MeasurableSpace X] {ν μ : Measure X} [IsProbabilityMeasure μ]
    {P : X → ℝ} (h : IsTilt ν μ P) {A G G₀ : Set X} (hA : MeasurableSet A) (hG : MeasurableSet G)
    (hG₀ : MeasurableSet G₀) {lo up : ℝ} (hlo : 0 < lo) (hup : 0 ≤ up)
    (h1 : ∀ᵐ x ∂μ, x ∈ G → P x ≤ up) (h2 : ∀ᵐ x ∂μ, x ∈ G₀ → lo ≤ P x)
    (h3 : 1/2 ≤ μ.real G₀) : ν.real (A ∩ G) ≤ up * μ.real A * (2 * lo⁻¹) := by
  obtain ⟨hi, h0, hZ, hν⟩ := h
  have hw : ∀ E, MeasurableSet E → weight μ P E = ENNReal.ofReal (∫ x in E, P x ∂μ) := by
    intro E hE
    unfold weight
    rw [withDensity_apply _ hE, ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_restrict_of_ae h0)]
  have hn : ∀ E, MeasurableSet E → 0 ≤ ∫ x in E, P x ∂μ := fun E _ =>
    integral_nonneg_of_ae (ae_restrict_of_ae h0)
  have hE : ∀ E, MeasurableSet E → ν.real E = (∫ x, P x ∂μ)⁻¹ * ∫ x in E, P x ∂μ := by
    intro E hE
    have e : ν E = (weight μ P univ)⁻¹ * weight μ P E := by
      rw [hν]
      unfold normalize
      rw [Measure.smul_apply, smul_eq_mul]
    unfold Measure.real
    rw [e, hw _ hE, hw _ MeasurableSet.univ, setIntegral_univ, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, ENNReal.toReal_ofReal (hn _ hE)]
  have hAG := hA.inter hG
  have b1 : ∫ x in A ∩ G, P x ∂μ ≤ up * μ.real A := by
    calc ∫ x in A ∩ G, P x ∂μ ≤ ∫ x in A ∩ G, up ∂μ :=
          setIntegral_mono_on_ae hi.integrableOn (integrable_const _) hAG
            (h1.mono fun x hx hm => hx hm.2)
      _ = μ.real (A ∩ G) * up := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ μ.real A * up := mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_left) hup
      _ = up * μ.real A := mul_comm _ _
  have b2 : lo / 2 ≤ ∫ x, P x ∂μ := by
    calc lo / 2 ≤ μ.real G₀ * lo := by nlinarith
      _ = ∫ x in G₀, lo ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in G₀, P x ∂μ := setIntegral_mono_on_ae (integrable_const _) hi.integrableOn hG₀ h2
      _ ≤ ∫ x, P x ∂μ := setIntegral_le_integral hi h0
  have b3 : (∫ x, P x ∂μ)⁻¹ ≤ 2 * lo⁻¹ := by
    have h4 := inv_anti₀ (half_pos hlo) b2
    rwa [inv_div, div_eq_mul_inv] at h4
  rw [hE _ hAG, mul_comm (up * μ.real A)]
  exact mul_le_mul b3 b1 (hn _ hAG) (by positivity)

/-! ### The word with one mark on each side -/

section Two

variable {k a β x y : ℝ}

theorem cum_two_bound (hx : 0 < x) (hy : 0 < y) (s : Side) (z : ℝ) :
    min (min a β) 0 ≤ (Word.two a β x y).cum s z ∧ (Word.two a β x y).cum s z ≤ |a| + |β| := by
  have h1 := le_abs_self a
  have h2 := le_abs_self β
  have h3 := abs_nonneg a
  have h4 := abs_nonneg β
  cases s
  · rw [cum_two_left _ _ _ _ _ hx]
    split_ifs
    · exact ⟨(min_le_left _ _).trans (min_le_left _ _), by linarith⟩
    · exact ⟨min_le_right _ _, by linarith⟩
  · rw [cum_two_right _ _ _ _ _ hy]
    split_ifs
    · exact ⟨(min_le_left _ _).trans (min_le_right _ _), by linarith⟩
    · exact ⟨min_le_right _ _, by linarith⟩

theorem cum_check_bound (hx : 0 < x) (hy : 0 < y) (s : Side) (z : ℝ) (hz : 0 ≤ z) :
    min (min a β) 0 ≤ (Word.two a β x y).check.cum s z ∧
      (Word.two a β x y).check.cum s z ≤ |a| + |β| := by
  obtain ⟨u, -, hu⟩ := N7_1K.cum_check (Word.two a β x y) s.opp hz
  have e : s.opp.opp = s := by cases s <;> rfl
  rw [e] at hu
  rw [hu]
  exact cum_two_bound hx hy _ _

theorem legal_two (hx : 0 < x) (hy : 0 < y) (ha : -2 < a) (hb : -2 < β) :
    (Word.two a β x y).legal :=
  ⟨ordered_grouped hx hy, fun s z _ =>
    (lt_min (lt_min ha hb) (by norm_num)).trans_le (cum_two_bound hx hy s z).1⟩

theorem atMostOne_two (a β x y : ℝ) : (Word.two a β x y).atMostOne := by
  intro s p hp q hq
  obtain ⟨⟨u, hu⟩, -⟩ := hp
  obtain ⟨⟨v, hv⟩, -⟩ := hq
  cases s
  · rw [two_left, List.mem_singleton] at hu hv
    exact (congrArg Prod.fst hu).trans (congrArg Prod.fst hv).symm
  · rw [two_right, List.mem_singleton] at hu hv
    exact (congrArg Prod.fst hu).trans (congrArg Prod.fst hv).symm

theorem sideTilt_single (k u b : ℝ) (hu : u ≠ 0) (c : Curve) :
    sideTilt k [(u, b)] c = sideD c (-u⁻¹) ^ reversalExponent k (-b) := by
  unfold sideTilt
  exact (Fin.prod_univ_one _).trans (if_neg hu)

theorem powers_two (k a β : ℝ) (hx : 0 < x) (hy : 0 < y) (c : Curve) :
    powers k (Word.two a β x y) c = sideD c (-y⁻¹) ^ reversalExponent k (-β) *
      sideD c (-(-x)⁻¹) ^ reversalExponent k (-a) := by
  rw [← sideTilt_single k y β hy.ne', ← sideTilt_single k (-x) a (neg_ne_zero.2 hx.ne')]
  rfl

end Two

/-! ### Clearance under the two laws -/

/-- The cap at an inverted point, read before the reversal. -/
theorem changeEnds_near {X h : ℝ} (hX : X ≠ 0) (hh : 0 < h) (h2 : h ≤ 1/2) {c : Curve}
    (hc : changeEnds c ∈ N9_2.approaches (-X⁻¹) h) : c ∈ nearPoint X (2 * h * |X|) := by
  obtain ⟨z, hz, hzb⟩ := hc
  have hXa : 0 < |X| := abs_pos.2 hX
  have hXi : 0 < |X|⁻¹ := inv_pos.2 hXa
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hX
  have e1 : z - ((-X⁻¹ : ℝ) : ℂ) = (X : ℂ)⁻¹ + z := by push_cast; ring
  rw [Metric.mem_ball, dist_eq_norm, abs_neg, abs_inv, e1] at hzb
  have hn : ‖(X : ℂ)⁻¹‖ = |X|⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hz1 : |X|⁻¹ / 2 ≤ ‖z‖ := by
    have h3 := norm_sub_norm_le ((X : ℂ)⁻¹) (-z)
    rw [sub_neg_eq_add, norm_neg, hn] at h3
    have h4 : h * |X|⁻¹ ≤ 1/2 * |X|⁻¹ := mul_le_mul_of_nonneg_right h2 hXi.le
    linarith
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hz1
    linarith
  have hmem : pt z ∈ exchange '' c.trace := by
    rw [← N6_6Pocket.trace_changeEnds]
    exact hz
  obtain ⟨p, hp, hpz⟩ := hmem
  have hp1 : p = pt (-z⁻¹) := by
    rw [← N7_4.exchange_pt hz0, ← hpz, N3_2.exchange_exchange]
  refine ⟨-z⁻¹, ?_, ?_⟩
  · show pt (-z⁻¹) ∈ c.trace
    rw [← hp1]
    exact hp
  · have e2 : -z⁻¹ - (X : ℂ) = -((X : ℂ) * ((X : ℂ)⁻¹ + z) / z) := by
      field_simp
      ring
    rw [e2, norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      div_le_iff₀ (norm_pos_iff.2 hz0)]
    calc |X| * ‖(X : ℂ)⁻¹ + z‖ ≤ |X| * (h * |X|⁻¹) := mul_le_mul_of_nonneg_left hzb.le hXa.le
      _ = 2 * h * |X| * (|X|⁻¹ / 2) := by ring
      _ ≤ 2 * h * |X| * ‖z‖ := mul_le_mul_of_nonneg_left hz1 (by positivity)

theorem near_any {k B m α C : ℝ} (hk : 0 < k) (hc : N9_2.CapPower k B m m α C) {w : Word}
    (hw : w.ready) (hb : ∀ s z, 0 ≤ z → m ≤ w.cum s z ∧ w.cum s z ≤ B) {X h : ℝ} (hX : X ≠ 0)
    (hh : 0 < h) (h2 : h < 1/16) :
    (chordal k w).real (nearPoint X (h * |X|)) ≤ C * (2 * h) ^ α := by
  have hr : 0 < h * |X| := mul_pos hh (abs_pos.2 hX)
  rcases lt_or_gt_of_ne hX with h0 | h0
  · have e : 2 * (h * |X|) / (-X) = 2 * h := by
      rw [abs_of_neg h0, div_eq_iff (neg_pos.2 h0).ne']
      ring
    have h3 := near_left hk hc hw (fun z hz => (hb .right z hz).2) (fun z hz => (hb .left z hz).1)
      (neg_pos.2 h0) hr (by rw [e]; linarith)
    rwa [neg_neg, e] at h3
  · have e : 2 * (h * |X|) / X = 2 * h := by
      rw [abs_of_pos h0, div_eq_iff h0.ne']
      ring
    have h3 := near_right hk hc hw (fun z hz => (hb .left z hz).2) (fun z hz => (hb .right z hz).1)
      h0 hr (by rw [e]; linarith)
    rwa [e] at h3

theorem approaches_subset (X h : ℝ) : N9_2.approaches X h ⊆ nearPoint X (h * |X|) := by
  rintro c ⟨z, hz, hb⟩
  rw [Metric.mem_ball, dist_eq_norm] at hb
  exact ⟨z, hz, hb.le⟩

/-- The constant in the two bounds on the side derivatives. -/
def sideConst : ℝ := max 48 (QuantumZipper.CA.Koebe.koebeCovConst)⁻¹

theorem one_le_sideConst : 1 ≤ sideConst := le_trans (by norm_num) (le_max_left _ _)

/-- Almost surely both bounds hold at a fixed point at every distance. -/
theorem ae_side {k : ℝ} (hk : ordinary k) {u : Word} (hu : u.legal) {X : ℝ} (hX : X ≠ 0) :
    ∀ᵐ c ∂chordal k u, ∀ h : ℝ, 0 < h → h ≤ 1 → c ∉ N9_2.approaches X h →
      (sideConst / h)⁻¹ ≤ sideD c X ∧ sideD c X ≤ sideConst / h := by
  obtain ⟨s, hs⟩ : ∃ s : Side, X ∈ s.ray := by
    rcases lt_or_gt_of_ne hX with h0 | h0
    · refine ⟨.left, ?_⟩
      show 0 < Side.sign .left * X
      simpa [Side.sign] using h0
    · refine ⟨.right, ?_⟩
      show 0 < Side.sign .right * X
      simpa [Side.sign] using h0
  filter_upwards [N5_3.ae_ordinary_holder hk hu .left, N5_3.ae_ordinary_word_polar hk hu hs]
    with c hc hm h hh h1 hclear
  obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hc.1.1 hc.1.2.1 hc.1.2.2.1 hc.1.2.2.2 hm
  have hC0 : 0 < sideConst := one_pos.trans_le one_le_sideConst
  constructor
  · refine le_trans ?_ (sideD_lower hq)
    have h3 : (QuantumZipper.CA.Koebe.koebeCovConst)⁻¹ ≤ sideConst / h := by
      rw [le_div_iff₀ hh]
      calc (QuantumZipper.CA.Koebe.koebeCovConst)⁻¹ * h
          ≤ (QuantumZipper.CA.Koebe.koebeCovConst)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h1 (inv_pos.2 lowerConst_pos).le
        _ ≤ sideConst := by rw [mul_one]; exact le_max_right _ _
    have h4 := inv_anti₀ (inv_pos.2 lowerConst_pos) h3
    rwa [inv_inv] at h4
  · exact (sideD_upper hq hh hclear).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hh.le)

/-! ### The estimate before the choice of the distance -/

/-- The event that the curve comes near one of the two inverted marks. -/
def nearMarks (x y h : ℝ) : Set Curve :=
  N9_2.approaches (-y⁻¹) h ∪ N9_2.approaches (-(-x)⁻¹) h

theorem measurableSet_nearMarks (x y h : ℝ) : MeasurableSet (nearMarks x y h) :=
  (N10_1.measurableSet_approaches _ _).union (N10_1.measurableSet_approaches _ _)

theorem exists_clear {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ h : ℝ, 0 < h ∧ h < 1/32 ∧ 2 * C * (2 * h) ^ α ≤ 1/2 := by
  set t : ℝ := (1 / (4 * C)) ^ (1 / α) with ht
  have h4 : 0 < 1 / (4 * C) := by positivity
  have ht0 : 0 < t := Real.rpow_pos_of_pos h4 _
  have hm : 0 < min (1/64) (t / 2) := lt_min (by norm_num) (by linarith)
  refine ⟨min (1/64) (t / 2), hm, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  have h1 : (2 * min (1/64) (t / 2)) ^ α ≤ t ^ α :=
    Real.rpow_le_rpow (by linarith) (by linarith [min_le_right (1/64 : ℝ) (t / 2)]) hα.le
  have h2 : t ^ α = 1 / (4 * C) := by
    rw [ht, ← Real.rpow_mul h4.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  calc 2 * C * (2 * min (1/64) (t / 2)) ^ α ≤ 2 * C * (1 / (4 * C)) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1/2 := by field_simp; norm_num

theorem reversal_two {k a β x y : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : -2 < β) (hx : 0 < x)
    (hy : 0 < y) : ReversalByPowers k (Word.two a β x y) :=
  N7_2Root.reversal_of_four k hk
    (fun w hw h => ((N7_1.n7_1_of N7_1R.core_reversal_four).2.1 w hw h).1) _
    (legal_two hx hy ha hb) (atMostOne_two a β x y)

theorem tilt_estimate {k a β : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : -2 < β) :
    ∃ D M α : ℝ, 1 ≤ D ∧ 0 ≤ M ∧ 0 < α ∧ ∀ x y : ℝ, 0 < x → 0 < y → ∀ (A : Set Curve) (p : ℝ),
      MeasurableSet A → (chordal k (Word.two a β x y).check).real A ≤ p →
      ∀ h : ℝ, 0 < h → h < 1/32 →
        (reverseLaw (chordal k (Word.two a β x y))).real A ≤ D * (h ^ α + h ^ (-M) * p) := by
  have hm : -2 < min (min a β) 0 := lt_min (lt_min ha hb) (by norm_num)
  obtain ⟨α, C, hα, hC, hcap⟩ := N10_1.cap_estimate k (|a| + |β|) (min (min a β) 0)
    (min (min a β) 0) hk (by positivity) hm
  obtain ⟨h₀, hh₀, hh₁, hh₂⟩ := exists_clear hC hα
  set e₁ := reversalExponent k (-β) with he₁
  set e₂ := reversalExponent k (-a) with he₂
  set M := |e₁| + |e₂| with hM
  set K := sideConst with hK
  have hK1 : 1 ≤ K := one_le_sideConst
  have hK0 : 0 < K := by linarith
  have hKM : 0 < K ^ M := Real.rpow_pos_of_pos hK0 _
  have hL : 0 < (K / h₀) ^ M := Real.rpow_pos_of_pos (div_pos hK0 hh₀) _
  have h4α : (0 : ℝ) < 4 ^ α := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨max 1 (max (2 * C * 4 ^ α) (K ^ M * (2 * (K / h₀) ^ M))), M, α, le_max_left _ _,
    by positivity, hα, ?_⟩
  intro x y hx hy A p hA hp h hh hh'
  set D := max 1 (max (2 * C * 4 ^ α) (K ^ M * (2 * (K / h₀) ^ M))) with hD
  set v := Word.two a β x y with hv
  have hleg : v.legal := legal_two hx hy ha hb
  have hchk : v.check.legal := N7_1K.legal_check hleg
  haveI : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hleg.1
  haveI : IsProbabilityMeasure (chordal k v.check) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hchk.1
  haveI : IsProbabilityMeasure (reverseLaw (chordal k v)) :=
    (Measure.isProbabilityMeasure_map_iff (μ := chordal k v)
      N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
  have hy0 : y ≠ 0 := hy.ne'
  have hx0 : -x ≠ 0 := neg_ne_zero.2 hx.ne'
  have hy1 : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy0)
  have hx1 : -(-x)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx0)
  -- clearance for the new word
  have c1 : ∀ s : ℝ, 0 < s → s < 1/16 →
      (chordal k v.check).real (nearMarks x y s) ≤ 2 * C * (2 * s) ^ α := by
    intro s hs hs'
    have hr := N5_2.ready_of_legal hchk
    have hcum := fun (e : Side) (z : ℝ) (hz : 0 ≤ z) =>
      cum_check_bound (a := a) (β := β) hx hy e z hz
    have h1 := (measureReal_mono (approaches_subset (-y⁻¹) s)).trans
      (near_any hk.1 hcap hr hcum hy1 hs hs')
    have h2 := (measureReal_mono (approaches_subset (-(-x)⁻¹) s)).trans
      (near_any hk.1 hcap hr hcum hx1 hs hs')
    calc _ ≤ _ := measureReal_union_le _ _
      _ ≤ C * (2 * s) ^ α + C * (2 * s) ^ α := add_le_add h1 h2
      _ = 2 * C * (2 * s) ^ α := by ring
  -- clearance for the reversed law
  have c2 : (reverseLaw (chordal k v)).real (nearMarks x y h) ≤ 2 * C * (4 * h) ^ α := by
    unfold reverseLaw
    rw [map_measureReal_apply N17_2Rev.measurable_changeEnds (measurableSet_nearMarks x y h)]
    have hr := N5_2.ready_of_legal hleg
    have hcum := fun (e : Side) (z : ℝ) (_ : 0 ≤ z) => cum_two_bound (a := a) (β := β) hx hy e z
    have hsub : changeEnds ⁻¹' nearMarks x y h ⊆
        nearPoint y (2 * h * |y|) ∪ nearPoint (-x) (2 * h * |-x|) := by
      rintro c (hc | hc)
      · exact Or.inl (changeEnds_near hy0 hh (by linarith) hc)
      · exact Or.inr (changeEnds_near hx0 hh (by linarith) hc)
    have h1 := near_any hk.1 hcap hr hcum hy0 (h := 2 * h) (by linarith) (by linarith)
    have h2 := near_any hk.1 hcap hr hcum hx0 (h := 2 * h) (by linarith) (by linarith)
    have e : 2 * (2 * h) = 4 * h := by ring
    rw [e] at h1 h2
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ C * (4 * h) ^ α + C * (4 * h) ^ α := add_le_add h1 h2
      _ = 2 * C * (4 * h) ^ α := by ring
  -- the weight on the clear event
  have c3 : ∀ᵐ c ∂chordal k v.check, ∀ s : ℝ, 0 < s → s ≤ 1 → c ∈ (nearMarks x y s)ᶜ →
      (K / s) ^ (-M) ≤ powers k v c ∧ powers k v c ≤ (K / s) ^ M := by
    filter_upwards [ae_side hk hchk hy1, ae_side hk hchk hx1] with c h1 h2 s hs hs1 hc
    have hc' : c ∉ N9_2.approaches (-y⁻¹) s ∧ c ∉ N9_2.approaches (-(-x)⁻¹) s := not_or.1 hc
    obtain ⟨a1, a2⟩ := h1 s hs hs1 hc'.1
    obtain ⟨b1, b2⟩ := h2 s hs hs1 hc'.2
    have hKs0 : 0 < K / s := div_pos hK0 hs
    have hKs : 1 ≤ K / s := by
      rw [one_le_div hs]
      linarith
    obtain ⟨a3, a4⟩ := rpow_bounds (e := e₁) hKs a1 a2
    obtain ⟨b3, b4⟩ := rpow_bounds (e := e₂) hKs b1 b2
    have n1 : 0 ≤ (K / s) ^ (-|e₁|) := (Real.rpow_pos_of_pos hKs0 _).le
    have n2 : 0 ≤ (K / s) ^ (-|e₂|) := (Real.rpow_pos_of_pos hKs0 _).le
    rw [hv, powers_two k a β hx hy c, hM, neg_add, Real.rpow_add hKs0, Real.rpow_add hKs0]
    exact ⟨mul_le_mul a3 b3 n2 (n1.trans a3),
      mul_le_mul a4 b4 (n2.trans b3) (Real.rpow_pos_of_pos hKs0 _).le⟩
  -- the reference event
  have c4 : 1/2 ≤ (chordal k v.check).real (nearMarks x y h₀)ᶜ := by
    have h1 := c1 h₀ hh₀ (by linarith)
    have h2 := measureReal_union_le (μ := chordal k v.check) (nearMarks x y h₀) (nearMarks x y h₀)ᶜ
    rw [union_compl_self, probReal_univ] at h2
    linarith
  have c5 := tilt_bound (reversal_two (x := x) (y := y) hk ha hb hx hy) hA
    (measurableSet_nearMarks x y h).compl (measurableSet_nearMarks x y h₀).compl
    (lo := (K / h₀) ^ (-M)) (up := (K / h) ^ M)
    (Real.rpow_pos_of_pos (div_pos hK0 hh₀) _) (Real.rpow_pos_of_pos (div_pos hK0 hh) _).le
    (c3.mono fun c hc hm => (hc h hh (by linarith) hm).2)
    (c3.mono fun c hc hm => (hc h₀ hh₀ (by linarith) hm).1) c4
  have e1 : ((K / h₀) ^ (-M))⁻¹ = (K / h₀) ^ M := by
    rw [Real.rpow_neg (div_pos hK0 hh₀).le, inv_inv]
  have e2 : (K / h) ^ M = K ^ M * h ^ (-M) := by
    rw [Real.div_rpow hK0.le hh.le, Real.rpow_neg hh.le, div_eq_mul_inv]
  have e3 : (4 * h) ^ α = 4 ^ α * h ^ α := Real.mul_rpow (by norm_num) hh.le
  rw [e1, e2] at c5
  rw [e3] at c2
  have hsub : A ⊆ nearMarks x y h ∪ A ∩ (nearMarks x y h)ᶜ := fun c hc =>
    (em (c ∈ nearMarks x y h)).imp id fun hn => ⟨hc, hn⟩
  have hp0 : 0 ≤ p := measureReal_nonneg.trans hp
  have hhα : 0 ≤ h ^ α := (Real.rpow_pos_of_pos hh _).le
  have hhM : 0 ≤ h ^ (-M) := (Real.rpow_pos_of_pos hh _).le
  have d1 : 2 * C * 4 ^ α ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have d2 : K ^ M * (2 * (K / h₀) ^ M) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  calc (reverseLaw (chordal k v)).real A
      ≤ (reverseLaw (chordal k v)).real (nearMarks x y h) +
        (reverseLaw (chordal k v)).real (A ∩ (nearMarks x y h)ᶜ) :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 2 * C * (4 ^ α * h ^ α) +
        K ^ M * h ^ (-M) * (chordal k v.check).real A * (2 * (K / h₀) ^ M) := add_le_add c2 c5
    _ ≤ 2 * C * (4 ^ α * h ^ α) + K ^ M * h ^ (-M) * p * (2 * (K / h₀) ^ M) := by
        have h5 : 0 ≤ K ^ M * h ^ (-M) := mul_nonneg hKM.le hhM
        have h6 : 0 ≤ 2 * (K / h₀) ^ M := by linarith
        have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp h5) h6
        linarith
    _ = (2 * C * 4 ^ α) * h ^ α + (K ^ M * (2 * (K / h₀) ^ M)) * (h ^ (-M) * p) := by ring
    _ ≤ D * h ^ α + D * (h ^ (-M) * p) :=
        add_le_add (mul_le_mul_of_nonneg_right d1 hhα)
          (mul_le_mul_of_nonneg_right d2 (mul_nonneg hhM hp0))
    _ = D * (h ^ α + h ^ (-M) * p) := by ring

/-! ### The statement of the piece -/

theorem exists_mark_bound : ∀ l : Marks, ∃ T : ℝ, 0 ≤ T ∧ ∀ p ∈ l, |p.1| ≤ T
  | [] => ⟨0, le_rfl, by simp⟩
  | q :: l => by
    obtain ⟨T, h0, hT⟩ := exists_mark_bound l
    refine ⟨max |q.1| T, h0.trans (le_max_right _ _), fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact le_max_left _ _
    · exact (hT p hp).trans (le_max_right _ _)

theorem totals_gt {k : ℝ} (hk : ordinary k) {l r : List ℝ} {w : Word} (hw : Input106 k l r w) :
    -2 < l.sum ∧ -2 < r.sum := by
  obtain ⟨h1, -, h3, h4⟩ := hw
  refine ⟨?_, total_right h1 ▸ h4⟩
  obtain ⟨T, hT0, hT⟩ := exists_mark_bound (w.atSide .left)
  have h5 := h3 T hT0
  rw [cum_total hT, total_left h1] at h5
  have h6 : -2 < avoid k := by
    unfold avoid
    linarith [hk.1]
  linarith

/-- The cost of the reversal, uniformly over the words with the given weights. -/
theorem tilt106 (k : ℝ) (hk : ordinary k) (l r : List ℝ) (ε : ℝ) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ w, Input106 k l r w →
      ReverseCost k (w.total .left) (w.total .right) ε B δ := by
  by_cases h : -2 < l.sum ∧ -2 < r.sum
  · obtain ⟨D, M, α, hD, hM, hα, H⟩ := tilt_estimate hk h.1 h.2
    have h64 : (0 : ℝ) < 64 ^ M := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨D * (1 + 64 ^ M), α / (M + α), by positivity, by positivity, ?_⟩
    intro w hw x y hxy
    rw [total_left hw.1, total_right hw.1]
    intro v A p hA hp hprob
    haveI : IsProbabilityMeasure (chordal k v) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (legal_two hxy.1 hxy.2.1 h.1 h.2).1
    haveI : IsProbabilityMeasure (reverseLaw (chordal k v)) :=
      (Measure.isProbabilityMeasure_map_iff (μ := chordal k v)
        N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
    exact balance hD hM hα hp measureReal_le_one
      fun t h0 h1 => H x y hxy.1 hxy.2.1 A p hA hprob t h0 h1
  · exact ⟨1, 1, one_pos, one_pos, fun w hw => absurd (totals_gt hk hw) h⟩

end IGBlueprint.Lib.N10_6
