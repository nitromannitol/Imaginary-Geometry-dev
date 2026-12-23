import IGBlueprint.Lib.N11_3FinDefs
import IGBlueprint.Lib.N11_3FinRes
import IGBlueprint.Lib.N11_3FinVer
import IGBlueprint.Lib.N13_1FinRev
import IGBlueprint.Lib.N10_6FinRev
import IGBlueprint.Lib.N9_3FinSide
import IGBlueprint.Lib.N6_5FinRef

/-! # Node 11.3: the reversal of a chord whose weights cancel, tools

The word has the weights `r` at the start and `-r` at one mark on each side. `tilt_between`: a density which is of
order one on most of the space gives comparable measures wherever it is of order one. `powers_between`: the density of the
reversal is of order one on the paths which stay away from the two marks. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint
open N9_2 (approaches)

/-! ### Measures -/

theorem tilt_between {X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {w : X → ℝ} (h : IsTilt ν μ w) {G H : Set X} (hG : MeasurableSet G) (hH : MeasurableSet H) {q : ℝ} (hq : 1 ≤ q)
    (g1 : μ Gᶜ ≤ 2⁻¹) (g2 : ν Gᶜ ≤ 2⁻¹) (g3 : ∀ᵐ c ∂μ, c ∈ G ∪ H → q⁻¹ ≤ w c ∧ w c ≤ q) :
    ν.restrict H ≤ ENNReal.ofReal (2 * q * q) • μ.restrict H ∧ μ.restrict H ≤ ENNReal.ofReal (2 * q * q) • ν.restrict H := by
  obtain ⟨-, -, -, hν⟩ := h
  have hq0 : 0 < q := by linarith
  set Q := ENNReal.ofReal q with hQ
  have hQ0 : Q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hQt : Q ≠ ⊤ := ENNReal.ofReal_ne_top
  have eQ : ENNReal.ofReal (2 * q * q) = 2 * Q * Q := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  set Z := weight μ w univ with hZ
  have hval : ∀ S, MeasurableSet S → ν S = Z⁻¹ * ∫⁻ x in S, ENNReal.ofReal (w x) ∂μ := fun S hS => by
    rw [hν, normalize, Measure.smul_apply, smul_eq_mul, ← hZ, weight, withDensity_apply _ hS]
  -- the density on parts of `G ∪ H`
  have up : ∀ S, MeasurableSet S → S ⊆ G ∪ H → ∫⁻ x in S, ENNReal.ofReal (w x) ∂μ ≤ Q * μ S := fun S hS hs => by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae' hS ?_
    filter_upwards [g3] with x hx hxs using ENNReal.ofReal_le_ofReal (hx (hs hxs)).2
  have lo : ∀ S, MeasurableSet S → S ⊆ G ∪ H → Q⁻¹ * μ S ≤ ∫⁻ x in S, ENNReal.ofReal (w x) ∂μ := fun S hS hs => by
    rw [← setLIntegral_const, hQ, ← ENNReal.ofReal_inv_of_pos hq0]
    refine setLIntegral_mono_ae' hS ?_
    filter_upwards [g3] with x hx hxs using ENNReal.ofReal_le_ofReal (hx (hs hxs)).1
  have half_of : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], ρ Gᶜ ≤ 2⁻¹ → 2⁻¹ ≤ ρ G := fun ρ _ hρ => by
    have h1 := prob_compl_eq_one_sub (μ := ρ) hG.compl
    rw [compl_compl] at h1
    rw [h1]
    refine le_trans ?_ (tsub_le_tsub_left hρ 1)
    rw [ENNReal.one_sub_inv_two]
  have m1 := half_of μ g1
  have m2 := half_of ν g2
  have hZG : ∫⁻ x in G, ENNReal.ofReal (w x) ∂μ ≤ Z := by
    rw [hZ, weight, withDensity_apply _ MeasurableSet.univ]
    exact lintegral_mono_set (subset_univ _)
  have z1 : Q⁻¹ * 2⁻¹ ≤ Z := (mul_le_mul_right m1 _).trans ((lo G hG subset_union_left).trans hZG)
  have hZ0 : Z ≠ 0 := fun e => by
    rw [e, nonpos_iff_eq_zero, mul_eq_zero] at z1
    rcases z1 with h | h
    · exact ENNReal.inv_ne_zero.2 hQt h
    · exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top h
  have z2 : 2⁻¹ ≤ Z⁻¹ * Q := by
    refine m2.trans ?_
    rw [hval G hG]
    exact mul_le_mul_right (((up G hG subset_union_left).trans (mul_le_mul_right prob_le_one _)).trans_eq (mul_one _)) _
  have hZt : Z ≠ ⊤ := fun e => by
    rw [e, ENNReal.inv_top, zero_mul, nonpos_iff_eq_zero] at z2
    exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top z2
  have z3 : Z⁻¹ ≤ 2 * Q := by
    rw [ENNReal.inv_le_iff_inv_le]
    rwa [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  have z4 : Z ≤ 2 * Q := by
    calc Z = 2 * (2⁻¹ * Z) := by rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * (Z⁻¹ * Q * Z) := mul_le_mul_right (mul_le_mul_left z2 _) _
      _ = 2 * (Z⁻¹ * Z * Q) := by ring
      _ = 2 * Q := by rw [ENNReal.inv_mul_cancel hZ0 hZt, one_mul]
  constructor
  · refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, Measure.restrict_apply hS, hval _ (hS.inter hH), eQ]
    calc _ ≤ 2 * Q * (Q * μ (S ∩ H)) := mul_le_mul' z3 (up _ (hS.inter hH) (inter_subset_right.trans subset_union_right))
      _ = _ := by ring
  · refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, Measure.restrict_apply hS, hval _ (hS.inter hH), eQ]
    have h1 := lo _ (hS.inter hH) (inter_subset_right.trans subset_union_right)
    calc μ (S ∩ H) = Z * Z⁻¹ * (Q * Q⁻¹) * μ (S ∩ H) := by
          rw [ENNReal.mul_inv_cancel hZ0 hZt, ENNReal.mul_inv_cancel hQ0 hQt, one_mul, one_mul]
      _ = Z * Q * (Z⁻¹ * (Q⁻¹ * μ (S ∩ H))) := by ring
      _ ≤ 2 * Q * Q * (Z⁻¹ * ∫⁻ x in S ∩ H, ENNReal.ofReal (w x) ∂μ) :=
          mul_le_mul' (mul_le_mul_left z4 _) (mul_le_mul_right h1 _)

/-! ### The word -/

variable {w : Word} {r b : Side → ℝ} {k : ℝ}

theorem cum_two' (h : ∀ s, w.atSide s = [(0, r s), (s.sign * b s, -r s)]) (s : Side) {z : ℝ} (hz : 0 ≤ z) :
    w.cum s z = r s ∨ w.cum s z = 0 := by
  rw [N6_3.cum_eq', h s]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_zero, add_zero]
  rw [ite_eq_left hz]
  split_ifs
  · right; rw [add_neg_cancel]
  · left; rw [add_zero]

theorem most_one (h : ∀ s, w.atSide s = [(0, r s), (s.sign * b s, -r s)]) : w.atMostOne := by
  intro s a ⟨⟨u, ha⟩, ha0⟩ a' ⟨⟨u', ha'⟩, ha0'⟩
  rw [h s] at ha ha'
  have key : ∀ {x v : ℝ}, (x, v) ∈ [((0 : ℝ), r s), (s.sign * b s, -r s)] → x ∉ ({0} : Set ℝ) → x = s.sign * b s := by
    intro x v hx hx0
    rcases List.mem_cons.1 hx with e | e
    · exact absurd (congrArg Prod.fst e) hx0
    · exact congrArg Prod.fst (List.mem_singleton.1 e)
  rw [key ha ha0, key ha' ha0']

/-- The density of the reversal. -/
theorem powers_eq (h : ∀ s, w.atSide s = [(0, r s), (s.sign * b s, -r s)]) (hb : ∀ s, s.sign * b s ≠ 0) (c : Curve) :
    powers k w c = sideD c (-(Side.right.sign * b .right)⁻¹) ^ reversalExponent k (r .right) *
      sideD c (-(Side.left.sign * b .left)⁻¹) ^ reversalExponent k (r .left) := by
  have key : ∀ s : Side, sideTilt k (w.atSide s) c = sideD c (-(s.sign * b s)⁻¹) ^ reversalExponent k (r s) := by
    intro s
    rw [h s]
    show ∏ i : Fin 2, _ = _
    rw [Fin.prod_univ_two]
    show (if (0 : ℝ) = 0 then (1 : ℝ) else _) * (if s.sign * b s = 0 then (1 : ℝ) else _ ^ reversalExponent k (- -r s)) = _
    rw [ite_eq_left rfl, ite_eq_right (hb s), one_mul, neg_neg]; rfl
  exact congrArg₂ (· * ·) (key .right) (key .left)

/-- **The density is of order one away from the marks.** -/
theorem powers_between (h : ∀ s, w.atSide s = [(0, r s), (s.sign * b s, -r s)]) (hb : ∀ s, s.sign * b s ≠ 0) {c : Curve}
    (hs : c.Simple) (hc : halfChord c) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (ho : ∀ s, c ∉ approaches (-(s.sign * b s)⁻¹) ε) :
    ((48 / ε) ^ (|reversalExponent k (r .right)| + |reversalExponent k (r .left)|))⁻¹ ≤ powers k w c ∧
      powers k w c ≤ (48 / ε) ^ (|reversalExponent k (r .right)| + |reversalExponent k (r .left)|) := by
  have hq1 : 1 ≤ 48 / ε := by rw [le_div_iff₀ hε.1]; linarith [hε.2]
  have hD : ∀ s : Side, (48 / ε)⁻¹ ≤ sideD c (-(s.sign * b s)⁻¹) ∧ sideD c (-(s.sign * b s)⁻¹) ≤ 48 / ε := by
    intro s
    set u := -(s.sign * b s)⁻¹ with hu'
    have hu : u ≠ 0 := neg_ne_zero.2 (inv_ne_zero (hb s))
    have hoff : ∀ z ∈ Metric.ball (u : ℂ) (ε * |u|), pt z ∉ c.trace := fun z hz hzt => ho s ⟨z, hzt, hz⟩
    refine ⟨?_, N9_3Fin.sideD_le hs hc hu hε.1 hoff⟩
    refine le_trans ?_ (N10_6Fin.sideD_ge hs hc (hoff _ (Metric.mem_ball_self (mul_pos hε.1 (abs_pos.2 hu)))))
    rw [inv_div]; linarith [hε.2]
  have hq0 : 0 < 48 / ε := by linarith
  have b1 := N10_6Fin.rpow_between (e := reversalExponent k (r .right)) hq1 (hD .right).1 (hD .right).2
  have b2 := N10_6Fin.rpow_between (e := reversalExponent k (r .left)) hq1 (hD .left).1 (hD .left).2
  rw [powers_eq h hb, ← Real.rpow_neg hq0.le, neg_add, Real.rpow_add hq0, Real.rpow_add hq0]
  exact ⟨mul_le_mul b1.1 b2.1 (by positivity) (le_trans (by positivity) b1.1),
    mul_le_mul b1.2 b2.2 (le_trans (by positivity) b2.1) (by positivity)⟩

/-- A small relative ball at a mark lies in the spherical ball. -/
theorem off_mark {δ ε x : ℝ} (hδ : 0 < δ) (hx : |x| ≤ δ⁻¹) (hε0 : 0 < ε) (hε : ε ≤ δ ^ 2 / 8) {c : Curve}
    (h : Disjoint c.trace (sBall (realPt x) δ)) : c ∉ approaches x (2 * ε) := by
  rintro ⟨z, hz, hzb⟩
  refine disjoint_left.1 h hz ?_
  show sdist (realPt x) (pt z) < δ
  rw [Metric.mem_ball, dist_eq_norm] at hzb
  have g1 : ∀ v : ℂ, 1 ≤ Real.sqrt (1 + ‖v‖ ^ 2) := fun v => Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖v‖])
  have h1 : CurveBorel.sarg (realPt x) (pt z) ≤ ‖(x : ℂ) - z‖ := by
    show ‖(x : ℂ) - z‖ / (Real.sqrt (1 + ‖(x : ℂ)‖ ^ 2) * Real.sqrt (1 + ‖z‖ ^ 2)) ≤ _
    exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (g1 _) (g1 _))
  refine (CurveBorel.sdist_le_pi_mul _ _).trans_lt ?_
  rw [norm_sub_rev] at h1
  have h2 : ‖z - (x : ℂ)‖ < 2 * ε * δ⁻¹ := hzb.trans_le (mul_le_mul_of_nonneg_left hx (by positivity))
  have h3 : 2 * ε * δ⁻¹ ≤ δ / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hδ]; nlinarith
  have h4 := Real.pi_lt_four
  have h5 := Real.pi_pos
  nlinarith [norm_nonneg (z - (x : ℂ))]

end IGBlueprint.Lib.N11_3Fin
