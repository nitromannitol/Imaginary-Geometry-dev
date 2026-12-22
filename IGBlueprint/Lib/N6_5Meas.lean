import IGBlueprint.Lib.N6_5Word
import IGBlueprint.Lib.N5_3ChartAt
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 6.5, part 2: Borel measurability of `sideD`, `sideTilt`, and `powers`

Using the Borel measurable normalized incident chart `N5_3.wallChartAt s x c`, the real forward
derivative at `s.sign` is the pointwise limit of measurable difference quotients. Taking the
`ℝ≥0∞` limsup yields globally Borel measurable functions `sideDMeas`, `sideTiltMeas`, and
`powersMeas` that agree with `sideD`, `sideTilt`, and `powers` on every simple half-chord missing
the relevant real marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

attribute [local instance] PathMeasurable.sph_borel

/-- Difference quotient approximation to `sideD c x` from the Borel chart `wallChartAt`. -/
def sideDSeq (s : Side) (x : ℝ) (n : ℕ) (c : Curve) : ℝ :=
  let u : ℝ := s.sign + 1 / ((n : ℝ) + 1)
  let y : ℝ := (value (N5_3.wallChartAt s x c (N3_2.wallPt u))).re
  |x| / ((y - x) * ((n : ℝ) + 1))

theorem measurable_sideDSeq (s : Side) (x : ℝ) (n : ℕ) : Measurable (sideDSeq s x n) := by
  unfold sideDSeq
  have h1 : Measurable fun c : Curve => N5_3.wallChartAt s x c
      (N3_2.wallPt (s.sign + 1 / ((n : ℝ) + 1))) :=
    (ContinuousMap.measurable_eval _).comp (N5_3.measurable_wallChartAt s x)
  have h2 : Measurable fun c : Curve =>
      (value (N5_3.wallChartAt s x c (N3_2.wallPt (s.sign + 1 / ((n : ℝ) + 1))))).re :=
    Complex.continuous_re.measurable.comp (N1_1.measurable_value.comp h1)
  exact measurable_const.div ((h2.sub measurable_const).mul measurable_const)

/-- Globally Borel measurable version of `sideD · x`. -/
def sideDMeas (x : ℝ) (c : Curve) : ℝ :=
  if x = 0 then 0 else
    let s : Side := if 0 < x then .right else .left
    (limsup (fun n : ℕ => ENNReal.ofReal (sideDSeq s x n c)) atTop).toReal

theorem measurable_sideDMeas (x : ℝ) : Measurable (sideDMeas x) := by
  unfold sideDMeas
  by_cases hx : x = 0
  · simp only [hx, ite_true]; exact measurable_const
  · simp only [hx, ite_false]
    exact ENNReal.measurable_toReal.comp
      (Measurable.limsup fun n => ENNReal.measurable_ofReal.comp (measurable_sideDSeq _ x n))

theorem sideDMeas_nonneg (x : ℝ) (c : Curve) : 0 ≤ sideDMeas x c := by
  unfold sideDMeas
  by_cases hx : x = 0
  · simp only [hx, ite_true]; exact le_rfl
  · simp only [hx, ite_false]; exact ENNReal.toReal_nonneg

/-- On any curve with an incident pocket at `x`, `sideDMeas x c = sideD c x`. -/
theorem sideDMeas_eq_of_ispec {c : Curve} {x : ℝ} {p : Pocket} (hp : N9_8.ispec c x p) :
    sideDMeas x c = sideD c x := by
  have hsign := N6_6.ispec_sign hp
  have hx0 : x ≠ 0 := by rintro rfl; simp at hsign
  set s : Side := if 0 < x then .right else .left with hsdef
  have hxray : x ∈ s.ray := by
    by_cases hxp : 0 < x
    · simp only [s, if_pos hxp]; show 0 < (1 : ℝ) * x; linarith
    · have hxn : x < 0 := lt_of_le_of_ne (not_lt.1 hxp) hx0
      simp only [s, if_neg hxp]; show 0 < (-1 : ℝ) * x; linarith
  have hps : p.side = s := N6_6.side_eq_of_sign hsign hxray
  have hchart := N5_3.wallChartAt_spec hxray hp
  have hsign_ray : p.side.sign ∈ p.side.ray := by
    show 0 < p.side.sign * p.side.sign
    rw [N6_6.sign_mul_self]; exact one_pos
  obtain ⟨d, hdpos, hd_at, hd_inv⟩ := N6_6.realDerivatives hp.1 hsign_ray hp.2.2.1
  have hseq_eval : ∀ n : ℕ,
      (value (N5_3.wallChartAt s x c (N3_2.wallPt (s.sign + 1 / ((n : ℝ) + 1))))).re =
      p.atReal (s.sign + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hmem : realPt (s.sign + 1 / ((n : ℝ) + 1)) ∈ closure half :=
      N9_8.realPt_mem_closure_half _
    have h1 := N3_2.fill_at (N5_3.wallChartAt s x c) hmem
    have h2 := hchart hmem
    change (value (N5_3.wallChartAt s x c ⟨realPt _, hmem⟩)).re = _
    rw [← h1, h2]
    rfl
  have hstep : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 by positivity⟩
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hd_at
  have hslope_n : Tendsto (fun n : ℕ =>
      (p.atReal (s.sign + 1 / ((n : ℝ) + 1)) - p.atReal s.sign) * ((n : ℝ) + 1)) atTop (𝓝 d) := by
    have hcomp := hslope.comp hstep
    refine hcomp.congr fun n => ?_
    simp only [Function.comp_apply, smul_eq_mul, hps]
    field_simp
  have hat_x : p.atReal s.sign = x := by
    unfold Pocket.atReal
    rw [← hps, hp.2.2.1]
    change ((x : ℂ)).re = x
    simp
  have hlim_real : Tendsto (fun n : ℕ => sideDSeq s x n c) atTop (𝓝 (|x| / d)) := by
    have h := (tendsto_const_nhds (x := |x|)).div hslope_n hdpos.ne'
    refine h.congr fun n => ?_
    dsimp only [sideDSeq, Pi.div_apply]
    rw [hseq_eval n, hat_x]
  have hlim_enn : Tendsto (fun n : ℕ => ENNReal.ofReal (sideDSeq s x n c)) atTop
      (𝓝 (ENNReal.ofReal (|x| / d))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hlim_real
  have hSideD : sideD c x = |x| / d := by
    rw [N6_6.sideD_eq hp, N6_6.realInv_at hp, hd_inv.deriv]
    have habs : |p.side.sign| = 1 := by cases p.side <;> norm_num [Side.sign]
    rw [abs_div, abs_mul, habs, div_one, abs_inv, abs_of_pos hdpos, div_eq_mul_inv]
  unfold sideDMeas
  simp only [hx0, ite_false]
  change (limsup (fun n : ℕ => ENNReal.ofReal (sideDSeq s x n c)) atTop).toReal = sideD c x
  rw [hlim_enn.limsup_eq, ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hdpos.le), hSideD]

theorem sideDMeas_eq_of_simple {c : Curve} (hs : c.Simple) (hc : halfChord c) {x : ℝ}
    (hx : realPt x ∉ c.trace) : sideDMeas x c = sideD c x := by
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2 hx
  exact sideDMeas_eq_of_ispec hp

/-- Globally Borel measurable version of `sideTilt k l`. -/
def sideTiltMeas (k : ℝ) (l : Marks) (c : Curve) : ℝ :=
  ∏ i : Fin l.length,
    let m := l.get i
    if m.1 = 0 then 1 else sideDMeas (-(m.1)⁻¹) c ^ reversalExponent k (-m.2)

theorem measurable_sideTiltMeas (k : ℝ) (l : Marks) : Measurable (sideTiltMeas k l) := by
  unfold sideTiltMeas
  refine Finset.measurable_prod _ fun i _ => ?_
  dsimp only
  split_ifs
  · exact measurable_const
  · exact (measurable_sideDMeas _).pow_const _

theorem sideTiltMeas_nonneg (k : ℝ) (l : Marks) (c : Curve) : 0 ≤ sideTiltMeas k l c := by
  unfold sideTiltMeas
  refine Finset.prod_nonneg fun i _ => ?_
  dsimp only
  split_ifs
  · exact zero_le_one
  · exact Real.rpow_nonneg (sideDMeas_nonneg _ _) _

theorem sideTiltMeas_eq_of_simple {k : ℝ} {l : Marks} {c : Curve} (hs : c.Simple)
    (hc : halfChord c) (hmiss : ∀ m ∈ l, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace) :
    sideTiltMeas k l c = sideTilt k l c := by
  unfold sideTiltMeas sideTilt
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  split_ifs with h0
  · rfl
  · rw [sideDMeas_eq_of_simple hs hc (hmiss _ (List.get_mem l i) h0)]

/-- Globally Borel measurable version of `powers k w`. -/
def powersMeas (k : ℝ) (w : Word) (c : Curve) : ℝ :=
  sideTiltMeas k w.right c * sideTiltMeas k w.left c

theorem measurable_powersMeas (k : ℝ) (w : Word) : Measurable (powersMeas k w) :=
  (measurable_sideTiltMeas k w.right).mul (measurable_sideTiltMeas k w.left)

theorem ae_sideTiltMeas_eq_check {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) :
    sideTiltMeas k (w.atSide s) =ᵐ[chordal k w.check] sideTilt k (w.atSide s) := by
  have hleg := N7_1K.legal_check hw
  have hall : ∀ᵐ c ∂chordal k w.check, ∀ m ∈ w.atSide s, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace := by
    have h1 : ∀ᵐ c ∂chordal k w.check, ∀ m ∈ ((w.atSide s).toFinset : Set (ℝ × ℝ)), m.1 ≠ 0 →
        realPt (-(m.1)⁻¹) ∉ c.trace := by
      rw [ae_ball_iff (Finset.countable_toSet _)]
      intro m hm
      have hm' : m ∈ (w.atSide s).toFinset := Finset.mem_coe.1 hm
      by_cases hm0 : m.1 = 0
      · exact ae_of_all _ fun _ h => absurd hm0 h
      · have hray : -(m.1)⁻¹ ∈ s.opp.ray := by
          cases s with
          | left =>
            have hlt := lt_of_le_of_ne (N14_1.left_nonpos hw.1 (List.mem_toFinset.1 hm')) hm0
            show 0 < (1 : ℝ) * (-(m.1)⁻¹)
            rw [one_mul, neg_pos, inv_lt_zero]; exact hlt
          | right =>
            have hgt := lt_of_le_of_ne (N14_1.right_nonneg hw.1 (List.mem_toFinset.1 hm')) (Ne.symm hm0)
            show 0 < (-1 : ℝ) * (-(m.1)⁻¹)
            rw [neg_one_mul, neg_neg, inv_pos]; exact hgt
        exact (N5_3.ae_ordinary_word_polar hk hleg hray).mono fun _ h _ => h
    exact h1.mono fun c hc m hm => hc m (Finset.mem_coe.2 (List.mem_toFinset.2 hm))
  filter_upwards [N5_3.ae_ordinary_holder hk hleg .right, hall] with c hc hmiss
  exact sideTiltMeas_eq_of_simple hc.1.1 hc.1.2 hmiss

theorem ae_sideTiltMeas_eq_reverseLaw {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) :
    sideTiltMeas k (w.atSide s) =ᵐ[reverseLaw (chordal k w)] sideTilt k (w.atSide s) := by
  filter_upwards [ae_reverseLaw_simple_miss hk hw s] with c hc
  exact sideTiltMeas_eq_of_simple hc.1 hc.2.1 hc.2.2.2

theorem aemeasurable_sideTilt_check {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) :
    AEMeasurable (sideTilt k (w.atSide s)) (chordal k w.check) :=
  (measurable_sideTiltMeas k (w.atSide s)).aemeasurable.congr (ae_sideTiltMeas_eq_check hk hw s)

theorem aemeasurable_powers_check {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    AEMeasurable (powers k w) (chordal k w.check) :=
  (aemeasurable_sideTilt_check hk hw .right).mul (aemeasurable_sideTilt_check hk hw .left)

end IGBlueprint.Lib.N6_5
