import IGBlueprint.Updates
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 8.2, C2: the extra arc shrinks to the top (C1 board draft, not compiled)

IG.tex 3285-3298. After the last connector, the changed upward walk has one more active ray launched
from the far mark `-X`, `X → ∞`. In coordinates re-rooted at the far mark its word is protected on
the right (cumulatives `-ū ≥ 0`, then `t`, by 7.3), so 9.2 bounds the chance that it meets
`B(0,R)` (the ball about `X` after translation) by `C (R/X)^a`.

* `N92 k`: the frozen `n9_2 k hk` (S09) with `CapPower` and `approaches` unfolded word for
  word, for a Lib module. audits/AuditN92.lean checks it against the frozen statement.
* `Protected k B w`: ready, left cumulatives at most `B`, right cumulatives at least `avoid k`. Such a
  word meets both cumulative hypotheses of `CapPower` with `r = remote = avoid k`.
* `meet_ball_le`: for a protected word and `0 < R < X/8`, the chordal chance of meeting the ball of
  radius `R` about `X` is at most `C (R/X)^a`.
* `tendsto_meet_ball`: for protected words with uniform `B` and `X n → ∞` it tends to zero.
* `finiteTrace_translate`, `meets_translate`: in the coordinates before the connector to `x`
  (chart `translate x`), meeting `B(0,R)` is meeting the ball of radius `R` about `-x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Cap

open IGBlueprint IGBlueprint.Lib

/-- **9.2** (frozen `n9_2 k hk`), with S09's `CapPower k B (avoid k) (avoid k) a C` and
`approaches` unfolded. -/
def N92 (k : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ w : Word, w.ready →
      (∀ z, 0 ≤ z → w.cum .left z ≤ B) →
      ∀ x : ℝ, 0 < x →
      (∀ z ∈ Ico 0 (2*x), avoid k ≤ w.cum .right z) →
      (∀ z, 2*x ≤ z → avoid k ≤ w.cum .right z) →
      ∀ h ∈ Ioo (0 : ℝ) (1/8),
        (chordal k w).real {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) (h * |x|)).Nonempty} ≤
          C * h^a

/-- A word protected on the right at the level `avoid k`, with left cumulatives at most `B`. -/
def Protected (k B : ℝ) (w : Word) : Prop :=
  w.ready ∧ (∀ z, 0 ≤ z → w.cum .left z ≤ B) ∧ ∀ z, 0 ≤ z → avoid k ≤ w.cum .right z

/-- The curves whose finite trace meets the open ball of radius `R` about `X`. -/
def MeetsBall (X R : ℝ) : Set Curve := {c | (c.finiteTrace ∩ Metric.ball (X : ℂ) R).Nonempty}

theorem radius_eq {X R : ℝ} (hX : 0 < X) : R / X * |X| = R := by
  rw [abs_of_pos hX, div_mul_cancel₀ R hX.ne']

/-- **The cap bound for one protected word.** -/
theorem meet_ball_le {k : ℝ} (h92 : N92 k) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧ ∀ w : Word, Protected k B w →
      ∀ X R : ℝ, 0 < R → 8 * R < X → (chordal k w).real (MeetsBall X R) ≤ C * (R / X)^a := by
  obtain ⟨a, ha, hB⟩ := h92
  refine ⟨a, ha, fun B hB0 => ?_⟩
  obtain ⟨C, hC, hcap⟩ := hB B hB0
  refine ⟨C, hC, fun w hw X R hR hXR => ?_⟩
  have hX : 0 < X := by linarith
  obtain ⟨hr, hl, hright⟩ := hw
  have hh : R / X ∈ Ioo (0 : ℝ) (1/8) := by
    refine ⟨div_pos hR hX, ?_⟩
    rw [div_lt_iff₀ hX]
    linarith
  have h := hcap w hr hl X hX (fun z hz => hright z hz.1) (fun z hz => hright z (by linarith))
    (R / X) hh
  rw [radius_eq hX] at h
  exact h

/-- **The extra arc shrinks to the top**: protected words with a uniform left bound, launched at
distance `X n → ∞`, meet any fixed ball `B(0,R)` (the ball about `X n` after translation) with
chance tending to zero. -/
theorem tendsto_meet_ball {k : ℝ} (h92 : N92 k) {B : ℝ} (hB : 0 ≤ B) {w : ℕ → Word}
    (hw : ∀ n, Protected k B (w n)) {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) {R : ℝ}
    (hR : 0 < R) : Tendsto (fun n => (chordal k (w n)).real (MeetsBall (X n) R)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hcap⟩ := meet_ball_le h92
  obtain ⟨C, -, hC⟩ := hcap B hB
  have hdiv : Tendsto (fun n => R / X n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hX
  have hpow : Tendsto (fun n => C * (R / X n)^a) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => C * x^a) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 a (Or.inr ha.le))
    have h0 : Tendsto (fun x : ℝ => C * x^a) (𝓝 0) (𝓝 0) := by
      have h := hc.tendsto
      simp only [Real.zero_rpow ha.ne', mul_zero] at h
      exact h
    exact h0.comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [hX.eventually (eventually_gt_atTop (8 * R))] with n hn
  exact hC (w n) (hw n) (X n) R hR hn

/-- Finite points of a translated curve are the translated finite points. -/
theorem finiteTrace_translate (d : Curve) (y : ℂ) :
    (d.map (translate y)).finiteTrace = (fun z => z + y) '' d.finiteTrace := by
  ext z
  simp only [Curve.finiteTrace, Set.mem_preimage,
    N30_2Trace.trace_map d (N30_2Trace.continuous_translate y), Set.mem_image]
  constructor
  · rintro ⟨p, hp, hpz⟩
    induction p using OnePoint.rec with
    | infty =>
      have h2 : (OnePoint.infty : OnePoint ℂ) = (z : OnePoint ℂ) := hpz
      exact absurd h2 (OnePoint.infty_ne_coe z)
    | coe z' =>
      refine ⟨z', hp, ?_⟩
      have h2 : ((z' + y : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) := hpz
      exact OnePoint.coe_injective h2
  · rintro ⟨z', hz', rfl⟩
    exact ⟨pt z', hz', rfl⟩

/-- **Meeting `B(0,R)` before the connector to `x`** is meeting the ball of radius `R` about `-x`
in the coordinates re-rooted at `x` (`Cursor.connect` composes the chart with `translate x`). -/
theorem meets_translate (d : Curve) (x R : ℝ) :
    d.map (translate (x : ℂ)) ∈ MeetsBall 0 R ↔ d ∈ MeetsBall (-x) R := by
  simp only [MeetsBall, Set.mem_setOf_eq, finiteTrace_translate]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hzR⟩
    refine ⟨z, hz, ?_⟩
    rw [Metric.mem_ball] at hzR ⊢
    rw [Complex.ofReal_zero, dist_zero_right] at hzR
    rw [Complex.ofReal_neg, dist_eq_norm, sub_neg_eq_add]
    exact hzR
  · rintro ⟨z, hz, hzR⟩
    refine ⟨z + x, ⟨z, hz, rfl⟩, ?_⟩
    rw [Metric.mem_ball] at hzR ⊢
    rw [Complex.ofReal_zero, dist_zero_right]
    rw [Complex.ofReal_neg, dist_eq_norm, sub_neg_eq_add] at hzR
    exact hzR

end IGBlueprint.Lib.N8_2Cap
