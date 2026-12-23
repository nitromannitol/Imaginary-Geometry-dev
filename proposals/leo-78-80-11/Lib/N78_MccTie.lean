import IGBlueprint.Lib.N72_4FinFlaFub
import IGBlueprint.Lib.N72_4FinMrgExw
import IGBlueprint.Lib.N79_1RulMrk
import IGBlueprint.Lib.N6_2Germ

/-!
# Node 78.1, `CatchContStep`: the lines from the free side of one legal word

The heights of the legal word `v` have the one value `h₀`, `|h₀| < lam k`, on the ray of the side `σ`. `lw_legal`: the word of the line from a point `x` of this ray is legal.
`Near`: what is known of the path `c` and of the line `D` from `x`: both end at infinity, and after a common point they have the same rest. `ae_near`: this holds almost surely.
`ae_small`: the path visits the ray at arbitrarily small times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mcc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_4Fin
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open IGBlueprint.Lib.N65_1Fin.ArmS (lw Flat Tie)
open IGBlueprint.Lib.N72_4Fin.Mg.Fla (Ag ag_of)
open IGBlueprint.Lib.N72_4Fin.Mg (outL_near)
open IGBlueprint.Lib.N5_2Fin (outL cum_out)

variable {k h₀ x : ℝ} {v : Word} {σ : Side}

/-- The heights of `v` have the value `h₀` on the ray of `σ`, and there is no mark. -/
def Free (k : ℝ) (v : Word) (σ : Side) (h₀ : ℝ) : Prop := ∀ y : ℝ, 0 < σ.sign * y → y ∉ v.marks ∧ v.heights k y = h₀

theorem sgn_abs (σ : Side) {x : ℝ} (hx : 0 < σ.sign * x) : σ.sign * x = |x| := by
  cases σ
  · have h : 0 < (-1 : ℝ) * x := hx
    show (-1 : ℝ) * x = _
    rw [abs_of_neg (by linarith)]; ring
  · have h : 0 < (1 : ℝ) * x := hx
    show (1 : ℝ) * x = _
    rw [abs_of_pos (by linarith)]; ring

theorem same_sgn (σ : Side) {x y : ℝ} (hx : 0 < σ.sign * x) (h : |y - x| < |x|) : 0 < σ.sign * y := by
  have h1 := sgn_abs σ hx
  have h2 : -|y - x| ≤ σ.sign * (y - x) := by
    have := neg_abs_le (σ.sign * (y - x))
    rwa [abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul] at this
  nlinarith

theorem Free.flat (hF : Free k v σ h₀) (hx : 0 < σ.sign * x) : Flat k v x |x| h₀ :=
  ⟨by rw [← sgn_abs σ hx]; exact hx, fun y hy => hF y (same_sgn σ hx hy)⟩

/-- **The word of the line from a point of the free ray is legal.** -/
theorem lw_legal (hk : 0 < k) (hv : v.legal) (hF : Free k v σ h₀) (hh : |h₀| < lam k) (hx : 0 < σ.sign * x) : (lw k v x).legal := by
  have hb := N7_1H.stepsOf_valid k v
  have hl : 0 < lam k := (abs_nonneg _).trans_lt hh
  refine ⟨N5_2.word_ordered _ _ _ _, fun s r hr => ?_⟩
  have h1 : s.sign * lam k * (1 + (lw k v x).cum s r) = _ := cum_out hk hb x 0 s hr
  rw [zero_mul, add_zero] at h1
  by_cases hu : 0 < σ.sign * (s.sign * r + x)
  · have h2 : ∀ᶠ z in 𝓝 (s.sign * r + x), (N7_1H.stepsOf k v).value z = h₀ := by
      have h3 : Continuous fun z : ℝ => σ.sign * z := by fun_prop
      filter_upwards [(h3.tendsto (s.sign * r + x)).eventually (lt_mem_nhds hu)] with z hz using (hF z hz).2
    rw [outL_near s h2] at h1
    have h3 := abs_lt.1 hh
    cases s
    · have h1 : (-1 : ℝ) * lam k * (1 + (lw k v x).cum .left r) = h₀ := h1
      by_contra h4
      nlinarith [not_lt.1 h4]
    · have h1 : (1 : ℝ) * lam k * (1 + (lw k v x).cum .right r) = h₀ := h1
      by_contra h4
      nlinarith [not_lt.1 h4]
  · -- on the other side of the origin the sums are those of `v`
    have hx' := sgn_abs σ hx
    obtain ⟨r', hr', e⟩ : ∃ r' : ℝ, 0 ≤ r' ∧ s.sign * r + x = s.sign * r' + 0 := by
      refine ⟨r - |x|, ?_, ?_⟩ <;> cases σ <;> cases s <;> simp only [Side.sign] at * <;> nlinarith
    have h2 := cum_out hk hb 0 0 s hr'
    rw [zero_mul, add_zero, ← e, ← h1] at h2
    have h3 : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hl.ne'
    have h4 := add_left_cancel (mul_left_cancel₀ h3 h2)
    rw [← h4]
    exact (N7_1All.legal_fw hk hv).2 s r' hr'

/-- **The line with a further property of its path.** -/
theorem ae_tie_in (hk : flowing k) {U : TestFamily} (hU : MarkSet k U) (hv : v.legal) {R : ℝ} (hx : Flat k v x R h₀) (hh : |h₀| < lam k) {E : Set Curve}
    (hE : MeasurableSet E) (hae : ∀ᵐ c ∂chordal k (lw k v x), c ∈ E) :
    ∀ᵐ p ∂paired k v, ∃ β, (lw k v x, (β, moveField hWin (x:ℂ) 0 p.2)) ∈ U ∧ β ∈ E ∧ Tie p.1 (β.map (translate x)) x R := by
  have hr := N65_1Fin.ArmS.lw_ready hk.1 hx hh
  set V : TestFamily := U ∩ ({p | p.1 ∈ ({lw k v x} : Set Word)}ᶜ ∪ {p | p.2.1 ∈ E}) with hV
  have hVU : V ⊆ U := inter_subset_left
  have mE : MeasurableSet {p : Word × (Curve × HField) | p.2.1 ∈ E} := measurable_snd.fst hE
  have hVm : MarkSet k V := by
    refine ⟨⟨hU.car.1.inter ((measurable_fst (N72_4Fin.Lnd.word_sing _)).compl.union mE), fun p hp => hU.car.2.1 p (hVU hp), fun w hw => ?_⟩,
      fun p hp => hU.good p (hVU hp), fun p hp q hq => hU.same p (hVU hp) q (hVU hq)⟩
    by_cases e : w = lw k v x
    · subst e
      rw [← N15_6.paired_fst hk.1 hr.1] at hae
      filter_upwards [hU.car.2.2 _ hw, ae_of_ae_map measurable_fst.aemeasurable hae] with z b1 b2 using ⟨b1, .inr b2⟩
    · filter_upwards [hU.car.2.2 _ hw] with z b1 using ⟨b1, .inl e⟩
  filter_upwards [N65_1Fin.ArmS.ae_tie hk hVm hv hx hh] with p ⟨β, a1, T⟩
  exact ⟨β, a1.1, a1.2.resolve_left fun h => h rfl, T⟩

/-- **The path `c` and the line from `x`.** -/
structure Near (c : Curve) (x : ℝ) (D : Curve) : Prop where
  good : N5_3Fin.Good c
  off : realPt x ∉ c.trace
  simple : D.Simple
  start : D.run 0 = realPt x
  fin : D.run 1 = pole
  upper : D.trace ⊆ closure half
  root : pt 0 ∉ D.trace
  rest : Ag c D

theorem ae_near (hk : flowing k) {U : TestFamily} (hU : MarkSet k U) (hv : v.legal) (hF : Free k v σ h₀) (hh : |h₀| < lam k) (hx : 0 < σ.sign * x) :
    ∀ᵐ p ∂paired k v, ∃ β, (lw k v x, (β, moveField hWin (x:ℂ) 0 p.2)) ∈ U ∧ Near p.1 x (β.map (translate x)) := by
  have hl := lw_legal hk.1 hv hF hh hx
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hr := N5_2.ready_of_legal hl
  have hx0 : x ≠ 0 := fun h => by rw [h, mul_zero] at hx; exact lt_irrefl _ hx
  have hE : MeasurableSet {c : Curve | c.run 1 = pole ∧ realPt (-x) ∉ c.trace} :=
    (N1_1.measurable_run 1 (measurableSet_singleton _)).inter (N15_3.measurableSet_mem_trace' (realPt (-x))).compl
  have h1 : ∀ᵐ c ∂chordal k (lw k v x), c ∈ {c : Curve | c.run 1 = pole ∧ realPt (-x) ∉ c.trace} := by
    filter_upwards [N6_3.ae_finish_legal hk.1 hl, N14_2.ordinary_polar ho hl (neg_ne_zero.2 hx0)] with c a b using ⟨a, b⟩
  filter_upwards [ae_tie_in hk hU hv (hF.flat hx) hh hE h1] with p ⟨β, a1, ⟨a2, a3⟩, T⟩
  have hD1 : (β.map (translate x)).run 1 = pole := by
    have h2 : (β.map (translate x)).run 1 = translate x (β.run 1) := N6_3Fin.map_finish_of (N5_2.continuous_translate _) _
    rw [h2, a2]; rfl
  refine ⟨β, a1, T.good, T.off, T.simple, T.start, hD1, T.upper, fun h => a3 ?_, ag_of T.good.1 T.simple T.good.2.2.1 hD1 T.agrees⟩
  rw [N30_2Trace.trace_map _ (N5_2.continuous_translate _)] at h
  obtain ⟨p', hp', e⟩ := h
  have : p' = realPt (-x) := N5_2L.translate_injective (x:ℂ) (e.trans (by
    show pt 0 = pt (((-x : ℝ) : ℂ) + (x : ℂ))
    rw [Complex.ofReal_neg, neg_add_cancel]))
  exact this ▸ hp'

/-- The path visits the ray at arbitrarily small times. -/
theorem ae_small (hk : flowing k) (hv : v.legal) (hc : v.cum σ 0 < avoid k) :
    ∀ᵐ p ∂paired k v, ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0:ℝ) (min 1 ε), p.1.run t ∈ σ.physicalRay := by
  have h := N6_2Germ.n6_2_full k v σ ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal hv) hc
  rw [← N15_6.paired_fst hk.1 hv.1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

end IGBlueprint.Lib.N78_Mcc
