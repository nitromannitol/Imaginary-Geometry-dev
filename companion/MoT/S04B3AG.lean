import MoT.Pf.S02_B3bK
import MoT.S04B3AA

/-!
# 4.B3a, part G: the clock as a Borel function of the path and the time

`G2 β (f, t)` is the limit of the counts of gaps of the zero set of `f`, `S08I.clk`, read at dyadic times. It is jointly measurable, and it is the
clock whenever the limit exists (`G2_eq`). The limit exists after a shift to a point of the set (`S02_B6b.localTime_shift`) and after scaling (`pw_scale`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open MoT.Pf.S02_B3b
open scoped NNReal ENNReal

namespace MoT.S04B3A

/-- The limit of the counts of gaps, for each time. -/
def PW (β : ℝ) (F : Set ℝ≥0) (l : ℝ≥0 → ℝ≥0) : Prop :=
  ∀ t, Tendsto (fun δ : ℝ => Real.Gamma (1 - β) * δ ^ β * Lev.gapCount F δ t) (𝓝[>] 0) (𝓝 (l t : ℝ))

theorem clk_pw {β : ℝ} {f : C(ℝ≥0, ℝ)} {l : ℝ≥0 → ℝ≥0} (h : PW β (Z f) l) (t : ℝ≥0) : S08I.clk β f t = l t := by
  refine Tendsto.limUnder_eq ((h t).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩))
  exact Eventually.of_forall fun n => by show (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity

/-- The clock at a time, jointly in path and time. -/
def G2 (β : ℝ) (q : C(ℝ≥0, ℝ) × ℝ≥0) : ℝ≥0∞ := liminf (fun n : ℕ => ENNReal.ofReal (S08I.clk β q.1 (up n q.2))) atTop

theorem measurable_G2 (β : ℝ) : Measurable (G2 β) := by
  refine Measurable.liminf fun n => Measurable.ennreal_ofReal ?_
  have h : Measurable fun q : C(ℝ≥0, ℝ) × ℕ => S08I.clk β q.1 (dd (q.2 + 1, n)) :=
    measurable_from_prod_countable_left fun k => by
      have h0 := S08I.measurable_clk β (dd (k + 1, n))
      exact h0
  have h2 : Measurable fun q : C(ℝ≥0, ℝ) × ℝ≥0 => (q.1, ⌊q.2 * 2 ^ n⌋₊) :=
    measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_snd.mul_const _))
  have e : (fun q : C(ℝ≥0, ℝ) × ℝ≥0 => S08I.clk β q.1 (up n q.2)) = (fun q : C(ℝ≥0, ℝ) × ℕ => S08I.clk β q.1 (dd (q.2 + 1, n))) ∘
      fun q : C(ℝ≥0, ℝ) × ℝ≥0 => (q.1, ⌊q.2 * 2 ^ n⌋₊) := by
    funext q; simp only [Function.comp, up_eq]
  rw [e]; exact h.comp h2

theorem G2_eq {β : ℝ} {f : C(ℝ≥0, ℝ)} {l : ℝ≥0 → ℝ≥0} (h : PW β (Z f) l) (hc : Continuous l) (t : ℝ≥0) : G2 β (f, t) = l t := by
  refine Tendsto.liminf_eq ?_
  simp only [clk_pw h, ENNReal.ofReal_coe_nnreal]
  exact ENNReal.tendsto_coe.2 ((hc.tendsto t).comp (tendsto_of_between (fun n => (lt_up n t).le) fun n => up_le n t))

/-- Scaling of the count. -/
theorem gapCount_scale (F : Set ℝ≥0) {k : ℝ≥0} (hk : 0 < k) (δ : ℝ) (t : ℝ≥0) :
    Lev.gapCount {s | k * s ∈ F} δ t = Lev.gapCount F (k * δ) (k * t) := by
  have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 hk
  have cc : ∀ u : ℝ≥0, k * (k⁻¹ * u) = u := fun u => mul_inv_cancel_left₀ hk.ne' u
  refine ncard_congr (fun g _ => (k * g.1, k * g.2)) (fun g hg => ?_) (fun g g' _ _ e => ?_) fun g hg => ?_
  · obtain ⟨g0, g1, g2⟩ := hg
    refine ⟨⟨mul_lt_mul_of_pos_left g0.lt hk, g0.left, g0.right, fun u hu h => ?_⟩, mul_le_mul_right g1 k, ?_⟩
    · refine g0.empty (k⁻¹ * u) ⟨?_, ?_⟩ (show k * (k⁻¹ * u) ∈ F by rwa [cc])
      · exact (lt_inv_mul_iff₀ hk).2 hu.1
      · exact (inv_mul_lt_iff₀ hk).2 hu.2
    · show (k : ℝ) * δ < ((k * g.2 : ℝ≥0) : ℝ) - (k * g.1 : ℝ≥0)
      push_cast; rw [← mul_sub]; exact mul_lt_mul_of_pos_left g2 hk'
  · simp only [Prod.mk.injEq] at e
    exact Prod.ext (mul_left_cancel₀ hk.ne' e.1) (mul_left_cancel₀ hk.ne' e.2)
  · obtain ⟨g0, g1, g2⟩ := hg
    refine ⟨(k⁻¹ * g.1, k⁻¹ * g.2), ⟨⟨?_, ?_, ?_, fun u hu h => ?_⟩, (inv_mul_le_iff₀ hk).2 g1, ?_⟩, Prod.ext (cc _) (cc _)⟩
    · exact mul_lt_mul_of_pos_left g0.lt (inv_pos.2 hk)
    · show k * (k⁻¹ * g.1) ∈ F; rw [cc]; exact g0.left
    · show k * (k⁻¹ * g.2) ∈ F; rw [cc]; exact g0.right
    · exact g0.empty (k * u) ⟨(inv_mul_lt_iff₀ hk).1 hu.1, (lt_inv_mul_iff₀ hk).1 hu.2⟩ h
    · show δ < ((k⁻¹ * g.2 : ℝ≥0) : ℝ) - (k⁻¹ * g.1 : ℝ≥0)
      push_cast; rw [← mul_sub, lt_inv_mul_iff₀ hk']; exact g2

theorem pw_scale {β : ℝ} {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} (h : PW β F l) {k : ℝ≥0} (hk : 0 < k) :
    PW β {s | k * s ∈ F} fun t => k ^ (-β) * l (k * t) := by
  intro t
  have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 hk
  have h1 : Tendsto (fun δ : ℝ => (k : ℝ) * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => mul_pos hk' hδ⟩
    have : Tendsto (fun δ : ℝ => (k : ℝ) * δ) (𝓝 0) (𝓝 (k * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := ((h (k * t)).comp h1).const_mul ((k : ℝ) ^ (-β))
  rw [NNReal.coe_mul, NNReal.coe_rpow]
  refine h2.congr' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_)
  simp only [Function.comp, gapCount_scale F hk]
  rw [Real.mul_rpow hk'.le hδ.le, Real.rpow_neg hk'.le]
  field_simp

/-- The clock does not move where there is no point of the set. -/
theorem flat {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} (h : Lev.IsClock F l) {s t : ℝ≥0} (hst : s ≤ t) (he : ∀ u ∈ Ioo s t, u ∉ F) : l s = l t := by
  refine le_antisymm (h.mono hst) (not_lt.1 fun hlt => ?_)
  obtain ⟨v, h1, h2⟩ := exists_between hlt
  obtain ⟨e, hm⟩ := S08I.invR_spec h v
  refine he _ ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩ hm
  · exact h1.not_ge (e ▸ h.mono hle)
  · exact h2.not_ge (e ▸ h.mono hle)

end MoT.S04B3A
