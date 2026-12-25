import MoT.S09B1Def
import MoT.S04L2

/-!
# 9b1, part A: single paths
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.Williams (hitLevel)
open scoped NNReal ENNReal

namespace MoT.S09B1

variable {v d : ℝ}

/-- Lemma 4.1, first part, at every level. -/
theorem lastPassage (hv : 0 < v) (hd : 0 ≤ d) (c : ℝ) (hc : 0 < c) : S04B1.LastPassage v d c := S04L2.last_passage hv hd hc

/-- Times at which a continuous path takes values tending to infinity tend to infinity. -/
theorem tendsto_time {x : ℝ≥0 → ℝ} (hx : Continuous x) {T : ℝ → ℝ≥0} {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (h : ∀ᶠ b in atTop, x (T b) = g b) : Tendsto T atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := K)).bddAbove_image hx.continuousOn
  filter_upwards [h, hg.eventually_gt_atTop C] with b hb hCb
  by_contra hc
  have h2 := hC ⟨_, ⟨zero_le, (not_le.1 hc).le⟩, rfl⟩
  rw [hb] at h2
  linarith

/-- The samples with the properties used below. -/
structure GoodTwo (v d : ℝ) (β : TwoSided) : Prop where
  zero : β.1 0 = 0 ∧ condPos v d β.2.1 0 = 0
  pos : ∀ u : ℝ≥0, 0 < u → 0 < condPos v d β.2.1 u
  top : Tendsto (condPos v d β.2.1) atTop atTop

theorem ae_goodTwo (hv : 0 < v) (hd : 0 ≤ d) : ∀ᵐ β ∂twoSided, GoodTwo v d β := by
  have h1 := S04L2.ae_condPosLaw hv hd
  rw [← S04B1.map_rPath] at h1
  have h2 := ae_of_ae_map (S04B1.measurable_rPath v d).aemeasurable h1
  filter_upwards [S04B1.ae_zero v d, S04B1.measurePreserving_fst₃.quasiMeasurePreserving.ae h2,
    S04B1.measurePreserving_fst₃.quasiMeasurePreserving.ae (S04B1.ae_tendsto_condPos (lastPassage hv hd) hv)] with β h0 h3 h4
  exact ⟨h0, h3.2, h4⟩

variable {β : TwoSided}

theorem GoodTwo.isGreatest (h : GoodTwo v d β) {c : ℝ} (hc : 0 < c) :
    IsGreatest {t : ℝ≥0 | condPos v d β.2.1 t = c} (S04B1.hitT v d c β) := by
  have hR := continuous_condPos v d β.2.1
  obtain ⟨s, hs⟩ := eventually_atTop.1 (h.top.eventually_gt_atTop c)
  have hb : BddAbove {t : ℝ≥0 | condPos v d β.2.1 t = c} := ⟨s, fun u hu => by
    by_contra hc'
    exact absurd (hs u (not_le.1 hc').le) (by rw [show condPos v d β.2.1 u = c from hu]; exact lt_irrefl c)⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ s) hR.continuousOn
    ⟨by rw [h.zero.2]; exact hc.le, (hs s le_rfl).le⟩
  exact ⟨(isClosed_eq hR continuous_const).csSup_mem ⟨t, ht⟩ hb, fun u hu => le_csSup hb hu⟩

theorem GoodTwo.isLeast (h : GoodTwo v d β) (m b : ℝ) :
    IsLeast {t : ℝ≥0 | shifted v d m b β t = b} (S04B1.hitT v d (b - m) β) := by
  set T := S04B1.hitT v d (b - m) β with hT
  have e : ∀ u, shifted v d m b β u = b + (√v * β.1 (u - T) + d * (u - T : ℝ≥0)) - condPos v d β.2.1 (T - u) := fun u => rfl
  constructor
  · show shifted v d m b β T = b
    rw [e, tsub_self, h.zero.1, h.zero.2]; simp
  · intro t ht
    by_contra hc
    have hc : t < T := not_le.1 hc
    have ht : shifted v d m b β t = b := ht
    rw [e, tsub_eq_zero_of_le hc.le, h.zero.1] at ht
    have := h.pos (T - t) (tsub_pos_of_lt hc)
    simp only [NNReal.coe_zero, mul_zero, add_zero] at ht
    linarith

theorem GoodTwo.shifted_zero (h : GoodTwo v d β) {m b : ℝ} (hmb : m < b) : shifted v d m b β 0 = m := by
  set T := S04B1.hitT v d (b - m) β with hT
  have e : shifted v d m b β 0 = b + (√v * β.1 (0 - T) + d * (0 - T : ℝ≥0)) - condPos v d β.2.1 (T - 0) := rfl
  have h1 : condPos v d β.2.1 T = b - m := (h.isGreatest (sub_pos.2 hmb)).1
  rw [e, tsub_eq_zero_of_le (zero_le : 0 ≤ T), tsub_zero, h.zero.1, h1]
  simp

theorem radial_path' (hv : 0 < v) (hd : 0 ≤ d) : ∀ᵐ β ∂twoSided, Continuous (firstHit v d β) ∧
    (∀ m b : ℝ, m < b →
      IsGreatest {t : ℝ≥0 | firstHit v d β (-(t : ℝ)) = m - b} (S04B1.hitT v d (b - m) β) ∧
      IsLeast {t : ℝ≥0 | shifted v d m b β t = b} (S04B1.hitT v d (b - m) β) ∧
      hitLevel (shifted v d m b β) b = S04B1.hitT v d (b - m) β ∧ shifted v d m b β 0 = m ∧
      ∀ u : ℝ≥0, shifted v d m b β u = b + firstHit v d β ((u : ℝ) - S04B1.hitT v d (b - m) β)) ∧
    ∀ m : ℝ, Tendsto (fun b => S04B1.hitT v d (b - m) β) atTop atTop := by
  filter_upwards [ae_goodTwo hv hd] with β h
  refine ⟨S04B1.continuous_firstHit h.zero, fun m b hmb => ⟨?_, h.isLeast m b, (h.isLeast m b).csInf_eq, h.shifted_zero hmb,
    shifted_apply_of_zero h.zero m b⟩, fun m => ?_⟩
  · have e : {t : ℝ≥0 | firstHit v d β (-(t : ℝ)) = m - b} = {t : ℝ≥0 | condPos v d β.2.1 t = b - m} := by
      ext t
      simp only [mem_ofPred_eq]
      rw [S04B1.firstHit_of_nonpos h.zero (neg_nonpos.2 (NNReal.coe_nonneg t)), neg_neg, Real.toNNReal_coe]
      constructor <;> intro h' <;> linarith
    rw [e]; exact h.isGreatest (sub_pos.2 hmb)
  · refine tendsto_time (continuous_condPos v d β.2.1) (tendsto_atTop_add_const_right atTop (-m) tendsto_id) ?_
    filter_upwards [eventually_gt_atTop m] with b hb
    rw [(h.isGreatest (sub_pos.2 hb)).1]; simp [sub_eq_add_neg]

end MoT.S09B1
