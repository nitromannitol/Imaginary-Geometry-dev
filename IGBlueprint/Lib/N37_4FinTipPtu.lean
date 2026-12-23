import IGBlueprint.Lib.N37_4FinTipEnd
import IGBlueprint.Lib.N37_4FinTipBrs
import IGBlueprint.Lib.N37_4FinGeqUnz
import IGBlueprint.Lib.N28_2P2aZip
import IGBlueprint.Lib.N10_6FinSeg

/-!
# Node 37.4: the partner chord depends on the ray up to the stop only through the stopped piece

`PClk.seg_eq`: the segment of the partner up to the stop is the preimage of the ray under the chart. `clk_unzip`: partners of two rays which
agree up to the stop have the same time and the same unzipping map. `PClk.goes`: the clock of `GeoStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (kcap)

variable {q ρ : ℝ} {e e' : PlaneRay} {i : Chx} {T T' T₁' : ℝ} {a a' : Stage} {t t' : ℝ≥0} {σ σ' : ℝ → ℝ}

theorem PClk.pos (h : PClk ρ e i T T' a t σ) (hs : (i.s : ℝ) < T) : 0 < t := by
  have h1 := h.mono ⟨le_rfl, hs.le.trans h.lt.le⟩ ⟨hs.le, h.lt.le⟩ hs
  rw [h.zero, h.stop] at h1; exact_mod_cast h1

theorem PClk.alive (h : PClk ρ e i T T' a t σ) (hs : (i.s : ℝ) < T) : (t : ℝ≥0∞) < a.life := by
  have h1 := h.mono ⟨hs.le, h.lt.le⟩ ⟨hs.le.trans h.lt.le, le_rfl⟩ h.lt
  rw [h.stop] at h1
  refine lt_of_le_of_lt ?_ h.live
  rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h1.le

/-- **The clock of the geometric step.** -/
theorem PClk.goes (h : PClk ρ e i T T' a t σ) (hs : (i.s : ℝ) < T) : Goes ρ e T i a t :=
  ⟨h.pos hs, h.alive hs, σ, h.cont.mono (Icc_subset_Icc_right h.lt.le), h.mono.mono (Icc_subset_Icc_right h.lt.le), h.zero, h.stop,
    fun y hy => ⟨h.first y hy, (h.ride y ⟨hy.1, hy.2.trans h.lt.le⟩).2⟩⟩

theorem eta_zero (h : Rgl q a) : a.η 0 = 0 := by
  obtain ⟨⟨h0, -, -⟩, -⟩ := h.gen
  exact h0

/-- **The segment up to the stop.** -/
theorem PClk.seg_eq (h : PClk ρ e i T T' a t σ) (hs : (i.s : ℝ) < T) (hR : Rgl q a) :
    a.segment t = Curve.ofFun fun x => pt (a.η (σ (i.s + (T - i.s) * x)).toNNReal) := by
  have ht : (0 : ℝ) < t := h.pos hs
  have hd : 0 < T - i.s := by linarith
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, (i.s : ℝ) + (T - i.s) * x ∈ Icc (i.s : ℝ) T' := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2, h.lt]⟩
  symm
  refine N62_7Fin.ofFun_reparam (g := fun u => pt (a.η ((t : ℝ) * u).toNNReal)) (φ := fun x => σ (i.s + (T - i.s) * x) / t) ?_ ?_ fun u _ => ?_
  · exact (OnePoint.continuous_coe.comp (hR.1.reg.cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
  · have hm' : ∀ x ∈ Icc (0 : ℝ) 1, (i.s : ℝ) + (T - i.s) * x ∈ Icc (i.s : ℝ) T := fun x hx => ⟨(hm x hx).1, by nlinarith [hx.2]⟩
    have hσ : MonotoneOn (fun x => σ (i.s + (T - i.s) * x) / t) (Icc 0 1) := fun x hx y hy hxy =>
      div_le_div_of_nonneg_right (h.mono.monotoneOn (hm x hx) (hm y hy) (by nlinarith)) ht.le
    have e0 : σ (i.s + (T - i.s) * 0) / t = 0 := by rw [mul_zero, add_zero, h.zero, zero_div]
    have e1 : σ (i.s + (T - i.s) * 1) / t = 1 := by rw [mul_one, add_sub_cancel, h.stop, div_self ht.ne']
    refine ⟨hσ, fun x hx => ⟨?_, ?_⟩, ?_⟩
    · have := hσ ⟨le_rfl, zero_le_one⟩ hx hx.1
      simp only at this; rwa [e0] at this
    · have := hσ hx ⟨zero_le_one, le_rfl⟩ hx.2
      simp only at this; rwa [e1] at this
    · have hc : ContinuousOn (fun x => σ (i.s + (T - i.s) * x) / t) (Icc 0 1) :=
        ((h.cont.comp (f := fun x : ℝ => (i.s : ℝ) + (T - i.s) * x) (by fun_prop) hm).div_const _)
      have := intermediate_value_Icc zero_le_one hc
      rwa [e0, e1] at this
  · show pt (a.η ((t : ℝ) * (σ _ / t)).toNNReal) = _
    rw [mul_div_cancel₀ _ ht.ne']

/-- **Partners of rays which agree up to the stop.** -/
theorem clk_unzip (h : PClk ρ e i T T' a t σ) (h' : PClk ρ e' i T T₁' a' t' σ') (hs : (i.s : ℝ) < T) (hR : Rgl q a) (hR' : Rgl q a')
    (hχ : ∀ z, i.χ ρ e' z = i.χ ρ e z) (hi : InjOn (i.χ ρ e) H) (he : ∀ u ≤ T, e'.η u = e.η u) : t = t' ∧ EqOn (a.unzip t) (a'.unzip t') H := by
  have h1 : a.segment t = a'.segment t' := by
    rw [h.seg_eq hs hR, h'.seg_eq hs hR']
    refine N5_2.ofFun_congr fun x hx => ?_
    have hxT : (i.s : ℝ) + (T - i.s) * x ≤ T := by nlinarith [hx.2]
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, add_zero, h.zero, h'.zero, Real.toNNReal_zero, eta_zero hR, eta_zero hR']
    · have hxs : (i.s : ℝ) < i.s + (T - i.s) * x := by nlinarith
      obtain ⟨k1, k2⟩ := h.ride _ ⟨hxs, hxT.trans h.lt.le⟩
      obtain ⟨k3, k4⟩ := h'.ride _ ⟨hxs, hxT.trans h'.lt.le⟩
      rw [he _ hxT, k2, hχ] at k4
      rw [hi k1.2 k3.2 k4]
  obtain ⟨h2, h3⟩ := N10_6Fin.seg_det ⟨hR.gen, hR.w_cont, hR.w_zero⟩ ⟨hR'.gen, hR'.w_cont, hR'.w_zero⟩ (h.alive hs) (h'.alive hs) h1
  subst h2
  exact ⟨rfl, fun z hz => N28_2P2a.unzip_congr hR.w_cont hR.w_zero hR'.w_cont hR'.w_zero h3 hz⟩

end IGBlueprint.Lib.N37_4Fin
