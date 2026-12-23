import IGBlueprint.Lib.N72_3FinNulIns
import IGBlueprint.Lib.N72_3FinNulWin

/-!
# Node 72.3, `NullStep`: the flow carries null sets to null sets

`ins_zn`: the value of the gap of a split point inside the disc a short time later is a value of `Zn`, on one of the two sides, with the noise read
from an earlier time. `null_fwd`: the flow is a contraction, so it carries null sets to null sets.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib RadSew IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin

variable {W : Angle} {w g g' : ℝ → ℝ} {s s' τ T : ℝ}

theorem Gu.res (hg : Gu w s T g) (hτ : τ ≤ T) : Gu w s τ g :=
  ⟨hg.1.mono (Icc_subset_Icc_right hτ), fun u hu => hg.2.1 u ⟨hu.1, hu.2.trans hτ⟩, fun a ha t ht => hg.2.2 a ⟨ha.1, ha.2.trans_le hτ⟩ t ⟨ht.1, ht.2.trans hτ⟩⟩

/-- **The gap, read from an earlier time.** -/
theorem Gu.shift (hg : Gu w s τ g) (a : ℝ) {w' : ℝ → ℝ} (c : ℝ) (hw : ∀ u, s - a ≤ u → w' u = w (a + u) - c) :
    Gu w' (s - a) (τ - a) fun u => g (a + u) := by
  refine ⟨hg.1.comp (continuous_const.add continuous_id).continuousOn fun u hu => ⟨?_, ?_⟩, fun u hu => hg.2.1 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    fun b hb t ht => ?_⟩
  · show s ≤ a + u; linarith [hu.1]
  · show a + u ≤ τ; linarith [hu.2]
  · simp only
    rw [hg.2.2 (a + b) ⟨by linarith [hb.1], by linarith [hb.2]⟩ (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩, hw t (by linarith [hb.1, ht.1]),
      hw b hb.1.le, intervalIntegral.integral_comp_add_left (fun r => Real.cot (g r / 2)) a]
    ring

/-- **A short time later the value is a value of `Zn`.** -/
theorem zn_of_pair {a : ℝ} (ha : a < s) (hsτ : s < τ) {h : ℝ → ℝ} (hg : Gz w s τ g) (hh : Gz (fun r => -w r) s τ h)
    (hgh : ∀ u ∈ Ioc s τ, g u + h u < 2 * π) {w' : ℝ → ℝ} (c : ℝ) (hw : ∀ u, 0 ≤ u → w' u = w (a + u) - c) : g τ ∈ Zn w' (τ - a) := by
  have hsa : 0 < s - a := sub_pos.2 ha
  refine ⟨s - a, ⟨hsa, by linarith⟩, _, _, ⟨hg.1.shift a c fun u hu => hw u (hsa.le.trans hu), ?_⟩, ⟨hh.1.shift a (-c) fun u hu => ?_, ?_⟩, fun u hu => ?_, ?_⟩
  · simp only [add_sub_cancel]; exact hg.2
  · rw [hw u (hsa.le.trans hu)]; ring
  · simp only [add_sub_cancel]; exact hh.2
  · exact hgh _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · simp only [add_sub_cancel]

/-- **Two gaps come closer.** -/
theorem gu_contr (hw : Continuous w) (hg : Gu w s T g) (hg' : Gu w s' T g') (hs : s < τ) (hs' : s' < τ) (hτ : τ < T) : |g T - g' T| ≤ |g τ - g' τ| := by
  have h1 : Icc τ T ⊆ Icc s T := Icc_subset_Icc_left hs.le
  have h2 : Icc τ T ⊆ Icc s' T := Icc_subset_Icc_left hs'.le
  obtain ⟨e, he, hE⟩ := margin (hg.1.mono h1) fun r h => hg.2.1 r ⟨hs.trans_le h.1, h.2⟩
  obtain ⟨e', he', hE'⟩ := margin (hg'.1.mono h2) fun r h => hg'.2.1 r ⟨hs'.trans_le h.1, h.2⟩
  set ε := min e e' / 2
  have hε : 0 < ε := half_pos (lt_min he he')
  have h3 : ε < e := (half_lt_self (lt_min he he')).trans_le (min_le_left _ _)
  have h4 : ε < e' := (half_lt_self (lt_min he he')).trans_le (min_le_right _ _)
  have hεπ : ε < π := by have := hE τ ⟨le_rfl, hτ.le⟩; linarith [this.1, this.2]
  have hwc : Continuous fun u => w (τ + u) - w τ := by fun_prop
  have t0 : T - τ ∈ Icc 0 (T - τ) := ⟨by linarith, le_rfl⟩
  have h5 := gz_ys hg hε hεπ ⟨hs, hτ⟩ (fun u hu => ⟨by linarith [(hE u hu).1], by linarith [(hE u hu).2]⟩) hwc (fun u _ => rfl) _ t0
  have h6 := gz_ys hg' hε hεπ ⟨hs', hτ⟩ (fun u hu => ⟨by linarith [(hE' u hu).1], by linarith [(hE' u hu).2]⟩) hwc (fun u _ => rfl) _ t0
  rw [add_sub_cancel] at h5 h6
  rw [h5, h6]
  exact Ys_contr hε hεπ hwc _ _ t0.1

/-- **The flow carries null sets to null sets.** -/
theorem null_fwd (hw : Continuous w) (hτ : τ < T) {N : Set ℝ} (hN : volume N = 0) :
    volume {x | ∃ s < τ, ∃ g, Gu w s T g ∧ g τ ∈ N ∧ g T = x} = 0 := by
  set N' : Set ℝ := {n | n ∈ N ∧ ∃ s < τ, ∃ g, Gu w s T g ∧ g τ = n} with hN'
  choose! S hS G hG hGn using fun n (hn : n ∈ N') => hn.2
  have hL : LipschitzOnWith 1 (fun n => G n T) N' := LipschitzOnWith.of_dist_le_mul fun n hn m hm => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have := gu_contr hw (hG n hn) (hG m hm) (hS n hn) (hS m hm) hτ
    rwa [hGn n hn, hGn m hm] at this
  have h0 : volume N' = 0 := measure_mono_null (fun n hn => hn.1) hN
  have h1 : volume ((fun n => G n T) '' N') = 0 := by
    have h1 := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
    simp only [hausdorffMeasure_real, h0, mul_zero] at h1
    exact nonpos_iff_eq_zero.1 h1
  refine measure_mono_null ?_ h1
  rintro x ⟨s, hs, g, hg, hgN, rfl⟩
  have hn : g τ ∈ N' := ⟨hgN, s, hs, g, hg, rfl⟩
  refine ⟨g τ, hn, ?_⟩
  have := gu_contr hw (hG _ hn) hg (hS _ hn) hs hτ
  rw [hGn _ hn, sub_self, abs_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- **The split points inside the disc, a short time after the split.** -/
theorem ins_zn (hA : AllGen W) {q s t T : ℝ≥0} (hqs : q < s) (hst : s < t) (htT : t < T) {y : ℝ} (hy : y - W T ∈ Ioo 0 (2 * π))
    (hs : radialTip W s = radialInv W T (cis y)) (hc : radialTip W s ∉ circle) (hu : ∀ u ≤ T, radialTip W u = radialTip W s → u = s)
    (hsep : ∀ u ∈ Ico q s, ∀ v ∈ Ioc s t, radialTip W u ≠ radialTip W v) :
    Gu (nz W) s T (cg W T y) ∧ ∃ v > s, ∀ τ : ℝ≥0, s < τ → τ ≤ v → τ < T → ∀ a < s,
      cg W T y τ ∈ Zn (fun u => -(W (a + u.toNNReal) - W a)) (τ - a : ℝ≥0) ∨
      2 * π - cg W T y τ ∈ Zn (fun u => W (a + u.toNNReal) - W a) (τ - a : ℝ≥0) := by
  obtain ⟨hG, h0⟩ := ins_gap hA hy (hst.trans htT) hs hc hu
  obtain ⟨v, hv, -, hrise⟩ := rise hA hqs hst htT hc hu hsep
  have hnc := nz_cont hA.cont
  obtain ⟨δ, hδ, h1⟩ := open1 hnc (s : ℝ)
  obtain ⟨δ', hδ', h2⟩ := open1 hnc.neg (s : ℝ)
  have hlt : (s : ℝ) < v := NNReal.coe_lt_coe.2 hv
  refine ⟨hG, min v (s + min δ.toNNReal δ'.toNNReal / 2), lt_min hv (lt_add_of_pos_right _ (half_pos (lt_min (Real.toNNReal_pos.2 hδ) (Real.toNNReal_pos.2 hδ')))),
    fun τ hsτ hτv hτT a has => ?_⟩
  have hsτ' : (s : ℝ) < τ := NNReal.coe_lt_coe.2 hsτ
  have hm : (τ : ℝ) ≤ s + min δ δ' / 2 := by
    have := NNReal.coe_le_coe.2 (hτv.trans (min_le_right _ _))
    push_cast at this
    rwa [Real.coe_toNNReal _ hδ.le, Real.coe_toNNReal _ hδ'.le] at this
  have hmp : 0 < min δ δ' := lt_min hδ hδ'
  have hτ1 : (τ : ℝ) ∈ Ioo (s : ℝ) (s + δ) := ⟨hsτ', by linarith [min_le_left δ δ']⟩
  have hτ2 : (τ : ℝ) ∈ Ioo (s : ℝ) (s + δ') := ⟨hsτ', by linarith [min_le_right δ δ']⟩
  have hcl := en_closed hA hsτ fun u h3 h4 => hrise u h3 (h4.trans (hτv.trans (min_le_left _ _)))
  have hGτ := hG.res (τ := τ) (NNReal.coe_le_coe.2 hτT.le)
  have haτ : a ≤ τ := has.le.trans hsτ.le
  have has' : (a : ℝ) < s := NNReal.coe_lt_coe.2 has
  have hr : ∀ u : ℝ, 0 ≤ u → ((a : ℝ) + u).toNNReal = a + u.toNNReal := fun u hu => by
    rw [Real.toNNReal_add (NNReal.coe_nonneg a) hu, Real.toNNReal_coe]
  rw [NNReal.coe_sub haτ]
  rcases h0 with h0 | h0
  · obtain ⟨h, hh, hgh⟩ := pair_of hnc hsτ' hcl (h1 τ hτ1) ⟨hGτ, h0⟩
    refine Or.inl (zn_of_pair has' hsτ' ⟨hGτ, h0⟩ hh hgh (-W a) fun u hu => ?_)
    unfold nz; rw [hr u hu]; ring
  · have hcl' : IsClosed (En (fun r => -nz W r) s τ) := by rw [en_co]; exact hcl.preimage (by fun_prop)
    have hz : Gz (fun r => -nz W r) s τ fun u => 2 * π - cg W T y u := ⟨hGτ.co, by simp only [h0, sub_self]⟩
    obtain ⟨h, hh, hgh⟩ := pair_of hnc.neg hsτ' hcl' (h2 τ hτ2) hz
    refine Or.inr (zn_of_pair has' hsτ' hz hh hgh (W a) fun u hu => ?_)
    unfold nz; rw [hr u hu]; ring

end IGBlueprint.Lib.N72_3Fin
