import IGBlueprint.Lib.N72_5FinTpg
import IGBlueprint.Lib.N61_2FinSid

/-!
# Node 72.5, `TipStep`: near the fusion the rest of the path lands at the last mark or beyond it

A copy of `N61_2Fin.nearStep` without the hypothesis `Clear`: the case that the path lands at the last mark is kept.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_3Fin
open IGBlueprint.Lib.N58_1Fin (free_of_line start_lt)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N61_2Fin (mid_line right_side left_side whole_rest flow_shift apart ends)

/-- **A free pole on the far side.** -/
theorem free_mid {W : Angle} (hA : AllGen W) {τ : ℝ≥0} (hτ1 : (τ : ℝ) ≤ 1 / 6) (hosc : ∀ v ≤ τ, |W v - W 0| ≤ π / 16) :
    ∃ g ∈ Ioo (3 * π / 4) (5 * π / 4), Free W τ (W 0 + g) ∧ ∀ m : ℝ → ℝ, Flow (fun r => W r.toNNReal) m τ →
      (m τ = W τ → m 0 - W 0 < g) ∧ (m τ = W τ + 2 * π → g < m 0 - W 0) := by
  have hpi := Real.pi_gt_three
  have hw : Continuous fun r : ℝ => W r.toNNReal := hA.cont.comp continuous_real_toNNReal
  obtain ⟨θ, hθT, hθd, hθg, hθ0⟩ := mid_line τ.coe_nonneg hτ1 hw fun r hr => by
    have := hosc r.toNNReal (coe_le_of hr)
    simpa using this
  simp only [Real.toNNReal_coe] at hθT
  simp only [Real.toNNReal_zero] at hθ0
  have hθi : ∀ r ∈ Icc (0 : ℝ) τ, θ r - W r.toNNReal ∈ Ioo 0 (2 * π) := fun r hr =>
    ⟨by linarith [(hθg r hr).1], by linarith [(hθg r hr).2]⟩
  have Fθ := flow_of_deriv τ.coe_nonneg hw.continuousOn hθd hθi
  have hfree0 : Free W τ (θ 0) := free_of_line hA (ε := π / 2) ⟨by linarith, by linarith⟩ hθd fun r hr =>
    ⟨(hθg r hr).1, by linarith [(hθg r hr).2]⟩
  refine ⟨θ 0 - W 0, hθ0, by rwa [add_sub_cancel], fun m hm => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := start_lt τ.coe_nonneg hm Fθ (by rw [h, hθT]; linarith)
    linarith
  · have := start_lt τ.coe_nonneg Fθ hm (by rw [h, hθT]; linarith)
    linarith

variable {a : CircleWord} {r : Radial}

/-- **Near the fusion the rest of the path lands at the last mark or beyond it.** -/
theorem near_land {t : ℝ≥0} (hl : a.data ≠ []) (hoff : ∀ i, a.offset i = 0) (hmon : ∀ t, Monotone fun i => r.gap a i t) (hR : Run a r)
    (hN : N61_2Fin.Near a r t) : ∃ s g m ψ, g ∈ Ioo 0 (2 * π) ∧ Free (shiftW r.W t) (r.firstFull a - t) (r.W t + g) ∧ FarM (r.atCut a t) s g m ∧
      LandsW (shiftW r.W t) (r.W t) s g m ψ (r.firstFull a - t) ∧ r.V 0 t < r.V (a.data.length - 1) t ∧
      r.W t + m ∈ Icc (r.V 0 t) (r.V (a.data.length - 1) t) := by
  obtain ⟨ht0, htT, hgap, n, hTn, hosc, hside⟩ := hN
  obtain ⟨hM, hb⟩ := ends hl hoff hmon hR
  have hpi := Real.pi_gt_three
  have hn0 : 0 < a.data.length := List.length_pos_iff.2 hl
  set T := r.firstFull a with hTdef
  have hPQ : r.V 0 t < r.V (a.data.length - 1) t := apart hR hoff hM hb htT
  have hg : ∀ (k : a.Idx) t, r.gap a k t = r.V k.val t - r.W t := fun k t => by unfold Radial.gap; rw [hoff, add_zero]
  have hA₁ : AllGen (shiftW r.W t) := N28_1Fin.allGen_shift hR.gen t
  set τ := T - t with hτdef
  have hτ : 0 < τ := tsub_pos_of_lt htT
  have hτT : t + τ = T := add_tsub_cancel_of_le htT.le
  have hτn : τ ≤ 1 / ((n : ℝ≥0) + 6) := tsub_le_iff_left.2 hTn
  have hτ1 : (τ : ℝ) ≤ 1 / 6 := by
    have h1 : ((1 / ((n : ℝ≥0) + 6) : ℝ≥0) : ℝ) ≤ 1 / 6 := by
      push_cast
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact (NNReal.coe_le_coe.2 hτn).trans h1
  have e0 : shiftW r.W t 0 = r.W t := by unfold shiftW; rw [add_zero]
  have eτ : shiftW r.W t τ = r.W T := by unfold shiftW; rw [hτT]
  have hosc₁ : ∀ v ≤ τ, |shiftW r.W t v - shiftW r.W t 0| ≤ π / 16 := fun v hv => by rw [e0]; exact hosc v (hv.trans hτn)
  have hfull : r.allFused a T := N51_1Fin.full_at hR
  have hTcoe : (T : ℝ) - t = τ := by rw [← hτT, NNReal.coe_add]; ring
  have htm : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, NNReal.coe_le_coe.2 htT.le⟩
  have hflow : ∀ M : Angle, Flow (fun r' => r.W r'.toNNReal) (fun r' => M r'.toNNReal) T →
      Flow (fun x => shiftW r.W t x.toNNReal) (fun x => M (t + x.toNNReal)) τ := fun M h => by
    rw [← hTcoe]
    exact flow_shift h htm (fun x hx => by rw [RadSew.toNNReal_add hx.1]; rfl) (fun x hx => by rw [RadSew.toNNReal_add hx.1])
  let i0 : a.Idx := ⟨0, hn0⟩
  let jl : a.Idx := ⟨a.data.length - 1, Nat.sub_lt hn0 one_pos⟩
  have hgi := hgap i0
  have hgj := hgap jl
  rw [hg] at hgi hgj
  unfold fullTurn at hgi hgj
  have hbefore : ∀ x ∈ Ico (0 : ℝ) τ, t + x.toNNReal < T := fun x hx => by
    rw [← hτT]
    exact add_lt_add_right ((Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2) t
  obtain ⟨g₀, hg₀, hfree₀, hline⟩ := free_mid hA₁ hτ1 hosc₁
  have hcut : ∀ k : a.Idx, (r.atCut a t).gap (N21_1Pair.cutLabel r a t k) = r.V k.val t - r.W t := fun k => by
    rw [← hg]; exact N21_1Pair.cutLabel_gap r a t k
  have hwc : ∀ i : (r.atCut a t).Idx, ∃ k : a.Idx, N21_1Pair.cutLabel r a t k = i := (N21_1Pair.cutLabel r a t).surjective
  rcases hside with hs | hs
  · have hf : r.V (a.data.length - 1) T = r.W T := by
      rcases hfull with h | h
      · have := h jl; rw [hg] at this; linarith
      · have h1 := hs τ hτn jl; rw [hτT, h jl] at h1; unfold fullTurn at h1; linarith
    have hfl := hflow _ (hM.flowQ hR.gen.cont T)
    have hend : r.V (a.data.length - 1) (t + (τ : ℝ).toNNReal) = shiftW r.W t τ := by rw [Real.toNNReal_coe, hτT, eτ, hf]
    have hfar : ∀ g, r.V (a.data.length - 1) t - r.W t < g → FarM (r.atCut a t) .right g (r.V (a.data.length - 1) t - r.W t) := fun g h => by
      refine ⟨⟨_, hcut jl⟩, fun i => ?_, by simpa [Side.sign] using h⟩
      obtain ⟨k, rfl⟩ := hwc i
      rw [hcut]; simp only [Side.sign, one_mul]; linarith [(hb t k).2]
    by_cases hhit : radialTip (shiftW r.W t) τ = cis (r.V (a.data.length - 1) t)
    · have h1 := (hline _ hfl).1 hend
      simp only [Real.toNNReal_zero, add_zero] at h1
      rw [e0] at h1 hfree₀
      refine ⟨.right, g₀, _, r.V (a.data.length - 1) t - r.W t, ⟨by linarith [hg₀.1], by linarith [hg₀.2]⟩, hfree₀, hfar _ h1,
        ⟨le_rfl, by simpa [Side.sign] using h1, hgj, by rw [hhit]; congr 1; ring, fun h => absurd rfl h⟩, hPQ, ⟨by linarith, by linarith⟩⟩
    obtain ⟨g, ψ, hg1, hψ1, hψ2, htip, hfree, hvis⟩ := right_side hA₁ hτ hτ1 hfl hend
      (fun x hx => by
        have h1 := apart hR hoff hM hb (hbefore x hx)
        have h2 := hM.low (t + x.toNNReal)
        show 0 < r.V _ (t + x.toNNReal) - r.W (t + x.toNNReal)
        linarith)
      (fun x hx => by
        have := hs x.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hτn) jl
        rwa [hg] at this) hosc₁ (by rw [Real.toNNReal_zero, add_zero]; exact hhit)
    simp only [Real.toNNReal_zero, add_zero] at hψ1 hvis
    rw [e0] at hψ1 hfree htip hvis
    refine ⟨.right, g, _, ψ, ⟨by linarith [hg1.1], by linarith [hg1.2]⟩, hfree, hfar _ (hψ1.trans hψ2),
      ⟨by simpa [Side.sign] using hψ1.le, by simpa [Side.sign] using hψ2, ⟨by linarith [hgj.1], by linarith [hg1.2]⟩, htip,
        fun _ => ⟨r.V (a.data.length - 1) t - r.W t, by simpa [Side.sign] using hψ1, fun v hv φ hφ h1 h2 => ?_⟩⟩, hPQ, ⟨by linarith, by linarith⟩⟩
    simp only [Side.sign, one_mul] at h1 ⊢
    exact hvis v hv φ ⟨hφ.1, h1⟩ h2
  · have hf : r.V 0 T = r.W T + 2 * π := by
      rcases hfull with h | h
      · have h1 := hs τ hτn i0; rw [hτT, h i0] at h1; linarith
      · have := h i0; rw [hg] at this; unfold fullTurn at this; linarith
    have hfl := hflow _ (hM.flowP hR.gen.cont T)
    have hend : r.V 0 (t + (τ : ℝ).toNNReal) = shiftW r.W t τ + 2 * π := by rw [Real.toNNReal_coe, hτT, eτ, hf]
    have hfar : ∀ g, g < r.V 0 t - r.W t → FarM (r.atCut a t) .left g (r.V 0 t - r.W t) := fun g h => by
      refine ⟨⟨_, hcut i0⟩, fun i => ?_, by simp only [Side.sign]; linarith⟩
      obtain ⟨k, rfl⟩ := hwc i
      rw [hcut]; simp only [Side.sign, neg_mul, one_mul]; linarith [(hb t k).1]
    by_cases hhit : radialTip (shiftW r.W t) τ = cis (r.V 0 t)
    · have h1 := (hline _ hfl).2 hend
      simp only [Real.toNNReal_zero, add_zero] at h1
      rw [e0] at h1 hfree₀
      refine ⟨.left, g₀, _, r.V 0 t - r.W t, ⟨by linarith [hg₀.1], by linarith [hg₀.2]⟩, hfree₀, hfar _ h1,
        ⟨le_rfl, by simp only [Side.sign]; linarith, hgi, by rw [hhit]; congr 1; ring, fun h => absurd rfl h⟩, hPQ, ⟨by linarith, by linarith⟩⟩
    obtain ⟨g, ψ, hg1, hψ1, hψ2, htip, hfree, hvis⟩ := left_side hA₁ hτ hτ1 hfl hend
      (fun x hx => by
        have h1 := apart hR hoff hM hb (hbefore x hx)
        have h2 := hM.high (t + x.toNNReal)
        show r.V _ (t + x.toNNReal) - r.W (t + x.toNNReal) < _
        linarith)
      (fun x hx => by
        have := hs x.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hτn) i0
        rwa [hg] at this) hosc₁ (by rw [Real.toNNReal_zero, add_zero]; exact hhit)
    simp only [Real.toNNReal_zero, add_zero] at hψ1 hvis
    rw [e0] at hψ1 hfree htip hvis
    refine ⟨.left, g, _, ψ, ⟨by linarith [hg1.1], by linarith [hg1.2]⟩, hfree, hfar _ (hψ2.trans hψ1),
      ⟨by simp only [Side.sign]; linarith, by simp only [Side.sign]; linarith, ⟨by linarith [hg1.1], by linarith [hgi.2]⟩, htip,
        fun _ => ⟨r.V 0 t - r.W t, by simp only [Side.sign]; linarith, fun v hv φ hφ h1 h2 => ?_⟩⟩, hPQ, ⟨by linarith, by linarith⟩⟩
    simp only [Side.sign, neg_mul, one_mul, neg_lt_neg_iff, neg_le_neg_iff] at h1 ⊢
    exact hvis v hv φ ⟨h1, hφ.2⟩ h2

end IGBlueprint.Lib.N72_5Fin
