import IGBlueprint.Lib.N64_1FinTrn
import IGBlueprint.Lib.N61_2FinNea

/-!
# Node 64.1: the sign of the last turn (`SignStep`)

`line_free`: the access of a point between two lines comes from a free point. `sign_of`: the two cases, with the landing angle given.
`late`: the late cut and its landing; this is an ADAPTED COPY of the first part of `N61_2Fin.nearStep`, which does not say which side
of its conclusion holds.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_3Fin
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec radialCoverInv_add)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N61_2Fin (Near ends apart flow_shift right_side left_side tendStep)
open IGBlueprint.Lib.RadSew (shiftW)

section Path
variable {W P Q : Angle}

/-- **The access of a point between the two marks** belongs to a free point. -/
theorem line_free (hA : AllGen W) (hM : Marks2 W P Q) {t : ℝ≥0} {ξ : ℝ} (h1 : P t < ξ) (h2 : ξ < Q t) :
    ∃ α, Free W t α ∧ radialInv W t (cis ξ) = cis α := by
  have hw : Continuous fun r : ℝ => W r.toNNReal := hA.cont.comp continuous_real_toNNReal
  obtain ⟨θ, hθ, ε, hε, hd, hg⟩ := N58_1Fin.between_at (ξ := ξ) t.2 hw (hM.flowP hA.cont t) (hM.flowQ hA.cont t)
    (fun r _ => hM.low _) (fun r _ => hM.high _) (by simpa using h1) (by simpa using h2)
  refine ⟨θ 0, N58_1Fin.free_of_line hA hε hd hg, ?_⟩
  rw [← hθ]
  exact (N20_1J.inv_circle hw.continuousOn hd hε.1 hε.2 hg).2

/-- **The sign from the landing angle.** -/
theorem sign_of (hA : AllGen W) (hM : Marks2 W P Q) {t τ p : ℝ≥0} {θ : ℝ} (hPQ : P t < Q t) (hpt : p ≤ t)
    (htip : radialTip W p = radialTip W (t + τ)) (hL : radialCoverTip (shiftW W t) τ = θ) :
    (Q t < θ → θ < W t + 2 * π → radialCoverTip W (t + τ) = radialCoverTip W p + 2 * π) ∧
      (θ < P t - 2 * π → W t - 2 * π < θ → radialCoverTip W (t + τ) = radialCoverTip W p - 2 * π) := by
  have hpi := Real.pi_pos
  have hs := radialCoverInv_spec hA.cont (hA.gen0 t)
  have hLT : radialCoverTip W (t + τ) = radialCoverInv W t θ := by
    rw [← hL]
    unfold radialCoverTip
    rw [radialCoverInv_add hA.cont (hA.gen0 t) (hA.gen t τ) (hA.gen0 _) (by simp)]
    rfl
  have h1 : radialTip W p = radialInv W t (cis θ) := by
    rw [htip, ← exp_path hA, hLT, exp_inv hA]
  obtain ⟨α, hα, hξ⟩ := line_free hA hM (t := t) (ξ := (P t + Q t) / 2) (by linarith) (by linarith)
  have hlow := hM.low t
  have hhigh := hM.high t
  have hturn : ∀ n : ℤ, radialCoverInv W t ((W t + 2 * π * n : ℝ) : ℂ) = radialCoverTip W t + 2 * π * n := fun n => by
    have := hs.2.2.2.2.2.2 (W t : ℂ) n
    push_cast; exact this
  have htt : ∀ n : ℤ, radialTip W t = radialInv W t (cis (W t + 2 * π * n)) := fun n => by
    unfold radialTip
    congr 1
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩
  refine ⟨fun h2 h3 => ?_, fun h2 h3 => ?_⟩
  · have h4 := turn hA (c := θ) (e := W t + 2 * π * (1 : ℤ)) (by push_cast; linarith) hα hξ (fun y hy => by
      have h5 := hy.2
      push_cast at h5
      exact cis_ne_of 0 (by push_cast; linarith [hy.1]) (by push_cast; linarith)) le_rfl hpt ⟨by push_cast; linarith, le_rfl⟩
      ⟨le_rfl, by push_cast; linarith⟩ (htt 1) h1
    rw [hturn, ← hLT] at h4
    push_cast at h4
    linear_combination -h4
  · have h4 := turn hA (c := W t + 2 * π * (-1 : ℤ)) (e := θ) (by push_cast; linarith) hα hξ (fun y hy => by
      have h5 := hy.1
      push_cast at h5
      exact cis_ne_of (-2) (by push_cast; linarith) (by push_cast; linarith [hy.2])) le_rfl hpt ⟨le_rfl, by push_cast; linarith⟩
      ⟨by push_cast; linarith, le_rfl⟩ (htt (-1)) h1
    rw [hturn, ← hLT] at h4
    push_cast at h4
    linear_combination -h4

end Path

variable {a : CircleWord} {r : Radial}

/-- **The landing after a late cut**, with its side. -/
theorem late (hl : a.data ≠ []) (hoff : ∀ i, a.offset i = 0) (hmon : ∀ t, Monotone fun i => r.gap a i t) (hR : Run a r)
    (hC : N58_1Fin.Clear a r) {q : ℚ} (hN : Near a r (q : ℝ).toNNReal) : let t := (q : ℝ).toNNReal
    ((∀ i, r.gap a i (r.firstFull a) = 0) → ∃ θ : ℝ, radialCoverTip (shiftW r.W t) (r.firstFull a - t) = θ ∧
      r.V (a.data.length - 1) t < θ ∧ θ < r.W t + 2 * π) ∧
    ((∀ i, r.gap a i (r.firstFull a) = fullTurn) → ∃ θ : ℝ, radialCoverTip (shiftW r.W t) (r.firstFull a - t) = θ ∧
      θ < r.V 0 t - 2 * π ∧ r.W t - 2 * π < θ) := by
  intro t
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
  have hTcoe : (T : ℝ) - t = τ := by rw [← hτT, NNReal.coe_add]; ring
  have htm : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, NNReal.coe_le_coe.2 htT.le⟩
  have hflow : ∀ M : Angle, Flow (fun r' => r.W r'.toNNReal) (fun r' => M r'.toNNReal) T →
      Flow (fun x => shiftW r.W t x.toNNReal) (fun x => M (t + x.toNNReal)) τ := fun M h => by
    rw [← hTcoe]
    exact flow_shift h htm (fun x hx => by rw [RadSew.toNNReal_add hx.1]; rfl) (fun x hx => by rw [RadSew.toNNReal_add hx.1])
  let i0 : a.Idx := ⟨0, hn0⟩
  let jl : a.Idx := ⟨a.data.length - 1, Nat.sub_lt hn0 one_pos⟩
  have hext : ∀ t k, r.gap a i0 t ≤ r.gap a k t ∧ r.gap a k t ≤ r.gap a jl t := fun t k => by
    simp only [hg]; exact ⟨by linarith [(hb t k).1], by linarith [(hb t k).2]⟩
  have hCl := hC i0 jl hext q n (by rw [hg, hg]; linarith)
  have hgi := hgap i0
  have hgj := hgap jl
  rw [hg] at hgi hgj
  have hbefore : ∀ x ∈ Ico (0 : ℝ) τ, t + x.toNNReal < T := fun x hx => by
    rw [← hτT]
    exact add_lt_add_right ((Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2) t
  refine ⟨fun hful => ?_, fun hful => ?_⟩
  · have hf : r.V (a.data.length - 1) T = r.W T := by have := hful jl; rw [hg] at this; linarith
    have hs : ∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, r.gap a i (t + v) ≤ 3 * π / 4 := by
      rcases hside with hs | hs
      · exact hs
      · have := hs τ hτn jl; rw [hτT, hful jl] at this; linarith
    obtain ⟨g, ψ, hg1, hψ1, hψ2, htip, hfree, -⟩ := right_side hA₁ hτ hτ1 (hflow _ (hM.flowQ hR.gen.cont T))
      (by show r.V _ (t + (τ : ℝ).toNNReal) = _; rw [Real.toNNReal_coe, hτT, eτ, hf])
      (fun x hx => by
        have h1 := apart hR hoff hM hb (hbefore x hx)
        have h2 := hM.low (t + x.toNNReal)
        show 0 < r.V _ (t + x.toNNReal) - r.W (t + x.toNNReal)
        linarith)
      (fun x hx => by
        have := hs x.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hτn) jl
        rwa [hg] at this) hosc₁
      (by
        have := (hCl.1 ⟨by rw [hg]; exact hgj.1, by have := hs 0 zero_le jl; rwa [add_zero] at this⟩) hosc τ hτn
        rw [Real.toNNReal_zero, add_zero]; exact this)
    simp only [Real.toNNReal_zero, add_zero] at hψ1
    refine ⟨_, land hA₁ htip hfree fun y hy => ?_, ?_, ?_⟩
    · rw [e0] at hψ1 hy ⊢
      have hψ0 : 0 < ψ := by linarith [hgj.1]
      rw [uIcc_of_le (by linarith)] at hy
      exact cis_ne_of (-1) (by push_cast; linarith [hy.1, hg1.2]) (by push_cast; linarith [hy.2])
    · rw [e0] at hψ1 ⊢; linarith
    · rw [e0]; linarith [hg1.2]
  · have hf : r.V 0 T = r.W T + 2 * π := by have := hful i0; rw [hg] at this; unfold fullTurn at this; linarith
    have hs : ∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, 5 * π / 4 ≤ r.gap a i (t + v) := by
      rcases hside with hs | hs
      · have := hs τ hτn i0; rw [hτT, hful i0] at this; unfold fullTurn at this; linarith
      · exact hs
    obtain ⟨g, ψ, hg1, hψ1, hψ2, htip, hfree, -⟩ := left_side hA₁ hτ hτ1 (hflow _ (hM.flowP hR.gen.cont T))
      (by show r.V _ (t + (τ : ℝ).toNNReal) = _; rw [Real.toNNReal_coe, hτT, eτ, hf])
      (fun x hx => by
        have h1 := apart hR hoff hM hb (hbefore x hx)
        have h2 := hM.high (t + x.toNNReal)
        show r.V _ (t + x.toNNReal) - r.W (t + x.toNNReal) < _
        linarith)
      (fun x hx => by
        have := hs x.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hτn) i0
        rwa [hg] at this) hosc₁
      (by
        have := (hCl.2 ⟨by rw [hg]; exact hgi.2, by have := hs 0 zero_le i0; rwa [add_zero] at this⟩) hosc τ hτn
        rw [Real.toNNReal_zero, add_zero]; exact this)
    simp only [Real.toNNReal_zero, add_zero] at hψ1
    have htip' : radialTip (shiftW r.W t) τ = cis (shiftW r.W t 0 + ψ - 2 * π) := by
      rw [htip]
      have := N61_2Fin.cis_two_pi (shiftW r.W t 0 + ψ - 2 * π)
      rw [← this]; unfold fullTurn; congr 1; ring
    have hψ3 : ψ < 2 * π := by rw [e0] at hψ1; have := hgi.2; unfold fullTurn at this; linarith
    refine ⟨_, land hA₁ htip' hfree fun y hy => ?_, ?_, ?_⟩
    · rw [uIcc_of_ge (by linarith)] at hy
      exact cis_ne_of (-1) (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2, hg1.1])
    · rw [e0] at hψ1 ⊢; linarith
    · rw [e0]; linarith [hg1.1]

/-- **The sign of the last turn.** -/
theorem signStep : SignStep := by
  intro a r hl hoff hmon hR hC p hp hpT
  obtain ⟨hM, hb⟩ := ends hl hoff hmon hR
  obtain ⟨s, hs, hs1, hs2⟩ := tendStep _ _ hR
  obtain ⟨q, hq1, hq2, hq3⟩ := hs2 _ (max_lt hs hp)
  have hN := hs1 _ ((le_max_left _ _).trans_lt hq1) hq2 hq3
  have hτT : (q : ℝ).toNNReal + (r.firstFull a - (q : ℝ).toNNReal) = r.firstFull a := add_tsub_cancel_of_le hq2.le
  obtain ⟨h1, h2⟩ := late hl hoff hmon hR hC hN
  have hPQ := apart hR hoff hM hb hq2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨θ, h3, h4, h5⟩ := h1 h
    have := (sign_of hR.gen hM hPQ ((le_max_right _ _).trans hq1.le) (p := p) (by rw [hτT]; exact hpT) h3).1 h4 h5
    rwa [hτT] at this
  · obtain ⟨θ, h3, h4, h5⟩ := h2 h
    have := (sign_of hR.gen hM hPQ ((le_max_right _ _).trans hq1.le) (p := p) (by rw [hτT]; exact hpT) h3).2 h4 h5
    rwa [hτT] at this

end IGBlueprint.Lib.N64_1Fin
