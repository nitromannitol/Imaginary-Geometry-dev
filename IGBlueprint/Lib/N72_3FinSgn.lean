import IGBlueprint.Lib.N64_1FinSgn

/-!
# Node 72.3: the sign of the last turn, also at the critical weight

`signRight`: when all gaps go to `0`, the logarithm of the tip gains `2π i` between the earlier visit of the last tip and the full fusion.
64.1 has this under the condition that the outermost mark is missed (`Clear`). At `c = K/2-4` the path can come to that mark, so the condition is
removed here: `right_weak`, `sign_weak`, `late_weak` are ADAPTED COPIES of parts of `N61_2Fin.right_side`, `N64_1Fin.sign_of`, `N64_1Fin.late` with `≤` for `<`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_3Fin
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec radialCoverInv_add)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N58_1Fin (free_of_line)
open IGBlueprint.Lib.N61_2Fin (Near ends apart flow_shift right_side mid_line tendStep)
open IGBlueprint.Lib.N64_1Fin (line_free exp_path exp_inv turn land)
open IGBlueprint.Lib.RadSew (shiftW)

section Path
variable {W P Q : Angle}

theorem right_weak (hA : AllGen W) {τ : ℝ≥0} {m : ℝ → ℝ} (hτ : 0 < τ) (hτ1 : (τ : ℝ) ≤ 1 / 6) (hm : Flow (fun r => W r.toNNReal) m τ)
    (hT : m τ = W τ) (hpos : ∀ r ∈ Ico (0 : ℝ) τ, 0 < m r - W r.toNNReal) (hle : ∀ r ∈ Icc (0 : ℝ) τ, m r - W r.toNNReal ≤ 3 * π / 4)
    (hosc : ∀ v ≤ τ, |W v - W 0| ≤ π / 16) :
    ∃ g ψ, g ∈ Ioo (3 * π / 4) (5 * π / 4) ∧ m 0 - W 0 ≤ ψ ∧ ψ < g ∧ radialTip W τ = cis (W 0 + ψ) ∧ Free W τ (W 0 + g) := by
  by_cases hmiss : radialTip W τ = cis (m 0)
  · have hpi := Real.pi_gt_three
    have hw : Continuous fun r : ℝ => W r.toNNReal := hA.cont.comp continuous_real_toNNReal
    obtain ⟨θ, -, hθd, hθg, hθ0⟩ := mid_line τ.coe_nonneg hτ1 hw fun r hr => by
      have := hosc r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)
      simpa using this
    simp only [Real.toNNReal_zero] at hθ0
    have hf : Free W τ (θ 0) := free_of_line hA (ε := π / 2) ⟨by linarith, by linarith⟩ hθd fun r hr =>
      ⟨(hθg r hr).1, by linarith [(hθg r hr).2]⟩
    have h0 := hle 0 ⟨le_rfl, τ.coe_nonneg⟩
    rw [Real.toNNReal_zero] at h0
    exact ⟨θ 0 - W 0, m 0 - W 0, hθ0, le_rfl, h0.trans_lt hθ0.1, by rw [add_sub_cancel]; exact hmiss, by rwa [add_sub_cancel]⟩
  · obtain ⟨g, ψ, h1, h2, h3, h4, h5, -⟩ := right_side hA hτ hτ1 hm hT hpos hle hosc hmiss
    exact ⟨g, ψ, h1, h2.le, h3, h4, h5⟩

theorem sign_weak (hA : AllGen W) (hM : Marks2 W P Q) {t τ p : ℝ≥0} {θ : ℝ} (hPQ : P t < Q t) (hpt : p ≤ t)
    (htip : radialTip W p = radialTip W (t + τ)) (hL : radialCoverTip (shiftW W t) τ = θ) (h2 : Q t ≤ θ) (h3 : θ < W t + 2 * π) :
    radialCoverTip W (t + τ) = radialCoverTip W p + 2 * π := by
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
  have hturn : radialCoverInv W t ((W t + 2 * π * (1 : ℤ) : ℝ) : ℂ) = radialCoverTip W t + 2 * π * (1 : ℤ) := by
    have := hs.2.2.2.2.2.2 (W t : ℂ) 1
    push_cast at this ⊢; exact this
  have htt : radialTip W t = radialInv W t (cis (W t + 2 * π * (1 : ℤ))) := by
    unfold radialTip
    congr 1
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have h4 := turn hA (c := θ) (e := W t + 2 * π * (1 : ℤ)) (by push_cast; linarith) hα hξ (fun y hy => by
    have h5 := hy.2
    push_cast at h5
    exact N64_1Fin.cis_ne_of 0 (by push_cast; linarith [hy.1]) (by push_cast; linarith)) le_rfl hpt ⟨by push_cast; linarith, le_rfl⟩
    ⟨le_rfl, by push_cast; linarith⟩ htt h1
  rw [hturn, ← hLT] at h4
  push_cast at h4
  linear_combination -h4

end Path

variable {a : CircleWord} {r : Radial}

theorem late_weak (hl : a.data ≠ []) (hoff : ∀ i, a.offset i = 0) (hmon : ∀ t, Monotone fun i => r.gap a i t) (hR : Run a r)
    {q : ℚ} (hN : Near a r (q : ℝ).toNNReal) (hful : ∀ i, r.gap a i (r.firstFull a) = 0) : let t := (q : ℝ).toNNReal
    ∃ θ : ℝ, radialCoverTip (shiftW r.W t) (r.firstFull a - t) = θ ∧ r.V (a.data.length - 1) t ≤ θ ∧ θ < r.W t + 2 * π := by
  intro t
  obtain ⟨ht0, htT, hgap, n, hTn, hosc, hside⟩ := hN
  obtain ⟨hM, hb⟩ := ends hl hoff hmon hR
  have hpi := Real.pi_gt_three
  have hn0 : 0 < a.data.length := List.length_pos_iff.2 hl
  set T := r.firstFull a with hTdef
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
  let jl : a.Idx := ⟨a.data.length - 1, Nat.sub_lt hn0 one_pos⟩
  have hgj := hgap jl
  rw [hg] at hgj
  have hbefore : ∀ x ∈ Ico (0 : ℝ) τ, t + x.toNNReal < T := fun x hx => by
    rw [← hτT]
    exact add_lt_add_right ((Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2) t
  have hf : r.V (a.data.length - 1) T = r.W T := by have := hful jl; rw [hg] at this; linarith
  have hs : ∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, r.gap a i (t + v) ≤ 3 * π / 4 := by
    rcases hside with hs | hs
    · exact hs
    · have := hs τ hτn jl; rw [hτT, hful jl] at this; linarith
  obtain ⟨g, ψ, hg1, hψ1, hψ2, htip, hfree⟩ := right_weak hA₁ hτ hτ1 (hflow _ (hM.flowQ hR.gen.cont T))
    (by show r.V _ (t + (τ : ℝ).toNNReal) = _; rw [Real.toNNReal_coe, hτT, eτ, hf])
    (fun x hx => by
      have h1 := apart hR hoff hM hb (hbefore x hx)
      have h2 := hM.low (t + x.toNNReal)
      show 0 < r.V _ (t + x.toNNReal) - r.W (t + x.toNNReal)
      linarith)
    (fun x hx => by
      have := hs x.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hτn) jl
      rwa [hg] at this) hosc₁
  simp only [Real.toNNReal_zero, add_zero] at hψ1
  refine ⟨_, land hA₁ htip hfree fun y hy => ?_, ?_, ?_⟩
  · rw [e0] at hψ1 hy ⊢
    have hψ0 : 0 < ψ := by linarith [hgj.1]
    rw [uIcc_of_le (by linarith)] at hy
    exact N64_1Fin.cis_ne_of (-1) (by push_cast; linarith [hy.1, hg1.2]) (by push_cast; linarith [hy.2])
  · rw [e0] at hψ1 ⊢; linarith
  · rw [e0]; linarith [hg1.2]

/-- **The sign of the last turn, when all gaps go to `0`.** -/
theorem signRight (hl : a.data ≠ []) (hoff : ∀ i, a.offset i = 0) (hmon : ∀ t, Monotone fun i => r.gap a i t) (hR : Run a r)
    (hful : ∀ i, r.gap a i (r.firstFull a) = 0) {p : ℝ≥0} (hp : p < r.firstFull a) (hpT : r.tip p = r.tip (r.firstFull a)) :
    radialCoverTip r.W (r.firstFull a) = radialCoverTip r.W p + 2 * π := by
  obtain ⟨hM, hb⟩ := ends hl hoff hmon hR
  obtain ⟨s, hs, hs1, hs2⟩ := tendStep _ _ hR
  obtain ⟨q, hq1, hq2, hq3⟩ := hs2 _ (max_lt hs hp)
  have hN := hs1 _ ((le_max_left _ _).trans_lt hq1) hq2 hq3
  have hτT : (q : ℝ).toNNReal + (r.firstFull a - (q : ℝ).toNNReal) = r.firstFull a := add_tsub_cancel_of_le hq2.le
  obtain ⟨θ, h3, h4, h5⟩ := late_weak hl hoff hmon hR hN hful
  have := sign_weak hR.gen hM (apart hR hoff hM hb hq2) ((le_max_right _ _).trans hq1.le) (p := p) (by rw [hτT]; exact hpT) h3 h4 h5
  rwa [hτT] at this

end IGBlueprint.Lib.N72_3Fin
