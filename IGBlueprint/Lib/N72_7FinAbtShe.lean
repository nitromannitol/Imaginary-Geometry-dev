import IGBlueprint.Lib.N72_3FinRnn
import IGBlueprint.Lib.N72_3FinSgn

/-!
# Node 72.7, `AbvTurn`: the sheet of the landing, for late cuts

`sheet_near`: for all times `v` shortly before a full fusion the tip at the fusion lands on the boundary of the domain at `v`, beyond all marks and before the next copy of the
tip. (ADAPTED COPY of `N72_3Fin.late_weak`, without the condition that `v` is a clear rational time.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_3Fin
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N61_2Fin (ends apart flow_shift)
open IGBlueprint.Lib.N64_1Fin (land)
open IGBlueprint.Lib.N72_3Fin (right_weak all_offset Good T markedWord)
open IGBlueprint.Lib.RadSew (shiftW)

variable {a : CircleWord} {r : Radial}

theorem late_all (hl : a.data ≠ []) (hoff : ∀ i, a.offset i = 0) (hmon : ∀ t, Monotone fun i => r.gap a i t) (hR : Run a r)
    (hful : ∀ i, r.gap a i (r.firstFull a) = 0) {t : ℝ≥0} (htT : t < r.firstFull a) {δ : ℝ} (hδ : δ ≤ 1 / 6) (hTn : (r.firstFull a : ℝ) - t < δ)
    (hW : ∀ v, dist v (r.firstFull a) < δ → |r.W v - r.W (r.firstFull a)| < π / 32)
    (hs : ∀ v, dist v (r.firstFull a) < δ → ∀ k, r.gap a k v ≤ 3 * π / 4) :
    ∃ θ : ℝ, radialCoverTip (shiftW r.W t) (r.firstFull a - t) = θ ∧ r.V (a.data.length - 1) t ≤ θ ∧ θ < r.W t + 2 * π := by
  obtain ⟨hM, hb⟩ := ends hl hoff hmon hR
  have hpi := Real.pi_gt_three
  have hn0 : 0 < a.data.length := List.length_pos_iff.2 hl
  set T := r.firstFull a with hTdef
  have hg : ∀ (k : a.Idx) t, r.gap a k t = r.V k.val t - r.W t := fun k t => by unfold Radial.gap; rw [hoff, add_zero]
  have hA₁ : AllGen (shiftW r.W t) := N28_1Fin.allGen_shift hR.gen t
  set τ := T - t with hτdef
  have hτ : 0 < τ := tsub_pos_of_lt htT
  have hτT : t + τ = T := add_tsub_cancel_of_le htT.le
  have hTcoe : (T : ℝ) - t = τ := by rw [← hτT, NNReal.coe_add]; ring
  have hτ1 : (τ : ℝ) ≤ 1 / 6 := by rw [← hTcoe]; linarith
  have hd : ∀ v ≤ τ, dist (t + v) T < δ := fun v hv => by
    have a1 := NNReal.coe_le_coe.2 hv
    have a2 := v.2
    rw [NNReal.dist_eq, NNReal.coe_add, abs_lt]; constructor <;> linarith
  have e0 : shiftW r.W t 0 = r.W t := by unfold shiftW; rw [add_zero]
  have eτ : shiftW r.W t τ = r.W T := by unfold shiftW; rw [hτT]
  have hosc₁ : ∀ v ≤ τ, |shiftW r.W t v - shiftW r.W t 0| ≤ π / 16 := fun v hv => by
    rw [e0]; show |r.W (t + v) - r.W t| ≤ π / 16
    have a1 := abs_lt.1 (hW _ (hd v hv))
    have a2 := abs_lt.1 (hW _ (hd 0 zero_le))
    rw [add_zero] at a2
    rw [abs_le]; constructor <;> linarith
  have htm : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, NNReal.coe_le_coe.2 htT.le⟩
  have hflow : ∀ M : Angle, Flow (fun r' => r.W r'.toNNReal) (fun r' => M r'.toNNReal) T →
      Flow (fun x => shiftW r.W t x.toNNReal) (fun x => M (t + x.toNNReal)) τ := fun M h => by
    rw [← hTcoe]
    exact flow_shift h htm (fun x hx => by rw [RadSew.toNNReal_add hx.1]; rfl) (fun x hx => by rw [RadSew.toNNReal_add hx.1])
  let jl : a.Idx := ⟨a.data.length - 1, Nat.sub_lt hn0 one_pos⟩
  have hpos : ∀ v, v < T → 0 < r.V (a.data.length - 1) v - r.W v := fun v hv => by
    have h1 := apart hR hoff hM hb hv
    have h2 := hM.low v
    linarith
  have hgj := hpos t htT
  have hbefore : ∀ x ∈ Ico (0 : ℝ) τ, t + x.toNNReal < T := fun x hx => by
    rw [← hτT]
    exact add_lt_add_right ((Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2) t
  have hf : r.V (a.data.length - 1) T = r.W T := by have := hful jl; rw [hg] at this; linarith
  obtain ⟨g, ψ, hg1, hψ1, hψ2, htip, hfree⟩ := right_weak hA₁ hτ hτ1 (hflow _ (hM.flowQ hR.gen.cont T))
    (by show r.V _ (t + (τ : ℝ).toNNReal) = _; rw [Real.toNNReal_coe, hτT, eτ, hf])
    (fun x hx => hpos _ (hbefore x hx))
    (fun x hx => by
      have := hs _ (hd x.toNNReal (Real.toNNReal_le_iff_le_coe.2 hx.2)) jl
      rwa [hg] at this) hosc₁
  simp only [Real.toNNReal_zero, add_zero] at hψ1
  refine ⟨_, land hA₁ htip hfree fun y hy => ?_, ?_, ?_⟩
  · rw [e0] at hψ1 hy ⊢
    have hψ0 : 0 < ψ := by linarith
    rw [uIcc_of_le (by linarith)] at hy
    exact N64_1Fin.cis_ne_of (-1) (by push_cast; linarith [hy.1, hg1.2]) (by push_cast; linarith [hy.2])
  · rw [e0] at hψ1 ⊢; linarith
  · rw [e0]; linarith [hg1.2]

/-- **The sheet of the landing.** -/
theorem sheet_near {p : ConeProfile} (h : Good p r) : ∃ v₀ < T p r, ∀ v : ℝ≥0, v₀ < v → v < T p r →
    ∃ θ : ℝ, radialCoverTip (shiftW r.W v) (T p r - v) = θ ∧ (∀ i : (markedWord p).Idx, r.V i v ≤ θ) ∧ θ < r.W v + 2 * π := by
  have hl : (markedWord p).data ≠ [] := by unfold markedWord; simp
  have hful : ∀ i, r.gap (markedWord p) i (r.firstFull (markedWord p)) = 0 := by rw [h.first]; exact h.full
  obtain ⟨-, hb⟩ := ends hl all_offset h.mono h.run
  have hT0 : 0 < T p r := h.sound.pos
  have hpi := Real.pi_pos
  rw [← h.first] at hT0 ⊢
  set τ := r.firstFull (markedWord p) with hτ
  have h1 : ∀ᶠ t in 𝓝 τ, |r.W t - r.W τ| < π / 32 := by
    have := h.run.gen.cont.continuousAt (x := τ) (Metric.ball_mem_nhds (r.W τ) (show 0 < π / 32 by positivity))
    filter_upwards [this] with t ht
    rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at ht
  have h2 : ∀ᶠ t in 𝓝 τ, ∀ k, r.gap (markedWord p) k t ≤ 3 * π / 4 := eventually_all.2 fun k => by
    have : Tendsto (r.gap (markedWord p) k) (𝓝 τ) (𝓝 0) := by have := (h.run.cont k).tendsto τ; rwa [hful k] at this
    exact (this.eventually (Iio_mem_nhds (show 0 < 3 * π / 4 by positivity))).mono fun t ht => ht.le
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  set ε : ℝ := min δ (1 / 6) with hε
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  refine ⟨τ - ε.toNNReal, tsub_lt_self hT0 (Real.toNNReal_pos.2 hε0), fun v h4 h5 => ?_⟩
  have h6 : (τ : ℝ) - v < ε := by
    by_contra! hle
    refine h4.not_ge (le_tsub_of_add_le_right ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hε0.le]; linarith
  obtain ⟨θ, a1, a2, a3⟩ := late_all hl all_offset h.mono h.run hful h5 (min_le_right _ _) h6
    (fun v hv => (h3 (hv.trans_le (min_le_left _ _))).1) (fun v hv => (h3 (hv.trans_le (min_le_left _ _))).2)
  exact ⟨θ, a1, fun i => (hb v i).2.trans a2, a3⟩

end IGBlueprint.Lib.N72_7Fin.Abt
