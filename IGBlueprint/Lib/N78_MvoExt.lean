import IGBlueprint.Lib.N13_1FinRevExt
import IGBlueprint.Lib.N29_5FinUnif
import InteractingSLE.WangWu.ReverseContactBdry

/-!
# Node 78.1, `TipStep`: the two banks of a slit, with times

`banks`: the hull of the driver `W` at the time `r` is the simple arc `γ (0, 1]`. The extension `F` of the inverse map has two real functions `l` (increasing,
negative) and `m` (decreasing, positive) of the arc parameter with `F (l u) = F (m u) = γ u`, which meet at the tip `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open QuantumZipper (Hbar fwdHull fwdMapInv revMap revHull)

namespace IGBlueprint.Lib.N78_Mvo

local notation "QH" => QuantumZipper.H

/-- The inverse of a continuous injective function on an interval onto times. -/
theorem read_back {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ContinuousOn f (Icc 0 c)) (hfi : InjOn f (Icc 0 c)) (h0 : f 0 = γ 1) (h1 : f c = γ 0) (hm : ∀ y ∈ Icc 0 c, f y ∈ γ '' Icc 0 1) :
    ∃ m : ℝ → ℝ, (∀ u ∈ Icc (0 : ℝ) 1, m u ∈ Icc 0 c ∧ f (m u) = γ u) ∧ ContinuousOn m (Icc 0 1) ∧ StrictAntiOn m (Icc 0 1) ∧ m 1 = 0 ∧ m 0 = c := by
  have hγ0 : γ 0 ∈ f '' Icc 0 c := ⟨c, ⟨hc.le, le_rfl⟩, h1⟩
  have hγ1 : γ 1 ∈ f '' Icc 0 c := ⟨0, ⟨le_rfl, hc.le⟩, h0⟩
  -- the points of `f` fill the arc
  let T : ℝ → ℝ := fun y => Function.invFunOn γ (Icc 0 1) (f y)
  have hT : ∀ y ∈ Icc 0 c, T y ∈ Icc (0 : ℝ) 1 ∧ γ (T y) = f y := fun y hy => ⟨Function.invFunOn_mem (hm y hy), Function.invFunOn_eq (hm y hy)⟩
  have hTc : ContinuousOn T (Icc 0 c) := (N29_5Fin.continuousOn_invFunOn isCompact_Icc hγ hi).comp hf hm
  have t0 : T 0 = 1 := hi (hT 0 ⟨le_rfl, hc.le⟩).1 (by simp) (by rw [(hT 0 ⟨le_rfl, hc.le⟩).2, h0])
  have t1 : T c = 0 := hi (hT c ⟨hc.le, le_rfl⟩).1 (by simp) (by rw [(hT c ⟨hc.le, le_rfl⟩).2, h1])
  have hsurj : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ f '' Icc 0 c := fun u hu => by
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc' hc.le hTc (show u ∈ Icc (T c) (T 0) by rwa [t0, t1])
    exact ⟨y, hy, by rw [← (hT y hy).2, he]⟩
  let m : ℝ → ℝ := fun u => Function.invFunOn f (Icc 0 c) (γ u)
  have hM : ∀ u ∈ Icc (0 : ℝ) 1, m u ∈ Icc 0 c ∧ f (m u) = γ u := fun u hu => ⟨Function.invFunOn_mem (hsurj u hu), Function.invFunOn_eq (hsurj u hu)⟩
  have hMc : ContinuousOn m (Icc 0 1) := (N29_5Fin.continuousOn_invFunOn isCompact_Icc hf hfi).comp hγ hsurj
  have hMi : InjOn m (Icc 0 1) := fun u hu v hv e => hi hu hv (by rw [← (hM u hu).2, ← (hM v hv).2, e])
  have m1 : m 1 = 0 := hfi (hM 1 (by simp)).1 ⟨le_rfl, hc.le⟩ (by rw [(hM 1 (by simp)).2, h0])
  have m0 : m 0 = c := hfi (hM 0 (by simp)).1 ⟨hc.le, le_rfl⟩ (by rw [(hM 0 (by simp)).2, h1])
  exact ⟨m, hM, hMc, hMc.strictAntiOn_of_injOn_Icc zero_le_one (by rw [m0, m1]; exact hc.le) hMi, m1, m0⟩

/-- **The two banks of a slit.** -/
theorem banks {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {r : ℝ} (hr : 0 < r) {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (h0 : γ 0 = 0) (hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ QH) (hK : fwdHull W r = γ '' Ioc 0 1) :
    ∃ (F : ℂ → ℂ) (l m : ℝ → ℝ), ContinuousOn F Hbar ∧ EqOn F (fwdMapInv W r) QH ∧ ContinuousOn l (Icc 0 1) ∧ ContinuousOn m (Icc 0 1) ∧
      StrictMonoOn l (Icc 0 1) ∧ StrictAntiOn m (Icc 0 1) ∧ l 1 = 0 ∧ m 1 = 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1, F (l u) = γ u ∧ F (m u) = γ u := by
  have hV := QuantumZipper.ArcDriver.continuous_trev hW r
  have hV0 := QuantumZipper.ArcDriver.trev_zero W r
  have hK' : revHull (QuantumZipper.ArcDriver.trev W r) r = γ '' Ioc 0 1 := by rw [QuantumZipper.ArcDriver.revHull_trev hW hW0 hr]; exact hK
  have hγ0 : (γ 0).im = 0 := by rw [h0]; rfl
  obtain ⟨F, hF⟩ := QuantumZipper.CaraR.extExists _ hV hV0 r hr γ hc hi hγ0 hH hK'
  have htip := QuantumZipper.CaraR.revExt_zero_eq_tip QuantumZipper.CaraR.extExists hV hV0 hr hc hi hγ0 hH hK' hF
  obtain ⟨a, b, -, -, hS⟩ := QuantumZipper.CaraR.swallowedSet_eq_Icc hV hV0 hr.le
  obtain ⟨ha0, hb0, ha, hb⟩ := QuantumZipper.CaraR.revExt_ends QuantumZipper.CaraR.extExists hV hV0 hr hc hi hγ0 hH hK' hF htip hS
  obtain ⟨hleft, hright, htop, hbot⟩ := QuantumZipper.CaraR.revExt_real_outside hV hV0 hr hF hS
  obtain ⟨hmid, hL, hR, -⟩ := QuantumZipper.CaraR.revExt_structure_S hc hi hH hF h0 htip ha0 hb0 ha hb hleft hright htop hbot
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ Hbar := fun x => by show 0 ≤ (x : ℂ).im; simp
  have hin : ∀ x ∈ Icc a b, F x ∈ γ '' Icc 0 1 := fun x hx => by
    rcases hx.1.eq_or_lt with h | h
    · exact ⟨0, by simp, by rw [h0, ← h, ha]⟩
    rcases hx.2.eq_or_lt with h' | h'
    · exact ⟨0, by simp, by rw [h0, h', hb]⟩
    exact image_mono Ioc_subset_Icc_self (hmid x ⟨h, h'⟩)
  have hFr : Continuous fun x : ℝ => F x := hF.cont.comp_continuous (by fun_prop) hreal
  obtain ⟨m, m1, m2, m3, m4, -⟩ := read_back hc hi hb0 (f := fun x => F x) hFr.continuousOn hR (by simp [htip]) (by rw [h0]; exact hb)
    fun y hy => hin y ⟨ha0.le.trans hy.1, hy.2⟩
  obtain ⟨l, l1, l2, l3, l4, -⟩ := read_back hc hi (c := -a) (neg_pos.2 ha0) (f := fun x => F ((-x : ℝ) : ℂ)) (hFr.comp continuous_neg).continuousOn
    (fun x hx y hy h => neg_injective (hL (show -x ∈ Icc a 0 from ⟨by linarith [hx.2], by linarith [hx.1]⟩) (show -y ∈ Icc a 0 from ⟨by linarith [hy.2], by linarith [hy.1]⟩) h))
    (by simp [htip]) (by rw [h0, neg_neg]; exact ha) fun y hy => hin (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine ⟨F, fun u => -l u, m, hF.cont, fun z hz => ?_, l2.neg, m2, l3.neg, m3, by show -l 1 = 0; rw [l4, neg_zero], m4, fun u hu => ⟨(l1 u hu).2, (m1 u hu).2⟩⟩
  rw [hF.eqOn hz, QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev W hW hW0 hr.le hz]
  rfl

/-- The complement of a simple arc is connected. -/
theorem slit_conn {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (h0 : γ 0 = 0) (hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ QH) :
    IsPreconnected (QH \ γ '' Ioc 0 1) := by
  obtain ⟨W, hW, hW0, σ, hσ0, hσm, -, hσ, -⟩ :=
    InteractingSLE.WangWu.exists_trace_of_simple one_pos hc hi h0 hH (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hT : 0 ≤ σ 1 := by
    rw [← hσ0]; exact (hσm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos).le
  rw [← hσ 1 (right_mem_Icc.2 zero_le_one), ← QuantumZipper.RS.image_fwdMapInv_H hW hW0 hT]
  exact (convex_halfSpace_im_gt 0).isPreconnected.image _ (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hT).continuousOn

end IGBlueprint.Lib.N78_Mvo
