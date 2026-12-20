import IGBlueprint.Lib.N6_4FieldRef
import IGBlueprint.Lib.N5_4CorridorField

/-! Node 6.4, field comparison near the chord end. The original mean read
through the inverse Möbius chart, corrected by its argument, agrees with the
mean of the reference word at every real point before the image of the last
far mark: the difference is harmonic and bounded, tends to zero off the
finite set of marks and the end point, and the remaining points are
removable. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib.N2_2Integrand

theorem tendsto_mobR {j : ℝ} (hj : j ≠ 0) {s : ℝ} (hs : j + s ≠ 0) :
    Tendsto (mobR j) (𝓝[QuantumZipper.H] (s : ℂ)) (𝓝[QuantumZipper.H] ((mobRr j s : ℝ) : ℂ)) := by
  have hne : (j : ℂ) + s ≠ 0 := by exact_mod_cast hs
  refine tendsto_nhdsWithin_iff.2 ⟨?_,eventually_nhdsWithin_of_forall fun z hz => ?_⟩
  · rw [← mobR_ofReal]
    exact (hasDerivAt_mobR hne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · exact mobR_mem_QH hj hz

theorem abs_mobArg_le {j : ℝ} (z : ℂ) : |mobArg j z| ≤ 4 * π := by
  unfold mobArg
  have h := Complex.abs_arg_le_pi ((j : ℂ) + z)
  rw [abs_le] at h ⊢
  constructor <;> linarith [Real.pi_pos]

/-- **The reference mean matches the original one through the inverse chart.** -/
theorem tendsto_ref_v {k j c : ℝ} (hk : 0 < k) (hj : j < 0) (hcj : c < j) {v : Word}
    (hv : v.ordered) (hc : ∀ m ∈ v.left, c < m.1) {t : ℝ} (ht : t < mobSr j c) :
    Tendsto (fun z => v.mean k (mobR j z) - chi k * mobArg j z - (refWord k j v).mean k z)
      (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  set u := refWord k j v with hu
  have hj0 : j ≠ 0 := hj.ne
  set D := fun z => v.mean k (mobR j z) - chi k * mobArg j z - u.mean k z with hD
  let F : Set ℝ := u.marks ∪ (mobSr j '' v.marks) ∪ {-j}
  have hF : F.Finite :=
    ((IGBlueprint.Lib.N4_1.marks_finite u).union ((IGBlueprint.Lib.N4_1.marks_finite v).image _)).union
      (finite_singleton _)
  have hharm : InnerProductSpace.HarmonicOnNhd D QuantumZipper.H := by
    intro z hz
    exact ((IGBlueprint.Lib.N4_1.harmonicAt_comp ((mean_ext v k).1 _ (mobR_mem_QH hj0 hz))
      (differentiableOn_mobR.analyticAt (IGBlueprint.Lib.N4_5.isOpen_QH.mem_nhds hz))).sub
      ((IGBlueprint.Lib.N4_1.harmonicOnNhd_lift IGBlueprint.Lib.N4_5.isOpen_QH differentiableOn_mobR
        (lift_mobR hj0) z hz).const_smul (c := chi k))).sub ((mean_ext u k).1 _ hz)
  obtain ⟨A,hA⟩ := (mean_ext v k).2.1
  obtain ⟨B,hB⟩ := (mean_ext u k).2.1
  have hbound : ∀ z ∈ QuantumZipper.H, |D z| ≤ A + |chi k| * (4 * π) + B := by
    intro z hz
    have h1 := hA _ (mobR_mem_QH hj0 hz)
    have h2 := hB _ hz
    have h3 : |chi k * mobArg j z| ≤ |chi k| * (4 * π) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_mobArg_le z) (abs_nonneg _)
    simp only [hD]
    calc |v.mean k (mobR j z) - chi k * mobArg j z - u.mean k z|
        ≤ |v.mean k (mobR j z)| + |chi k * mobArg j z| + |u.mean k z| := by
          have := abs_sub (v.mean k (mobR j z) - chi k * mobArg j z) (u.mean k z)
          have := abs_sub (v.mean k (mobR j z)) (chi k * mobArg j z)
          linarith
      _ ≤ A + |chi k| * (4 * π) + B := by linarith
  have hlim : ∀ s : ℝ, s < mobSr j c → s ∉ F → Tendsto D (𝓝[QuantumZipper.H] (s : ℂ)) (𝓝 0) := by
    intro s hs hsF
    have hsu : s ∉ u.marks := fun h => hsF (Or.inl (Or.inl h))
    have hsj : s ≠ -j := fun h => hsF (Or.inr h)
    have hjs : j + s ≠ 0 := fun h => hsj (by linarith)
    have hsv : mobRr j s ∉ v.marks := fun h =>
      hsF (Or.inl (Or.inr ⟨_,h,mobSr_mobRr hj0 hjs⟩))
    have hV := ((mean_ext v k).2.2 _ hsv).comp (tendsto_mobR hj0 hjs)
    have hU := (mean_ext u k).2.2 _ hsu
    rcases lt_or_gt_of_ne hsj with hlt | hgt
    · have hA0 := tendsto_mobArg_before (j := j) hlt
      have hcomb : Tendsto D (𝓝[QuantumZipper.H] (s : ℂ))
          (𝓝 (v.heights k (mobRr j s) - chi k * 0 - u.heights k s)) :=
        (hV.sub (hA0.const_mul (chi k))).sub hU
      have heq : v.heights k (mobRr j s) - chi k * 0 - u.heights k s = 0 := by
        rcases lt_or_ge s 0 with hs0 | hs0
        · rw [hu,refWord_heights_left hj hv hs0]
          ring
        · rw [hu,refWord_heights_mid hj hv hs0 hlt]
          ring
      rw [heq] at hcomb
      exact hcomb
    · have hA0 := tendsto_mobArg_after (j := j) hgt
      have hcomb : Tendsto D (𝓝[QuantumZipper.H] (s : ℂ))
          (𝓝 (v.heights k (mobRr j s) - chi k * (2 * π) - u.heights k s)) :=
        (hV.sub (hA0.const_mul (chi k))).sub hU
      have hrs : mobRr j s < c := by
        have h1 := mobRr_lt_far hj hgt
        rw [← mobSr_lt_iff hj0 (mul_pos (by linarith) (by linarith)),mobSr_mobRr hj0 hjs]
        exact hs
      have heq : v.heights k (mobRr j s) - chi k * (2 * π) - u.heights k s = 0 := by
        rw [hu,refWord_heights_far hk hj hgt hv fun m hm => hrs.trans (hc m hm)]
        ring
      rw [heq] at hcomb
      exact hcomb
  have hρ : 0 < mobSr j c - t := by linarith
  refine IGBlueprint.Lib.HarmRemovable.tendsto_zero_of_finite (x := t) (ρ := mobSr j c - t) hF
    (hharm.mono inter_subset_right) ?_ ?_ t ⟨by linarith,by linarith⟩
  · intro s _ _
    exact ⟨1,one_pos,A + |chi k| * (4 * π) + B,fun z hz => hbound z hz.2⟩
  · intro s hs hsF
    exact hlim s (by linarith [hs.2]) hsF

end IGBlueprint.Lib.N6_4
