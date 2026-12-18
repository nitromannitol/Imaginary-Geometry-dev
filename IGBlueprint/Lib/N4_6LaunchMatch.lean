import IGBlueprint.Lib.N4_6TurnGraph
import IGBlueprint.Lib.N4_6WordInterval
import IGBlueprint.Lib.N4_6Restart

/-! The actual receiving inclusion matches the fixed integer-turn reference
launch whenever the embedded real interval carries no new force marks and
the continued angle has the indicated common limit. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N4_6LaunchMatch

open IGBlueprint IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6TurnGraph

/-- Matching of a possibly nonidentity receiving launch with the reference
identity launch, stated in terms of its actual real image interval. -/
theorem matches_turn_of_interval {N : Nest} (hN : N.valid) (k : ℝ) {w : Word} (hw : w.ordered)
    (hu : unobstructed N w) {L : Launch} (hL : L.valid N)
    (hmarks : ∀ s, ∀ x ∈ L.word.sites s, x ∈ Icc (L.wall N.outer.l) (L.wall N.outer.r) → x = 0)
    (hcum : ∀ s, w.cum s 0 = L.word.cum s 0) (n : ℤ)
    (harg : ∀ x ∈ Ioo N.outer.l N.outer.r,
      Tendsto L.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 ((n : ℝ)*(2*Real.pi)))) :
    (turnLaunch w n).matchesOn N k L := by
  have hmono := hL.2.2.2.2.2.2.2.2.1
  have h0 : L.wall 0 = 0 := by
    change (value (L.embed (pt 0))).re = 0
    rw [hL.2.1]
    rfl
  have hN₁ := hN.2.2.1.1
  have hN₂ := hN.2.2.1.2.1
  have h0f : 0 ∈ N.outer.flat := ⟨hN₁.le,hN₂.le⟩
  have hLl := hmono ⟨le_rfl,(hN₁.trans hN₂).le⟩ h0f hN₁
  have hLr := hmono h0f ⟨(hN₁.trans hN₂).le,le_rfl⟩ hN₂
  rw [h0] at hLl hLr
  intro x hx
  have hxf : x ∈ N.outer.flat := Ioo_subset_Icc_self hx
  have hLx : L.wall x ∈ Ioo (L.wall N.outer.l) (L.wall N.outer.r) :=
    ⟨hmono ⟨le_rfl,(hN₁.trans hN₂).le⟩ hxf hx.1,hmono hxf ⟨(hN₁.trans hN₂).le,le_rfl⟩ hx.2⟩
  have hwx : (turnLaunch w n).wall x = x := rfl
  have hzero : L.wall x = 0 ↔ x = 0 := by
    simpa only [h0] using hmono.injOn.eq_iff hxf h0f
  have hsign : L.wall x < 0 ↔ x < 0 := by simpa only [h0] using hmono.lt_iff_lt hxf h0f
  refine ⟨?_,⟨(n : ℝ)*(2*Real.pi),tendsto_const_nhds,harg x hx⟩,fun _ => ?_⟩
  · change x ∈ w.marks ↔ L.wall x ∈ L.word.marks
    rw [mem_marks_iff_interval hw hu hxf,mem_marks_iff_interval hL.1.1 hmarks (Ioo_subset_Icc_self hLx),hzero]
  · change w.heights k x = L.word.heights k (L.wall x)
    rw [heights_eq_interval hw hN₁.le hN₂.le hu k hx,
      heights_eq_interval hL.1.1 hLl.le hLr.le hmarks k hLx]
    by_cases h : x < 0
    · rw [if_pos h,if_pos (hsign.2 h),hcum .left]
    · rw [if_neg h,if_neg (fun h' => h (hsign.1 h')),hcum .right]

end IGBlueprint.Lib.N4_6LaunchMatch
