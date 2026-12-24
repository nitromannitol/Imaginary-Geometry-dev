import IGBlueprint.Lib.N11_4SdgDefs
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N14_1FinTrcTrfRst
import IGBlueprint.Lib.N14_1FinTrcFwdRed

/-! # Node 11.4, one pass at the gate: paths

`hit_iff`: a path comes to a closed set. `join_cut`: when the first piece of a path does not meet the set, the first hit is in the second piece. `map_cut`: the first hit
under a continuous map. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin

local notation "I" => unitInterval

variable {a b c : Curve} {Z : Set Sph}

/-- The path comes to `Z`. -/
theorem hit_iff (hZ : IsClosed Z) : (c.through Z).finish ∈ Z ↔ ¬ Disjoint c.trace Z := by
  refine ⟨fun h hd => ?_, fun h => ?_⟩
  · exact disjoint_left.1 hd (IGBlueprint.Lib.N14_1FinTrcFwd.thr_sub c Z (IGBlueprint.Lib.N14_1FinTrcFwd.fin_mem _)) h
  · obtain ⟨p, hp, h1⟩ := not_disjoint_iff.1 h
    exact IGBlueprint.Lib.N14_1FinTrc.through_finish hZ hp h1

/-- The two pieces of a joined path. -/
theorem glue_cut {J : ℝ → Sph} (hZ : IsClosed Z) (cJ : ContinuousOn J I) (lo : ∀ s ∈ I, J (1/2 * s) = a.run s)
    (hi : ∀ s ∈ I, J (1/2 + 1/2 * s) = b.run s) (hd : Disjoint a.trace Z) (hb : (b.through Z).finish ∈ Z) :
    (seg J 0 1).through Z = a.join (b.through Z) ∧ (seg J 0 1).after ((seg J 0 1).through Z) = b.after (b.through Z) := by
  obtain ⟨x, hx, h1, -, h3, h4⟩ := N14_1FinTrc.through_seg b hZ
  have hv : b.run x ∈ Z := by rwa [h3, (seg_ends (run_cont b) I0 hx).2] at hb
  have l1 : seg J (1/2) (1/2 + 1/2 * x) = seg b.run 0 x := N5_2.ofFun_congr fun s hs => by
    show J _ = b.run _
    rw [← hi _ (mid_mem I0 hx hs)]; congr 1; ring
  have l2 : seg J (1/2 + 1/2 * x) 1 = seg b.run x 1 := N5_2.ofFun_congr fun s hs => by
    show J _ = b.run _
    rw [← hi _ (mid_mem hx I1 hs)]; congr 1; ring
  have ea : seg J 0 (1/2) = a := by
    refine Eq.trans ?_ (seg_run a).symm
    refine N5_2.ofFun_congr fun s hs => ?_
    show J _ = a.run _
    rw [show (0:ℝ) + (1/2 - 0) * s = 1/2 * s by ring, lo s hs]; congr 1; ring
  have hy : 1/2 + 1/2 * x ∈ I := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have e1 : (0:ℝ) + (1 - 0) * (1/2 + 1/2 * x) = 1/2 + 1/2 * x := by ring
  have key : (seg J 0 1).through Z = seg J 0 (1/2 + 1/2 * x) := by
    have h := seg_through_eq cJ I0 I1 hZ hy (fun y hy' hlt => ?_) ?_
    · rwa [e1] at h
    · rw [show (0:ℝ) + (1 - 0) * y = y by ring]
      rcases le_or_gt y (1/2) with h5 | h5
      · have h6 : 2 * y ∈ I := ⟨by linarith [hy'.1], by linarith⟩
        rw [show y = 1/2 * (2 * y) by ring, lo _ h6]
        exact fun h7 => disjoint_left.1 hd ⟨_, h6, rfl⟩ h7
      · have h6 : 2 * y - 1 ∈ I := ⟨by linarith, by linarith [hy'.2]⟩
        rw [show y = 1/2 + 1/2 * (2 * y - 1) by ring, hi _ h6]
        exact h1 _ h6 (by linarith)
    · rw [e1, hi x hx]; exact hv
  have h2 : 0 < 1/2 + 1/2 * x := by linarith [hx.1]
  have j := seg_join cJ I0 hy (x := (1/2) / (1/2 + 1/2 * x)) (b := 1/2) ⟨by positivity, (div_le_one h2).2 (by linarith [hx.1])⟩
    (by rw [sub_zero, zero_add, mul_div_cancel₀ _ h2.ne'])
  refine ⟨?_, ?_⟩
  · rw [key, h3, ← l1, ← j, ea]
  · have h := seg_after cJ I0 I1 hy
    rw [e1] at h
    rw [h4, ← l2, key]
    exact h

/-- **The first hit in the second piece.** -/
theorem join_cut (hZ : IsClosed Z) (hab : a.finish = b.start) (hd : Disjoint a.trace Z) (hb : (b.through Z).finish ∈ Z) :
    (a.join b).through Z = a.join (b.through Z) ∧ (a.join b).after ((a.join b).through Z) = b.after (b.through Z) := by
  have eJ : a.join b = seg (N1_1J.joinF a b) 0 1 := by rw [N1_1J.join_eq, seg_all]
  rw [eJ]
  refine glue_cut hZ (N1_1J.continuous_joinF hab).continuousOn (fun s hs => ?_) (fun s hs => ?_) hd hb
  · unfold N1_1J.joinF
    rw [if_pos (by linarith [hs.2])]; congr 1; ring
  · unfold N1_1J.joinF
    rcases hs.1.eq_or_lt with h | h
    · subst h
      rw [if_pos (by norm_num)]
      show a.run (2 * (1/2 + 1/2 * 0)) = _
      rw [show (2:ℝ) * (1/2 + 1/2 * 0) = 1 by norm_num]
      exact hab
    · rw [if_neg (by linarith)]; congr 1; ring

/-- **The first hit under a continuous map.** -/
theorem map_cut {f : SphereMap} (hf : Continuous f) (hZ : IsClosed Z) :
    (c.map f).through Z = (c.through (f ⁻¹' Z)).map f ∧ (c.map f).after ((c.map f).through Z) = (c.after (c.through (f ⁻¹' Z))).map f := by
  have hK : IsClosed (f ⁻¹' Z) := hZ.preimage hf
  have hz := run_cont c
  have hG : ContinuousOn (f ∘ c.run) I := hf.comp_continuousOn hz
  have e0 : c.map f = seg (f ∘ c.run) 0 1 := by rw [seg_all]; rfl
  have sm : ∀ {x y : ℝ}, x ∈ I → y ∈ I → (seg c.run x y).map f = seg (f ∘ c.run) x y := fun hx hy =>
    N11_1FinFin.map_path (seg_cont hz hx hy) hf.continuousOn
  obtain ⟨x, hx, a1, a2, a3, a4⟩ := IGBlueprint.Lib.N14_1FinTrc.through_seg c hK
  obtain ⟨y, hy, b1, b2, b3⟩ := seg_through hG I0 I1 hZ
  simp only [sub_zero, one_mul, zero_add] at b1 b2 b3
  have hxy : y = x := by
    rcases lt_trichotomy y x with h | h | h
    · exact absurd (b2 (h.trans_le hx.2)) (a1 y hy h)
    · exact h
    · exact absurd (a2 (h.trans_le hy.2)) (b1 x hx h)
  subst hxy
  have t2 : (c.map f).through Z = seg (f ∘ c.run) 0 y := by rw [e0]; exact b3
  refine ⟨?_, ?_⟩
  · rw [a3, t2, sm I0 hy]
  · have h := seg_after hG I0 I1 hy
    simp only [sub_zero, one_mul, zero_add] at h
    rw [a4, sm hy I1, t2, e0]; exact h

/-- The end of the rest. -/
theorem after_finish (hZ : IsClosed Z) : (c.after (c.through Z)).finish = c.finish ∧ (c.after (c.through Z)).trace ⊆ c.trace := by
  obtain ⟨x, hx, -, -, -, h4⟩ := IGBlueprint.Lib.N14_1FinTrc.through_seg c hZ
  refine ⟨?_, IGBlueprint.Lib.N14_1FinTrc.after_sub c hZ⟩
  rw [h4, (seg_ends (run_cont c) hx I1).2]; rfl

end IGBlueprint.Lib.N11_4Sgl
