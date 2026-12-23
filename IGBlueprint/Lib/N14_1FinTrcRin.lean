import IGBlueprint.Lib.N14_1FinTrcRinLaw
import IGBlueprint.Lib.N14_1FinTrcRinRay

/-!
# Node 11.4 for models without returns: the step `RightIn`

`rightIn : ordinary k → w.legal → RightIn k w`: given a left curve the right curve is almost surely a right curve, and the
right test `RightD` of `Trans11_4D` is contained in the test `RightT` with separate conditions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcRin
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinTrcInn

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- **The test `RightD` is contained in the test `RightT`.** -/
theorem test_of_close {a θ σ ρ : ℝ} (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < Real.pi / 8)
    (hv : nbr σ ((rayBox θ).toV (N14_1FinTst.radial a θ)) ⊆ rext a θ)
    (hw : nbr σ ((rayBox θ).fromW (N14_1FinTst.radial a θ)) ⊆ rrec a θ) {n : ℕ} (hn : 5 * (a / 2) ≤ n)
    (hcore : ∀ (F : ℝ → Sph), ContinuousOn F I → ∀ u t : ℝ, 0 ≤ u → u < t → t ≤ 1 →
      (∀ s ∈ Icc 0 u, ¬ high (-(7 * (a / 2) / 2)) (F s)) → (∀ s ∈ Icc t 1, ¬ low (7 * (a / 2) / 2) (F s)) →
      dist (seg F u t) (N14_1FinTst.radial a θ) < ρ → ∃ S T, Thru (rayBox θ) (N14_1FinTst.radial a θ) σ F u t S T)
    {y : Curve} (hy : y ∈ RightD a θ ρ n) (hR : Rgt y) : y ∈ RightT a θ n := by
  have ha0 : 0 < a := by linarith
  have hG := rayBox_valid h0 h1
  have hc := fun e => (pic_cont n e y).continuousOn (s := I)
  have hy' : ∀ e, Win (4 * (a / 2)) ρ (lev n e) (N14_1FinTst.radial a θ) y := fun e => by
    rw [show 4 * (a / 2) = 2 * a by ring]; exact hy e
  choose u t hu hut ht k1 k2 k3 k4 using fun e => window hR.chord (half_pos ha0) (hy' e)
  simp only [turn_radial] at k4
  choose S T hST using fun e => hcore _ (hc e) (u e) (t e) (hu e) (hut e) (ht e) (k1 e) (k2 e) (k4 e)
  have hX := fun e => (hST e).cross
  have iS : ∀ e, S e ∈ I := fun e => ⟨(hX e).S0, (hX e).ST.trans (hX e).T1⟩
  have iT : ∀ e, T e ∈ I := fun e => ⟨(hX e).S0.trans (hX e).ST, (hX e).T1⟩
  have hord := order hn (fun e => (iT e).1) (fun e => (iT e).2) fun e s hs => k3 e s ⟨hs.1, hs.2.trans (hST e).Tt⟩
  have b1 := (hX .bottom).ST
  have t1 := (hX .top).ST
  obtain ⟨-, hRd⟩ := reading_seg (G := fun _ => rayBox θ) (fun _ => hG) hX (by linarith) (by linarith)
  have hoth : ∀ e, T e ≤ 1 - S (oth e) := fun e => by
    cases e
    · show T .bottom ≤ 1 - S .top; linarith
    · show T .top ≤ 1 - S .bottom; linarith
  refine fun e => ⟨?_, ?_⟩
  · rw [cen_eq]
    obtain ⟨-, e1, e2, e3, -⟩ := (hX e).pieces hG (hc e) le_rfl (hX e).S0 (hX e).T1 le_rfl
    have tv : (seg (pic n e y) 0 (S e)).trace = pic n e y '' Icc 0 (S e) := by
      rw [seg_trace (hc e) I0 (iS e), uIcc_of_le (iS e).1]
    have tw : (seg (pic n e y) (T e) 1).trace = pic n e y '' Icc (T e) 1 := by
      rw [seg_trace (hc e) (iT e) I1, uIcc_of_le (iT e).2]
    have tm : ∀ β α : ℝ, β + 1 / 8 ≤ α → Tame (rayBox θ) β α ((rayBox θ).crossing (seg (pic n e y) 0 1)) := fun β α h => by
      rw [e1]; exact tame_seg (hc e) (iS e) (iT e) (hX e).ST (by linarith) hG.2.1 ((hST e).tame β α h)
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, tm _ _ (by norm_num), tm _ _ (by norm_num)⟩
    · rw [e2, (seg_ends (hc e) I0 (iS e)).2]; exact (hX e).v
    · rw [e2, tv, disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨z, hz, h⟩
      exact (hST e).ext s hs ⟨z, ⟨hz.1, hz.2.1⟩, h⟩
    · rw [e2, tv]
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total s (u e) with h | h
      · exact Or.inl (N10_8Fin.not_high_low (by linarith) (k1 e s ⟨hs.1, h⟩))
      · exact hv ((hST e).nearV s ⟨h, hs.2⟩)
    · rw [e1, seg_trace (hc e) (iS e) (iT e), uIcc_of_le (hX e).ST]
      rintro _ ⟨s, hs, rfl⟩
      exact (hST e).mid s hs
    · rw [e3, (seg_ends (hc e) (iT e) I1).1]; exact (hX e).w
    · rw [e3, tw, disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨z, hz, h⟩
      exact (hST e).inn s hs ⟨z, ⟨hz.1, hz.2.1⟩, h⟩
    · rw [e3, tw, disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨z, hz, h⟩
      exact (hST e).inn s hs ⟨z, ⟨hz.1, by rw [hz.2]; norm_num⟩, h⟩
  · have i1 : 1 - S (oth e) ∈ I := ⟨by linarith [(iS (oth e)).2], by linarith [(iS (oth e)).1]⟩
    show ((rayBox θ).fromW (cen n e (reading n (fun _ => rayBox θ) y))).trace ⊆ _
    rw [hRd e, ((hX e).pieces hG (hc e) (hX e).S0 le_rfl (hoth e) i1.2).2.2.2.1, seg_trace (hc e) (iT e) i1,
      uIcc_of_le (hoth e)]
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s (t e) with h | h
    · exact hw ((hST e).nearW s ⟨hs.1, h⟩)
    · exact Or.inl (N10_8Fin.not_low_high (by linarith) (k2 e s ⟨h, hs.2.trans i1.2⟩))

/-- **Step 8 of the transition.** -/
theorem rightIn {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) : RightIn k w := by
  refine ⟨fun x hx => ae_rgt hk hw hx, fun a θ ha h0 h1 => ?_⟩
  have ha0 : 0 < a := by linarith
  obtain ⟨σ, hσ, n1, n2⟩ := near_regions ha h0 h1
  obtain ⟨ρ, hρ, h⟩ := core (fits_ray ha h0 h1) (radial_simple h0 h1 ha0) (half_pos ha0) isClosed_empty (disjoint_empty _) hσ
  obtain ⟨N, hN⟩ := exists_nat_ge (5 * (a / 2))
  exact ⟨ρ, hρ, N, fun n hn y hy hR => test_of_close ha h0 h1 n1 n2 (hN.trans (Nat.cast_le.2 hn))
    (fun F hF u t j1 j2 j3 j4 j5 j6 => (h F hF u t j1 j2 j3 j4 j5 j6).1) hy hR⟩

end IGBlueprint.Lib.N14_1FinTrcRin
