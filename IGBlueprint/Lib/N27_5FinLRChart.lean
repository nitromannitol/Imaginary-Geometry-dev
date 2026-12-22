import IGBlueprint.Lib.N27_5FinLRRead
import IGBlueprint.Lib.N24_3FinWin
import IGBlueprint.Lib.N24_3FinField
import InteractingSLE.Foundations.Complex.Kernel

/-!
# Node 27.5: a conformal map seen from a seed

`chart_at`: a conformal map of a bounded simply connected domain, seen from the point `z` in the source and
from `f z` in the image, is a chart in the sense of 24.3. `pull_move`: reading a field in this chart is
reading it in the chart `f` and then moving it to `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5FinLR

open IGBlueprint IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_5Fin (img)
open N25_1Fin (mem_around)
open N21_2Fin (IsPush exists_push)

/-- The map `f` seen from `z` and `f z`. -/
def seen (f : ℂ → ℂ) (z w : ℂ) : ℂ := f (w + z) - f z

variable {D O B : Window} {f : ℂ → ℂ} {α : ℂ → ℝ} {z : ℂ}

theorem seen_zero (f : ℂ → ℂ) (z : ℂ) : seen f z 0 = 0 := by simp [seen]

theorem deriv_seen (f : ℂ → ℂ) (z w : ℂ) : deriv (seen f z) w = deriv f (w + z) := by
  unfold seen
  rw [deriv_sub_const, deriv_comp_add_const]

theorem points_img (hfd : DifferentiableOn ℂ f (points D)) (hfi : InjOn f (points D)) (hO : O ≤ D) :
    points (img f O) = f '' points O :=
  (isOpen_image O.isOpen (hfd.mono hO) (hfi.mono hO)).interior_eq

theorem seen_diff (hfd : DifferentiableOn ℂ f (points D)) (hO : O ≤ D) :
    DifferentiableOn ℂ (seen f z) (points (around O z)) := fun w hw => by
  have h1 : DifferentiableAt ℂ f (w + z) :=
    (hfd _ (hO (mem_around.1 hw))).differentiableAt (D.isOpen.mem_nhds (hO (mem_around.1 hw)))
  exact ((h1.comp w (differentiableAt_id.add_const z)).sub_const _).differentiableWithinAt

theorem seen_bij (hfd : DifferentiableOn ℂ f (points D)) (hfi : InjOn f (points D)) (hO : O ≤ D) :
    BijOn (seen f z) (points (around O z)) (points (around (img f O) (f z))) := by
  refine ⟨fun w hw => ?_, fun w hw w' hw' h => ?_, fun y hy => ?_⟩
  · rw [mem_around, points_img hfd hfi hO]
    exact ⟨w + z, mem_around.1 hw, (sub_add_cancel _ _).symm⟩
  · have := hfi (hO (mem_around.1 hw)) (hO (mem_around.1 hw')) (sub_left_injective h)
    exact add_right_cancel this
  · rw [mem_around, points_img hfd hfi hO] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨x - z, mem_around.2 (by rwa [sub_add_cancel]), ?_⟩
    show f (x - z + z) - f z = y
    rw [sub_add_cancel, hxy, add_sub_cancel_right]

/-- The inverse of the map seen from `z`. -/
def unseen (D : Window) (f : ℂ → ℂ) (z : ℂ) : ℂ → ℂ := Function.invFunOn (seen f z) (points (around D z))

/-- **A conformal map seen from a point is a chart.** -/
theorem chart_at (hsc : IsSimplyConnected (points D)) (hb : Bornology.IsBounded (points D))
    (hfd : DifferentiableOn ℂ f (points D)) (hfi : InjOn f (points D)) (hα : Lift (points D) f α)
    (hz : z ∈ points D) : Ch (points (around (img f D) (f z))) (points (around D z)) (unseen D f z)
      (seen f z) (fun w => α (w + z)) := by
  have hg := seen_bij (z := z) hfd hfi le_rfl
  have hgd := seen_diff (z := z) hfd le_rfl
  have hne : points D ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)
  have hc : IsConnected (points D) := hsc.isPathConnected.isConnected
  obtain ⟨φ, ⟨hφ, hφb⟩, -, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto D.isOpen hc hsc hne hz
  have hψ : BijOn (fun w => φ w - z) (Metric.ball 0 1) (points (around D z)) := by
    refine ⟨fun w hw => mem_around.2 ?_, fun w hw w' hw' h => hφb.injOn hw hw' (sub_left_injective h), fun y hy => ?_⟩
    · rw [sub_add_cancel]; exact hφb.mapsTo hw
    · obtain ⟨w, hw, h⟩ := hφb.surjOn (mem_around.1 hy)
      exact ⟨w, hw, by show φ w - z = y; rw [h, add_sub_cancel_right]⟩
  have hψd : DifferentiableOn ℂ (fun w => φ w - z) (Metric.ball 0 1) := hφ.sub_const z
  have h0 : (0 : ℂ) ∈ points (around D z) := mem_around.2 (by rwa [zero_add])
  refine ⟨⟨_, hgd.comp hψd hψ.mapsTo, hg.comp hψ⟩, ⟨_, hψd, hψ⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hg.mapsTo h0; rwa [seen_zero] at this
  · have := hg.injOn.leftInvOn_invFunOn h0; rwa [seen_zero] at this
  · rw [← hg.image_eq]
    exact SmallGammaGeodesics.CC.differentiableOn_leftInv (around D z).isOpen hgd hg.injOn
      fun w hw => hg.injOn.leftInvOn_invFunOn hw
  · exact (BijOn.symm ⟨hg.surjOn.rightInvOn_invFunOn, hg.injOn.leftInvOn_invFunOn⟩ hg)
  · exact ⟨hg.surjOn.rightInvOn_invFunOn, hg.injOn.leftInvOn_invFunOn⟩
  · exact hα.1.comp (continuous_id.add continuous_const).continuousOn fun w hw => mem_around.1 hw
  · intro w hw
    rw [deriv_seen]; exact hα.2 _ (mem_around.1 hw)

/-- **Reading in the moved chart.** -/
theorem pull_move (hfd : DifferentiableOn ℂ f (points D)) (hfi : InjOn f (points D))
    (hα : Lift (points D) f α) (hO : O ≤ D) (σ : ℝ) (u : Fld (img f O)) :
    pullAdd (around O z) (seen f z) (fun w => -σ * α (w + z)) (moveField (around (img f O) (f z)) (f z) 0 u) =
      moveField (around O z) z 0 (coordField O f α σ u) := by
  refine N25_2.fld_ext fun φ => ?_
  have hb := seen_bij (z := z) hfd hfi hO
  have hd := seen_diff (z := z) hfd hO
  have hfb : BijOn f (points O) (points (img f O)) := by
    rw [points_img hfd hfi hO]; exact (hfi.mono hO).bijOn_image
  obtain ⟨ψ, hψ, -⟩ := exists_push hd hb.injOn hb.mapsTo φ
  have hψ' : IsPush f O (bk z around_maps φ) (bk (f z) around_maps ψ) := by
    refine ⟨fun y hy => ?_, fun w hw => ?_⟩
    · rw [bk_apply]
      refine hψ.off _ fun h => hy ?_
      obtain ⟨w, hw, h1⟩ := h
      exact ⟨w + z, mem_around.1 hw, sub_left_injective h1⟩
    · rw [bk_apply, bk_apply]
      have h1 := hψ.val (w - z) (mem_around.2 (by rwa [sub_add_cancel]))
      rw [deriv_seen, sub_add_cancel] at h1
      rw [← h1]
      show ψ (f w - f z) * _ = ψ (f (w - z + z) - f z) * _
      rw [sub_add_cancel]
  have hc : ContinuousOn (fun w => -σ * α (w + z)) (points (around O z)) :=
    continuousOn_const.mul (hα.1.comp (continuous_id.add continuous_const).continuousOn
      fun w hw => hO (mem_around.1 hw))
  have hc' : ContinuousOn (fun w => -σ * α w) (points O) := continuousOn_const.mul (hα.1.mono hO)
  rw [hψ.apply hd hb.injOn hb.mapsTo hc, moveField_apply around_maps, moveField_apply around_maps]
  show _ = pullAdd O f (fun w => -σ * α w) u _ + _
  rw [hψ'.apply (hfd.mono hO) hfb.injOn hfb.mapsTo hc', zero_mul, zero_mul,
    add_zero, add_zero]
  congr 1
  rw [← integral_sub_right_eq_self (fun w => -σ * α (w + z) * φ w) z]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show -σ * α (w - z + z) * φ (w - z) = -σ * α w * φ (w - z)
  rw [sub_add_cancel]

end IGBlueprint.Lib.N27_5FinLR
