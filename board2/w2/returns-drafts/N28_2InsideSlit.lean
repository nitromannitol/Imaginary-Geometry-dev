import IGBlueprint.Lib.N28_2Overlap
import IGBlueprint.Lib.N30_1OneEndedSlit
import IGBlueprint.Lib.N5_4CorridorChart

set_option autoImplicit false
noncomputable section

open Set Topology Metric
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn JordanSides)
open InteractingSLE.Foundations.Schoenflies
open InteractingSLE.Foundations.ThetaCurve (arc)

namespace IGBlueprint.Lib.N28_2

/-- A short incoming slit that meets the old Jordan loop at exactly
one endpoint leaves its entire inside connected. This is the interior
access needed to recruit the early-flank helper through the retained
late gap. -/
theorem jordan_inside_diff_one_ended {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    {w : ℝ → ℂ} {x : ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) (hw : arc w ⊆ closure (jordanIn Γ))
    (hx : Γ ∩ arc w = {x}) : IsConnected (jordanIn Γ \ arc w) := by
  let U := jordanIn Γ
  obtain ⟨hUo,hUc,hUb,hUne,_,_,_,hfr,_⟩ := JordanSides hΓ
  obtain ⟨p,hp⟩ := hUne
  have hcomp : connectedComponentIn Γᶜ p = U :=
    InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hΓ hp.1 hp.2
  obtain ⟨F,hFc,hFi,_,_,hFb,hFs⟩ := schoenflies_disc hΓ hp.1 hp.2
  rw [hcomp] at hFb
  have hFcl : F '' closedBall 0 1 = closure U := by
    rw [← ball_union_sphere,image_union,hFb,hFs,closure_eq_self_union_frontier,hfr]
  let G := Function.invFunOn F (closedBall 0 1)
  have hGc : ContinuousOn G (closure U) := hFcl ▸ continuous_time_inverse
    (isCompact_closedBall _ _) hFc hFi
  have hG (z : ℂ) (hz : z ∈ closure U) : G z ∈ closedBall 0 1 ∧ F (G z) = z := by
    obtain ⟨y,hy,rfl⟩ := hFcl.symm ▸ hz
    change G (F y) ∈ closedBall 0 1 ∧ F (G (F y)) = F y
    rw [show G (F y) = y from hFi.leftInvOn_invFunOn hy]
    exact ⟨hy,rfl⟩
  let v := G ∘ w
  have hvc : ContinuousOn v (Icc 0 1) := hGc.comp hwc (image_subset_iff.1 hw)
  have hvD : arc v ⊆ closedBall 0 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hG (w t) (hw (mem_image_of_mem _ ht))).1
  have hvi : InjOn v (Icc 0 1) := by
    intro s hs t ht he
    apply hwi hs ht
    rw [← (hG (w s) (hw (mem_image_of_mem _ hs))).2,
      ← (hG (w t) (hw (mem_image_of_mem _ ht))).2]
    exact congrArg F he
  have hxΓ : x ∈ Γ ∩ arc w := hx.symm ▸ mem_singleton x
  have hvOne : sphere (0 : ℂ) 1 ∩ arc v = {G x} := by
    ext z
    constructor
    · rintro ⟨hz,⟨t,ht,rfl⟩⟩
      have he := (hG (w t) (hw (mem_image_of_mem _ ht))).2
      have hx' : w t ∈ Γ ∩ arc w :=
        ⟨hFs ▸ ⟨v t,hz,he⟩,mem_image_of_mem _ ht⟩
      rw [hx,mem_singleton_iff] at hx'
      simp [v,hx']
    · intro h
      rw [mem_singleton_iff] at h
      subst z
      obtain ⟨a,ha,he⟩ := hFs.symm ▸ hxΓ.1
      have haG : G x = a := by rw [← he]; exact hFi.leftInvOn_invFunOn (sphere_subset_closedBall ha)
      refine ⟨haG.symm ▸ ha,?_⟩
      obtain ⟨t,ht,he'⟩ := hxΓ.2
      exact ⟨t,ht,congrArg G he'⟩
  have hconn := N30_1OneEndedSlit.isConnected_disk_diff_one_boundary_point hvc hvi hvD hvOne
  have hEq : F '' (ball (0 : ℂ) 1 \ arc v) = U \ arc w := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨hFb ▸ mem_image_of_mem _ ha.1,?_⟩
      rintro ⟨t,ht,he⟩
      apply ha.2
      refine ⟨t,ht,?_⟩
      change G (w t) = a
      rw [he]
      exact hFi.leftInvOn_invFunOn (ball_subset_closedBall ha.1)
    · intro hz
      obtain ⟨a,ha,he⟩ := hFb.symm ▸ hz.1
      refine ⟨a,⟨ha,?_⟩,he⟩
      rintro ⟨t,ht,he'⟩
      apply hz.2
      exact ⟨t,ht,(hG (w t) (hw (mem_image_of_mem _ ht))).2.symm.trans
        ((congrArg F he').trans he)⟩
  rw [← hEq]
  exact hconn.image F (hFc.mono (sdiff_subset.trans ball_subset_closedBall))

end IGBlueprint.Lib.N28_2
