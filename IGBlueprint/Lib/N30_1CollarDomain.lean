import IGBlueprint.Lib.N30_1JordanChart
import IGBlueprint.Lib.N30_1MobiusCollar
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! Holomorphic images of the model half-disk give disk charts along a circular boundary. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve (arc isJordanCurve_arc_union)
open InteractingSLE.WangWu (JordanSides)

namespace IGBlueprint.Lib.N30_1CollarDomain

open N30_1Arc (Γ₀ u₀ v₀ isArc_u₀ isArc_v₀ disjoint_u₀_v₀ isOpen_HD jordanIn_model)

/-- A holomorphic embedding of the closed half-disk transports both boundary arcs and gives
an extended disk chart for the transported interior. -/
theorem exists_extended_image_model {e : ℂ → ℂ}
    (hc : ContinuousOn e (closedBall (0 : ℂ) 1))
    (hi : InjOn e (closedBall (0 : ℂ) 1)) (hd : DifferentiableOn ℂ e (H ∩ D)) :
    frontier (e '' (H ∩ D)) = e '' arc u₀ ∪ e '' arc v₀ ∧
      ∃ G, Extended G disc (pt '' (e '' (H ∩ D))) := by
  let M := H ∩ D
  let V := e '' M
  have hΓ := isJordanCurve_arc_union isArc_u₀ isArc_v₀ disjoint_u₀_v₀
  have hJ : LQGMetric.JordanMap.IsJordanCurve Γ₀ := hΓ
  obtain ⟨_, hpre, _, hne, _, _, _, hm, _⟩ := JordanSides hJ
  rw [jordanIn_model] at hpre hne hm
  have hMcl : closure M ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hM : M ⊆ closedBall (0 : ℂ) 1 := subset_closure.trans hMcl
  have hMc : IsCompact (closure M) := (isBounded_ball.subset inter_subset_right).isCompact_closure
  have hVc : IsCompact (e '' closure M) := hMc.image_of_continuousOn (hc.mono hMcl)
  have hVcl : closure V = e '' closure M :=
    (closure_minimal (image_mono subset_closure) hVc.isClosed).antisymm
      (ContinuousWithinAt.image_closure fun x hx => (hc x (hMcl hx)).mono (inter_subset_right.trans
        ball_subset_closedBall))
  have hVo : IsOpen V := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_HD hd (hi.mono hM)
  have hfr : frontier V = e '' frontier M := by
    rw [hVo.frontier_eq, hVcl, isOpen_HD.frontier_eq]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxV⟩
      exact ⟨x, ⟨hx, fun hxM => hxV (mem_image_of_mem e hxM)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem e hx.1, ?_⟩
      rintro ⟨z, hz, he⟩
      exact hx.2 (hi (hM hz) (hMcl hx.1) he ▸ hz)
  have hΓcl : Γ₀ ⊆ closedBall (0 : ℂ) 1 := fun _ hz =>
    hMcl (frontier_subset_closure (hm.symm ▸ hz))
  have hJV : LQGMetric.JordanMap.IsJordanCurve (e '' Γ₀) := by
    obtain ⟨φ, hφc, hφi, hφ⟩ := hJ
    have hmap : MapsTo φ (sphere (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
      fun x hx => hΓcl (hφ ▸ mem_image_of_mem φ hx)
    refine ⟨e ∘ φ, hc.comp hφc hmap, ?_, ?_⟩
    · exact hi.comp hφi hmap
    · rw [← hφ, image_image]
      rfl
  refine ⟨?_, ?_⟩
  · change frontier V = e '' arc u₀ ∪ e '' arc v₀
    rw [hfr, show frontier M = Γ₀ from hm, Γ₀, image_union]
  · exact N30_1JordanChart.exists_extended_of_jordan_frontier hJV hVo
      ((show IsConnected M from ⟨hne, hpre⟩).image e (hc.mono hM))
      (hVc.isBounded.subset (image_mono subset_closure)) (hfr.trans (congrArg (e '' ·) hm))

/-- The Möbius image of the half-disk is a Jordan collar cut open along its semicircle. -/
theorem exists_extended_collar {a p : ℂ} {c : ℝ} (hc : |c| < 1) (hc0 : c ≠ 0) (hp : p ≠ a) :
    let e := N30_1MobiusCollar.collarMap a p c
    frontier (e '' (H ∩ D)) = e '' arc u₀ ∪ e '' arc v₀ ∧
      ∃ G, Extended G disc (pt '' (e '' (H ∩ D))) := by
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) 1,
      DifferentiableAt ℂ (N30_1MobiusCollar.collarMap a p c) z :=
    fun _ hz => N30_1MobiusCollar.differentiableAt_collarMap hc hz
  exact exists_extended_image_model (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
    (N30_1MobiusCollar.injOn_collarMap hc hc0 hp)
    (fun z hz => (hdiff z (ball_subset_closedBall hz.2)).differentiableWithinAt)

end IGBlueprint.Lib.N30_1CollarDomain
