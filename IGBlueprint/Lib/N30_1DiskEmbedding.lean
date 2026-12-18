import IGBlueprint.Lib.N30_1Arc

/-! An embedded closed disk with open interior image extends to an
ambient plane homeomorphism, preserving the full embedding. This
lets a closed incident chart collar transport later bank geometries. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn connectedComponentIn_eq_jordanIn)

namespace IGBlueprint.Lib.N30_1DiskEmbedding

/-- The open interior of an embedded closed disk is the bounded Jordan
face enclosed by the embedded circle. -/
theorem image_disk_eq_jordanIn {v : ℂ → ℂ}
    (hvc : ContinuousOn v (closedBall 0 1)) (hvi : InjOn v (closedBall 0 1))
    (hvo : IsOpen (v '' ball 0 1)) :
    v '' ball 0 1 = jordanIn (v '' sphere 0 1) := by
  let J := v '' sphere (0 : ℂ) 1
  let U := v '' ball (0 : ℂ) 1
  let p := v 0
  have hJ : LQGMetric.JordanMap.IsJordanCurve J :=
    ⟨v,hvc.mono sphere_subset_closedBall,hvi.mono sphere_subset_closedBall,rfl⟩
  have hUpre : IsPreconnected U :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image v (hvc.mono ball_subset_closedBall)
  have hUJ : U ⊆ Jᶜ := by
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
    have he' := hvi (sphere_subset_closedBall hy) (ball_subset_closedBall hz) he
    exact (mem_ball_zero_iff.1 hz).ne (he' ▸ mem_sphere_zero_iff_norm.1 hy)
  have hpU : p ∈ U := mem_image_of_mem v (mem_ball_self one_pos)
  have hpJ := hUJ hpU
  have hK : IsCompact (v '' closedBall (0 : ℂ) 1) := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hvc
  have hfr : frontier U ⊆ J := by
    intro z hz
    have hcl : closure U ⊆ v '' closedBall 0 1 :=
      closure_minimal (image_mono ball_subset_closedBall) hK.isClosed
    obtain ⟨q,hq,rfl⟩ := hcl (frontier_subset_closure hz)
    have hnot : q ∉ ball (0 : ℂ) 1 := fun h => hz.2 (hvo.interior_eq.symm ▸ mem_image_of_mem v h)
    have hq' : q ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.1 hq) (le_of_not_gt (fun h => hnot (mem_ball_zero_iff.2 h)))
    exact mem_image_of_mem v hq'
  have hCU : connectedComponentIn Jᶜ p ⊆ U := by
    have hsub : connectedComponentIn Jᶜ p ⊆ U ∪ (closure U)ᶜ := by
      intro z hz
      by_cases h : z ∈ U
      · exact Or.inl h
      · exact Or.inr (fun hzcl => connectedComponentIn_subset _ _ hz (hfr (hvo.frontier_eq.symm ▸ ⟨hzcl,h⟩)))
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hvo
      isClosed_closure.isOpen_compl (disjoint_left.2 fun _ h h' => h' (subset_closure h))
      hsub ⟨p,mem_connectedComponentIn hpJ,hpU⟩
  have hU : U = connectedComponentIn Jᶜ p :=
    (hUpre.subset_connectedComponentIn hpU hUJ).antisymm hCU
  exact hU.trans (connectedComponentIn_eq_jordanIn hJ hpJ
    (hK.isBounded.subset (hU ▸ image_mono ball_subset_closedBall)))

/-- Extend the actual closed-disk embedding to a global homeomorphism.
The exterior is supplied by parametrized Schoenflies and glued along
the common circle. -/
theorem exists_homeo_extending_disk {v : ℂ → ℂ}
    (hvc : ContinuousOn v (closedBall 0 1)) (hvi : InjOn v (closedBall 0 1))
    (hvo : IsOpen (v '' ball 0 1)) :
    ∃ W : ℂ ≃ₜ ℂ, EqOn W v (closedBall 0 1) := by
  obtain ⟨E,hEs,hEb⟩ := N30_1Arc.exists_homeo_param
    (hvc.mono sphere_subset_closedBall) (hvi.mono sphere_subset_closedBall)
  have heB : E '' ball (0 : ℂ) 1 = v '' ball 0 1 :=
    hEb.trans (image_disk_eq_jordanIn hvc hvi hvo).symm
  have heS : E '' sphere (0 : ℂ) 1 = v '' sphere 0 1 := image_congr hEs
  have heK : E '' closedBall (0 : ℂ) 1 = v '' closedBall 0 1 := by
    rw [← ball_union_sphere,image_union,image_union,heB,heS]
  let W : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then v z else E z
  have hWin : EqOn W v (closedBall (0 : ℂ) 1) :=
    fun z hz => ite_eq_left (mem_closedBall_zero_iff.1 hz)
  have hWout : EqOn W E (closedBall (0 : ℂ) 1)ᶜ := fun z hz =>
    ite_eq_right (fun h => hz (mem_closedBall_zero_iff.2 h))
  have hWc : Continuous W := by
    apply continuous_if_le continuous_norm continuous_const
    · exact hvc.mono fun z hz => mem_closedBall_zero_iff.2 hz
    · exact E.continuous.continuousOn
    · intro z hz
      exact (hEs z (mem_sphere_zero_iff_norm.2 hz)).symm
  have hWno : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∉ closedBall (0 : ℂ) 1, W z ≠ W w := by
    intro z hz w hw he
    rw [hWin hz,hWout hw] at he
    obtain ⟨q,hq,hqe⟩ := heK.symm ▸ mem_image_of_mem v hz
    exact hw (E.injective (hqe.trans he) ▸ hq)
  have hWi : Function.Injective W := by
    intro z w he
    by_cases hz : z ∈ closedBall (0 : ℂ) 1 <;> by_cases hw : w ∈ closedBall (0 : ℂ) 1
    · exact hvi hz hw ((hWin hz).symm.trans (he.trans (hWin hw)))
    · exact (hWno z hz w hw he).elim
    · exact (hWno w hw z hz he.symm).elim
    · exact E.injective ((hWout hz).symm.trans (he.trans (hWout hw)))
  have hWs : Function.Surjective W := by
    intro z
    by_cases hz : z ∈ E '' closedBall (0 : ℂ) 1
    · obtain ⟨q,hq,he⟩ := heK ▸ hz
      exact ⟨q,(hWin hq).trans he⟩
    · have hq : E.symm z ∉ closedBall (0 : ℂ) 1 :=
        fun h => hz ⟨E.symm z,h,E.apply_symm_apply z⟩
      exact ⟨E.symm z,(hWout hq).trans (E.apply_symm_apply z)⟩
  have hWt : Tendsto W (cocompact ℂ) (cocompact ℂ) := by
    refine (isProperMap_iff_tendsto_cocompact.1 E.isProperMap).2.congr' ?_
    exact (show ∀ᶠ z in cocompact ℂ, z ∉ closedBall (0 : ℂ) 1 from
      (isCompact_closedBall (0 : ℂ) 1).compl_mem_cocompact).mono fun z hz => (hWout hz).symm
  have hWp : IsProperMap W := isProperMap_iff_tendsto_cocompact.2 ⟨hWc,hWt⟩
  exact ⟨(Equiv.ofBijective W ⟨hWi,hWs⟩).toHomeomorphOfContinuousClosed hWc hWp.isClosedMap,hWin⟩

/-- The same extension theorem holds for a closed half-disk whose
interior image is open. -/
theorem exists_homeo_extending_halfDisk {u : ℂ → ℂ}
    (huc : ContinuousOn u (closure (H ∩ D))) (hui : InjOn u (closure (H ∩ D)))
    (huo : IsOpen (u '' (H ∩ D))) :
    ∃ W : ℂ ≃ₜ ℂ, EqOn W u (closure (H ∩ D)) := by
  obtain ⟨E,hEs,hEb⟩ := N30_1Arc.exists_homeo_param
    (N30_1Arc.continuousOn_loop N30_1Arc.isArc_u₀ N30_1Arc.isArc_v₀)
    (N30_1Arc.injOn_loop N30_1Arc.isArc_u₀ N30_1Arc.isArc_v₀ N30_1Arc.disjoint_u₀_v₀)
  rw [N30_1Arc.Γ₀_eq,N30_1Arc.jordanIn_model] at hEb
  have hEc : E '' closedBall (0 : ℂ) 1 = closure (H ∩ D) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero,E.image_closure,hEb]
  have hEm : MapsTo E (closedBall (0 : ℂ) 1) (closure (H ∩ D)) :=
    fun z hz => hEc ▸ mem_image_of_mem E hz
  obtain ⟨G,hG⟩ := exists_homeo_extending_disk (huc.comp E.continuous.continuousOn hEm)
    (hui.comp E.injective.injOn hEm) (by
      change IsOpen ((fun x => u (E x)) '' ball (0 : ℂ) 1)
      rw [← image_image u E (ball (0 : ℂ) 1),hEb]
      exact huo)
  refine ⟨E.symm.trans G,fun z hz => ?_⟩
  obtain ⟨q,hq,rfl⟩ := hEc.symm ▸ hz
  change G (E.symm (E q)) = u (E q)
  rw [E.symm_apply_apply]
  exact hG hq

end IGBlueprint.Lib.N30_1DiskEmbedding
