import IGBlueprint.Lib.N28_2CircleOrder
import IGBlueprint.Lib.LiftedFuture

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The two possible orientations of the actual old Jordan circle
are resolved by a continuous one-to-one angular clock on the
interior of its traversal interval. -/
theorem old_circle_clock {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hclose : a.closes u s) (e : Side) :
    ∃ x : ℝ→ℝ, ContinuousOn x (Ioo u s) ∧
      BijOn x (Ioo u s) (Ioo 0 fullTurn) ∧
      (StrictMonoOn x (Ioo u s) ∨ StrictAntiOn x (Ioo u s)) ∧
      ∀ v∈Ioo u s,pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x v))) := by
  let F := a.inv s
  let K := pt '' circle
  let G := Function.invFunOn F K
  let Q := fun v : ℝ=>value (G (pt (a.η v)))
  have hK : K⊆closure disc := by
    rintro _ ⟨z,hz,rfl⟩
    rw [N20_0.closure_disc_eq_image]
    exact mem_image_of_mem _ (by rw [closure_ball _ one_ne_zero]; exact Metric.sphere_subset_closedBall hz)
  have hKi : IsCompact K := Metric.isCompact_sphere.image OnePoint.continuous_coe
  have hf := ((hg.2.2.2 s le_rfl).2.1).1
  have hi := (closure_chart_injective hg hclose).mono hK
  have hFc : ContinuousOn F K := hf.1.2.mono hK
  have hG := LiftedFuture.continuousOn_invFunOn hKi hFc hi
  have him := closure_chart_circle hg hclose
  have hMaps : MapsTo (fun v : ℝ=>pt (a.η v)) (Icc u s) (F '' K) := fun v hv =>
    him.symm ▸ mem_image_of_mem pt (mem_image_of_mem _ hv)
  have hread (v : ℝ) (hv : v∈Icc u s) : Q v∈circle ∧ F (pt (Q v))=pt (a.η v) := by
    obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hMaps hv
    have hInv : G (pt (a.η v))=pt z := by rw [← he]; exact hi.leftInvOn_invFunOn (mem_image_of_mem _ hz)
    have hq : Q v=z := by simp [Q,hInv]
    exact ⟨hq.symm ▸ hz,by rw [hq,he]⟩
  have hQc : ContinuousOn Q (Icc u s) := by
    have hgc := hG.comp (OnePoint.continuous_coe.comp_continuousOn (hg.2.2.1.mono fun _ hv => hv.2)) hMaps
    intro v hv
    have he : G (pt (a.η v))=pt (Q v) := by
      obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hMaps hv
      rw [← he,hi.leftInvOn_invFunOn (mem_image_of_mem _ hz)]
      simp [Q,←he,hi.leftInvOn_invFunOn (mem_image_of_mem _ hz)]
    exact (he.symm ▸ N1_1.continuousAt_value (Q v)).comp_continuousWithinAt (hgc v hv)
  obtain ⟨χ,hχc,hχ,hχinv⟩ := cut_circle_coordinate (a.w s) e
  have hbase : F (pt (cis (a.w s)))=pt (a.η s) := ((hg.2.2.2 s le_rfl).2.1).2
  have hqMaps : MapsTo Q (Ioo u s) (circle\{cis (a.w s)}) := by
    intro v hv
    have hh := hread v (Ioo_subset_Icc_self hv)
    refine ⟨hh.1,?_⟩
    intro he
    have hEq : a.η v=a.η u := OnePoint.coe_injective (hh.2.symm.trans (by rw [mem_singleton_iff.1 he,hbase,hclose.2.1]))
    exact hv.1.ne' (hclose.2.2.1 ⟨hv.1.le,hv.2⟩ ⟨le_rfl,hclose.1⟩ hEq)
  let x := χ ∘ Q
  have hxc : ContinuousOn x (Ioo u s) := hχc.comp (hQc.mono Ioo_subset_Icc_self) hqMaps
  have hx (v : ℝ) (hv : v∈Ioo u s) : x v∈Ioo 0 fullTurn ∧ pt (a.η v)=F (pt (cis (a.w s+e.sign*x v))) := by
    obtain ⟨hB,he⟩ := hχ (Q v) (hqMaps hv)
    exact ⟨hB,by rw [show x v=χ (Q v) from rfl,←he]; exact (hread v (Ioo_subset_Icc_self hv)).2.symm⟩
  have hxi : InjOn x (Ioo u s) := by
    intro v hv w hw he
    apply hclose.2.2.1 ⟨hv.1.le,hv.2⟩ ⟨hw.1.le,hw.2⟩
    exact OnePoint.coe_injective ((hx v hv).2.trans (by rw [he,←(hx w hw).2]))
  have hxs : SurjOn x (Ioo u s) (Ioo 0 fullTurn) := by
    intro t ht
    let z := cis (a.w s+e.sign*t)
    have hz : z∈circle := SectorSeparation.cis_mem_circle _
    have hz' : z≠cis (a.w s) := by
      intro he
      have hs : e.sign=1 ∨ e.sign=(-1) := by cases e <;> norm_num [Side.sign]
      rcases hs with hs|hs <;> have hEq := SectorSeparation.eq_of_cis_eq he (by rw [hs]; unfold fullTurn at ht; linarith [ht.1,ht.2]) (by rw [hs]; unfold fullTurn at ht; linarith [ht.1,ht.2]) <;> rw [hs] at hEq <;> linarith [ht.1]
    obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := him ▸ mem_image_of_mem F (mem_image_of_mem pt hz)
    have hv' : v∈Ioo u s := by
      refine ⟨lt_of_le_of_ne hv.1 ?_,lt_of_le_of_ne hv.2 ?_⟩
      · intro h; subst v
        apply hz'
        exact OnePoint.coe_injective (hi (mem_image_of_mem _ hz) (mem_image_of_mem _ (SectorSeparation.cis_mem_circle _)) (he.symm.trans (by rw [hbase,hclose.2.1])))
      · intro h; subst v
        apply hz'
        exact OnePoint.coe_injective (hi (mem_image_of_mem _ hz) (mem_image_of_mem _ (SectorSeparation.cis_mem_circle _)) (he.symm.trans hbase.symm))
    refine ⟨v,hv',?_⟩
    have hq : Q v=z := by
      dsimp [Q]
      rw [he,hi.leftInvOn_invFunOn (mem_image_of_mem _ hz)]
      simp
    change χ (Q v)=t
    rw [hq]
    exact hχinv t ht
  exact ⟨x,hxc,⟨fun v hv=>(hx v hv).1,hxi,hxs⟩,hxc.strictMonoOn_of_injOn_Ioo hclose.1 hxi,fun v hv=>(hx v hv).2⟩

end IGBlueprint.Lib.N28_2
