import IGBlueprint.Lib.N4_1CapAnchor
import IGBlueprint.Lib.N4_1CapFill
import IGBlueprint.Lib.N30_1Chart

/-! A conformal chart on the closed cap sends it to a filled bounded
cap, whenever it preserves the order on the real base. -/
set_option autoImplicit false
noncomputable section
open Set Topology Complex Bornology
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

private theorem cap_image_fill_jordan {C : Cap} (hC : C.valid) {f : ℂ → ℂ}
    (hfc : ContinuousOn f (closure (points C.inside)))
    (hfi : InjOn f (closure (points C.inside)))
    (hfd : DifferentiableOn ℂ f (points C.inside))
    (hfH : MapsTo f (points C.inside) H)
    (hfedge : ∀ z, pt z ∈ C.edge.openTrace → f z ∈ H)
    (hflat : ∀ x ∈ C.flat, f (x : ℂ) = ((f x).re : ℂ))
    (hmono : StrictMonoOn (fun x : ℝ => (f x).re) C.flat) :
    (fillH (f '' closure (points C.inside)) = f '' closure (points C.inside) ∩ H) ∧
      LQGMetric.JordanMap.IsJordanCurve (frontier (f '' points C.inside)) := by
  let U := points C.inside
  let D := f '' U
  have hUcpt : IsCompact (closure U) := isCompact_closure_cap hC
  have hDo : IsOpen D := QuantumZipper.CA.isOpen_image_of_injOn' C.inside.isOpen hfd (hfi.mono subset_closure)
  have hUc : IsConnected U := by
    let _ : SimplyConnectedSpace U := cap_simplyConnected hC
    exact isConnected_iff_connectedSpace.2 inferInstance
  have hDc : IsConnected D := hUc.image _ hfd.continuousOn
  have hcl : closure D = f '' closure U :=
    (closure_minimal (image_mono subset_closure) (hUcpt.image_of_continuousOn hfc).isClosed).antisymm hfc.image_closure
  have hDb : IsBounded D := (hUcpt.image_of_continuousOn hfc).isBounded.subset (image_mono subset_closure)
  have hfr : frontier D = f '' frontier U := by
    have hUo : IsOpen U := C.inside.isOpen
    rw [hDo.frontier_eq,hcl,hUo.frontier_eq]
    exact (hfi.image_sdiff_subset (t := U) subset_closure).symm
  let γ := value ∘ C.edge.run
  have hγpt : ∀ t ∈ unitInterval, pt (γ t) = C.edge.run t := by
    intro t ht
    have hp : C.edge.run t ≠ pole := fun he => cap_edge_finite hC ⟨t,ht,he⟩
    rcases he : C.edge.run t with _ | z
    · exact absurd he hp
    · change pt (value (C.edge.run t)) = OnePoint.some z
      rw [he]
      rfl
  have hγc : ContinuousOn γ unitInterval := by
    intro t ht
    have hc : ContinuousAt value (C.edge.run t) := by
      rw [← hγpt t ht]
      exact N1_1.continuousAt_value _
    exact hc.comp_continuousWithinAt (N1_2.continuousOn_run C.edge t ht)
  have hγi : InjOn γ unitInterval := by
    intro s hs t ht he
    exact hC.2.2.1.1.1 hs ht (by rw [← hγpt s hs,← hγpt t ht,he])
  have hγtrace : C.edge.trace = pt '' (γ '' unitInterval) := by
    rw [image_image]
    exact (EqOn.image_eq (fun t ht => hγpt t ht)).symm
  have frU : frontier U = γ '' unitInterval ∪ ofReal '' C.flat := by
    apply (OnePoint.coe_injective (X := ℂ)).image_injective
    change pt '' frontier U = pt '' (γ '' unitInterval ∪ ofReal '' C.flat)
    have hUo : IsOpen U := C.inside.isOpen
    rw [← N30_1Chart.frontier_pt_image hUo hUcpt]
    change frontier (onSphere C.inside) = _
    rw [frontier_of_valid hC,hγtrace,image_union,image_image,image_image]
    rfl
  have hγsub : γ '' unitInterval ⊆ closure U := by
    intro z hz
    apply frontier_subset_closure
    rw [frU]
    exact Or.inl hz
  have hflatSub : ofReal '' C.flat ⊆ closure U := by
    intro z hz
    apply frontier_subset_closure
    rw [frU]
    exact Or.inr hz
  let u := f ∘ γ
  let a := (f (C.l : ℂ)).re
  let b := (f (C.r : ℂ)).re
  have hlr : C.l < C.r := hC.1.trans hC.2.1
  have hl : C.l ∈ C.flat := left_mem_Icc.2 hlr.le
  have hr : C.r ∈ C.flat := right_mem_Icc.2 hlr.le
  have hab : a < b := hmono hl hr hlr
  have hγ0 : γ 0 = (C.l : ℂ) := OnePoint.coe_injective ((hγpt 0 unitInterval.zero_mem).trans hC.2.2.2.1)
  have hγ1 : γ 1 = (C.r : ℂ) := OnePoint.coe_injective ((hγpt 1 unitInterval.one_mem).trans hC.2.2.2.2.1)
  have hu0 : u 0 = (a : ℂ) := by rw [show u 0 = f (γ 0) from rfl,hγ0,hflat _ hl]
  have hu1 : u 1 = (b : ℂ) := by rw [show u 1 = f (γ 1) from rfl,hγ1,hflat _ hr]
  have huH : ∀ t ∈ Ioo (0 : ℝ) 1, u t ∈ H := by
    intro t ht
    apply hfedge
    exact ⟨t,ht,(hγpt t (Ioo_subset_Icc_self ht)).symm⟩
  have huc : ContinuousOn u unitInterval := hfc.comp hγc fun t ht => hγsub ⟨t,ht,rfl⟩
  have hui : InjOn u unitInterval := hfi.comp hγi fun t ht => hγsub ⟨t,ht,rfl⟩
  have hbase : f '' (ofReal '' C.flat) = ofReal '' Icc a b := by
    have hc : ContinuousOn (fun x : ℝ => (f x).re) C.flat :=
      continuous_re.continuousOn.comp (hfc.comp continuous_ofReal.continuousOn fun x hx => hflatSub ⟨x,hx,rfl⟩) (mapsTo_univ _ _)
    rw [image_image]
    have he : EqOn (f ∘ ofReal) (fun x : ℝ => ((f x).re : ℂ)) C.flat := hflat
    change (f ∘ ofReal) '' C.flat = _
    rw [he.image_eq]
    change (ofReal ∘ fun x : ℝ => (f x).re) '' C.flat = _
    calc
      _ = ofReal '' ((fun x : ℝ => (f x).re) '' C.flat) := (image_image ofReal (fun x : ℝ => (f x).re) C.flat).symm
      _ = _ := congrArg (fun S : Set ℝ => ofReal '' S) (hc.image_Icc_of_monotoneOn hlr.le hmono.monotoneOn)
  have hJ : frontier D = u '' unitInterval ∪ ofReal '' Icc a b := by
    rw [hfr,frU,image_union,hbase,image_image]
    rfl
  have hReal : ∀ z ∈ u '' unitInterval, z.im = 0 → z = (a : ℂ) ∨ z = (b : ℂ) := by
    rintro z ⟨t,ht,rfl⟩ hz
    rcases ht.1.eq_or_lt with h|h
    · exact Or.inl (by rw [← h,hu0])
    rcases ht.2.eq_or_lt with h'|h'
    · exact Or.inr (by rw [h',hu1])
    · exact absurd hz (ne_of_gt (huH t ⟨h,h'⟩))
  have hJordan : LQGMetric.JordanMap.IsJordanCurve (frontier D) := by
    rw [hJ,← Sec6.image_segPath_ofReal hab.le]
    exact Sec7.isJordanCurve_image_union huc (Sec6.continuous_segPath _ _).continuousOn hui
      (Sec6.injOn_segPath (ofReal_injective.ne hab.ne))
      (by rw [hu0,Sec6.segPath_zero]) (by rw [hu1,Sec6.segPath_one]) (by
        rw [Sec6.image_segPath_ofReal hab.le]
        rintro z ⟨hz,⟨x,hx,rfl⟩⟩
        rcases hReal _ hz (ofReal_im x) with h|h
        · left; exact h.trans hu0.symm
        · right; exact h.trans hu1.symm)
  have hJR : ∀ x : ℝ, (x : ℂ) ∈ frontier D ↔ x ∈ Icc a b := by
    intro x
    rw [hJ]
    constructor
    · rintro (h|⟨y,hy,he⟩)
      · rcases hReal _ h (ofReal_im x) with he|he
        · rw [ofReal_injective he]; exact left_mem_Icc.2 hab.le
        · rw [ofReal_injective he]; exact right_mem_Icc.2 hab.le
      · exact ofReal_injective he ▸ hy
    · exact fun h => Or.inr ⟨x,h,rfl⟩
  refine ⟨?_,hJordan⟩
  rw [← hcl]
  exact fillH_closure_of_jordan_frontier hDo hDc hDb hfH.image_subset hJordan hJR


theorem cap_image_fill {C : Cap} (hC : C.valid) {f : ℂ → ℂ}
    (hfc : ContinuousOn f (closure (points C.inside)))
    (hfi : InjOn f (closure (points C.inside)))
    (hfd : DifferentiableOn ℂ f (points C.inside))
    (hfH : MapsTo f (points C.inside) H)
    (hfedge : ∀ z, pt z ∈ C.edge.openTrace → f z ∈ H)
    (hflat : ∀ x ∈ C.flat, f (x : ℂ) = ((f x).re : ℂ))
    (hmono : StrictMonoOn (fun x : ℝ => (f x).re) C.flat) :
    fillH (f '' closure (points C.inside)) = f '' closure (points C.inside) ∩ H :=
  (cap_image_fill_jordan hC hfc hfi hfd hfH hfedge hflat hmono).1

theorem cap_image_jordan {C : Cap} (hC : C.valid) {f : ℂ → ℂ}
    (hfc : ContinuousOn f (closure (points C.inside)))
    (hfi : InjOn f (closure (points C.inside)))
    (hfd : DifferentiableOn ℂ f (points C.inside))
    (hfH : MapsTo f (points C.inside) H)
    (hfedge : ∀ z, pt z ∈ C.edge.openTrace → f z ∈ H)
    (hflat : ∀ x ∈ C.flat, f (x : ℂ) = ((f x).re : ℂ))
    (hmono : StrictMonoOn (fun x : ℝ => (f x).re) C.flat) :
    LQGMetric.JordanMap.IsJordanCurve (frontier (f '' points C.inside)) :=
  (cap_image_fill_jordan hC hfc hfi hfd hfH hfedge hflat hmono).2

end IGBlueprint.Lib.N4_1
