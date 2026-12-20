import IGBlueprint.Lib.N30_1BankChartExtension

/-! Between exceptional contact times a compact simple traversal can
be lifted continuously to the closed old prime-end chart. At regular
contacts both neighboring visits select the same retained side.
After extending across those contacts, the finite fiber argument
gives the two endpoint lifts without imposing a regularity condition
at the endpoints themselves. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1BlockLift

/-- A block whose interior visit times are dense and whose internal
contacts approach a retained side has a continuous injective lift
through the old chart, including both possibly exceptional ends. -/
theorem exists_lift_of_visit_block {A O : Set ℂ} {F : SphereMap}
    (hF : Extended F (pt '' O) (pt '' A))
    (hAc : IsCompact (closure A)) (hOc : IsCompact (closure O))
    (hfin : ∀ p ∈ frontier A, (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite)
    {w : ℝ → ℂ} {s t : ℝ} (hst : s < t)
    (hwc : ContinuousOn w (Icc s t)) (hwi : InjOn w (Icc s t))
    (hdense : Icc s t ⊆ closure (Ioo s t ∩ w ⁻¹' A))
    (hreg : ∀ τ ∈ Ioo s t, w τ ∉ A →
      ∃ x ∈ frontier O, (localCoord F) x = w τ ∧
        ∃ E : ℂ ≃ₜ ℂ, E 0 = (localCoord F) x ∧ E '' (H ∩ D) ⊆ A ∧
          (∀ᶠ z in 𝓝[O] x, (localCoord F) z ∈ E '' (H ∩ D)) ∧
          ∀ᶠ v in 𝓝[Ioo s t ∩ w ⁻¹' A] τ, w v ∈ E '' (H ∩ D)) :
    ∃ u : ℝ → ℂ, ContinuousOn u (Icc s t) ∧ MapsTo u (Icc s t) (closure O) ∧
      EqOn ((localCoord F) ∘ u) w (Icc s t) ∧ InjOn u (Icc s t) ∧
      MapsTo u (Ioo s t ∩ w ⁻¹' A) O := by
  let T := Ioo s t ∩ w ⁻¹' A
  let f := localCoord F
  have hT : T ⊆ Icc s t := inter_subset_left.trans Ioo_subset_Icc_self
  have hTcl : closure T = Icc s t := (closure_minimal hT isClosed_Icc).antisymm hdense
  have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
  have hAo := OnePoint.isOpen_image_coe.1 hF.1.2.1.1
  obtain ⟨-,hfc,hfb,hfd⟩ := N30_1Chart.coordinate_data hF hAc
  let C := QuantumZipper.CA.univalentOPH hOo hfd hfb.injOn
  let g := C.symm
  have hCA : C.target = A := hfb.image_eq
  have hgc : ContinuousOn g A := hCA ▸ C.symm.continuousOn
  have hgO : MapsTo g A O := fun z hz => C.map_target (hCA.symm ▸ hz)
  have hfg : EqOn (f ∘ g) id A := fun z hz => C.right_inv (hCA.symm ▸ hz)
  have hgf : EqOn (g ∘ f) id O := fun z hz => C.left_inv hz
  let v := g ∘ w
  have hvO : MapsTo v T O := fun z hz => hgO hz.2
  have hvc : ContinuousOn v T := hgc.comp (hwc.mono hT) inter_subset_right
  have hEq : EqOn (f ∘ v) w T := fun z hz => hfg hz.2
  have hwp : MapsTo w (Icc s t) (closure A) := by
    intro z hz
    have hz' : z ∈ closure T := hTcl.symm ▸ hz
    exact closure_mono (image_subset_iff.2 (fun _ ht => ht.2))
      (((hwc z hz).mono hT).mem_closure_image hz')
  have hlim (τ : ℝ) (hτ : τ ∈ Ioo s t) : ∃ y, Tendsto v (𝓝[T] τ) (𝓝 y) := by
    by_cases hτA : w τ ∈ A
    · have ht := (hgc (w τ) hτA).continuousAt (hAo.mem_nhds hτA)
      exact ⟨g (w τ),ht.tendsto.comp ((hwc τ (Ioo_subset_Icc_self hτ)).mono hT).tendsto⟩
    · obtain ⟨x,hx,hxEq,E,hE0,hEs,hEapp,hvisit⟩ := hreg τ hτ hτA
      have hfin' : (closure O ∩ f ⁻¹' {f x}).Finite :=
        N30_1BankChartExtension.finite_closed_fiber hF hAc hfin
          (show localCoord F x ∈ closure A from hxEq.symm ▸ hwp (Ioo_subset_Icc_self hτ))
      have ht := N30_1HalfDiskLift.tendsto_inverse_halfDisk hOc (frontier_subset_closure hx)
        hfc hfb.mapsTo hgc hgO hfg hgf hfin' E hE0 hEs hEapp
      have hwlim : Tendsto w (𝓝[T] τ) (𝓝 (E 0)) := by
        rw [hE0,hxEq]
        exact ((hwc τ (Ioo_subset_Icc_self hτ)).mono hT).tendsto
      exact ⟨x,N30_1HalfDiskLift.tendsto_lift_of_retained_side E ht hwlim hvisit⟩
  obtain ⟨u0,hu0c,hu0m,hu0Eq,hu0i,hu0ext⟩ :=
    N30_1HalfDiskLift.exists_lift_on_subset_closure (Ioo_subset_Icc_self.trans hdense)
      isClosed_closure (hvO.mono_right subset_closure) hvc hfc (hTcl.symm ▸ hwc)
      hEq hlim (hwi.mono Ioo_subset_Icc_self)
  have hcl : closure (Ioo s t) = Icc s t := closure_Ioo hst.ne
  have hEnd (τ : ℝ) (hτ : τ ∈ closure (Ioo s t)) :
      ∃ y, Tendsto u0 (𝓝[Ioo s t] τ) (𝓝 y) := by
    have hτ' : τ ∈ Icc s t := hcl ▸ hτ
    have hlim' : Tendsto (f ∘ u0) (𝓝[Ioo s t] τ) (𝓝 (w τ)) :=
      ((hwc τ hτ').mono Ioo_subset_Icc_self).tendsto.congr'
        (Filter.EventuallyEq.symm (mem_of_superset self_mem_nhdsWithin hu0Eq))
    obtain ⟨y,hy,he,hyt⟩ := N30_1Lift.tendsto_lift (convex_Ioo s t) hτ hOc hu0m hu0c
      hfc hlim' (N30_1BankChartExtension.finite_closed_fiber hF hAc hfin (hwp hτ'))
    exact ⟨y,hyt⟩
  obtain ⟨u,huc,hum,huEq,hui,huext⟩ := N30_1HalfDiskLift.exists_closed_lift
    isClosed_closure hu0m hu0c hfc (hcl.symm ▸ hwc) hu0Eq hEnd (hcl.symm ▸ hwi)
  rw [hcl] at huc hum huEq hui
  refine ⟨u,huc,hum,huEq,hui,fun τ hτ => ?_⟩
  rw [huext hτ.1,hu0ext hτ]
  exact hvO hτ

end IGBlueprint.Lib.N30_1BlockLift
