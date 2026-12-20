import IGBlueprint.Lib.N5_2ConnectedPrefix

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2

/-- If every proper point of a mapped local prefix belongs to the actual
simple original curve, then its endpoint belongs as well and the original
prefix is contained in the mapped prefix. The proper-point premise is
provided by the fixed buffered launch records. -/
theorem bounded_prefix_of_records {C D : Curve} (hC : C.Simple) {F : SphereMap}
    (hF : ContinuousOn F (closure half)) (hD : D.trace⊆closure half)
    (hstart : F D.start=C.start) {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) {U : Set Sph}
    (hpoint : ∀ r∈Ico 0 t,F (D.run r)∈C.trace)
    (hU : ∀ r∈Icc 0 t,F (D.run r)∈U) :
    ∃ s∈unitInterval,C.run s=F (D.run t) ∧ C.run '' Icc 0 s⊆U := by
  have hc : ContinuousOn (F ∘ D.run) unitInterval :=
    hF.comp (N17_2Window.continuous_run D).continuousOn (fun r hr=>hD ⟨r,hr,rfl⟩)
  have htI : t∈unitInterval := ⟨ht.1.le,ht.2⟩
  have htcl : t∈closure (Ico 0 t) := by rw [closure_Ico ht.1.ne]; exact ⟨ht.1.le,le_rfl⟩
  haveI : (𝓝[Ico 0 t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 htcl
  have hh : F (D.run t)∈C.trace := by
    have hlim := (hc t htI).tendsto.mono_left (nhdsWithin_mono _ (show Ico 0 t⊆unitInterval from fun r hr=>⟨hr.1,hr.2.le.trans ht.2⟩))
    exact (N4_1.isCompact_trace C).isClosed.mem_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun r hr=>hpoint r hr)
  obtain ⟨s,hs,hse⟩ := hh
  let E := (F ∘ D.run) '' Icc 0 t
  have hpre : IsPreconnected E := isPreconnected_Icc.image _ (hc.mono (fun r hr=>⟨hr.1,hr.2.trans ht.2⟩))
  have hsub : E⊆C.trace := by
    rintro _ ⟨r,hr,rfl⟩
    rcases hr.2.eq_or_lt with rfl|hr'
    · exact ⟨s,hs,hse⟩
    · exact hpoint r ⟨hr.1,hr'⟩
  have h0 : C.start∈E := ⟨0,⟨le_rfl,ht.1.le⟩,hstart⟩
  have hEnd : C.run s∈E := ⟨t,⟨ht.1.le,le_rfl⟩,hse.symm⟩
  have hp := prefix_subset_of_connected hC hpre hsub h0 hs hEnd
  refine ⟨s,hs,hse,hp.trans ?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact hU r hr

end IGBlueprint.Lib.N15_4
