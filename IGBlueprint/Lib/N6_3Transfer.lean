import IGBlueprint.Lib.N5_2BankTransfer

/-!
# Node 6.3: the precontact transfer keeps the whole earlier trace

IG.tex 2400-2401: "This is `B` through contact by the precontact comparison of Lemma equalrecord."

Node 5.2 transfers a first bank hit of the pocket-chart line `L` to the ambient line `B`
(`N5_2.prefix_transfer_at_limit`), remembering only that the earlier part of `B` stays in the
pocket. Its proof shows more: every earlier point of `B` is the chart image of an earlier point
of `L` (`prefix_subset_of_connected`). Node 6.3 needs this to confine the earlier real contacts
of `B` near its seed, since those of `L` are confined near the launch by the corridor lemma.

* **`prefix_transfer_trace`**: the same hypotheses as `N5_2.prefix_transfer_at_limit`; the hit
  time of `B` is matched and every earlier point of `B` is the chart image of an earlier point
  of `L`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N6_3Transfer
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N5_2

/-- **Precontact transfer with the whole earlier trace.** -/
theorem prefix_transfer_trace {Fset : Set {N : Nest // N.valid}}
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    {p : Pocket} {c b l : Curve} (hp : p.ofChord c) {x y : ℝ} (hx : x∈p.side.ray)
    (h0 : p.chart (realPt x)=realPt y) {w v : Word} (hw : w.ready) (hv : v.ready)
    (hb0 : b.start=pt 0) (hb : b.trace⊆closure half) (hbs : b.Simple)
    (hl0 : l.start=pt 0) (hl : l.trace⊆closure half) (hfin : pole∉l.trace)
    (hrec : ∀ N∈Fset,MapsTo (translate (y:ℂ)) (closure (onSphere N.val.outer.inside)) (onSphere p.dom∪p.base) →
      (⟨w,id,fun _=>0⟩ : Launch).segment N.val b =
      (⟨v,embedAt (InverseOn p.chart (closure half)) y x,
        fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+y))⟩ : Launch).segment N.val l)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) 1)
    (hbefore : ∀ r∈Ico 0 t,translate (x:ℂ) (l.run r)∈half∪p.side.physicalRay) :
    ∃ s∈unitInterval,b.run s=embedAt p.chart x y (l.run t) ∧
      ∀ r∈Ico 0 s,∃ u∈Ico 0 t,embedAt p.chart x y (l.run u)=b.run r := by
  let F := embedAt p.chart x y
  let A : Launch := ⟨v,embedAt (InverseOn p.chart (closure half)) y x,
        fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+y))⟩
  have hFc : ContinuousOn F (closure half) :=
    (N5_2.continuous_translate (-(y:ℂ))).comp_continuousOn ((pocket_chart hp).1.comp
      (N5_2.continuous_translate (x:ℂ)).continuousOn (translate_closure (by simp)))
  have hpoint (r : ℝ) (hr : r∈Ico 0 t) : F (l.run r)∈b.trace := by
    have hrI : r∈unitInterval := ⟨hr.1,hr.2.le.trans ht.2⟩
    obtain ⟨N,hN,hcover,hSafe⟩ := safe_prefix_buffer hF hp hx h0 hl hfin hrI
      (fun s hs=>hbefore s ⟨hs.1,hs.2.trans_lt hr.2⟩)
    have hAr : A.valid N.val := pocket_inverse_launch hp N.property hv h0 hSafe
    exact physical_point_of_common_record (q := 1) N.property hw hAr hb0 hb hl0 hl (hrec N hN hSafe)
      (inverse_buffer hp hSafe) hrI (fun s hs=>(hcover s hs).2)
  have hc : ContinuousOn (F ∘ l.run) (unitInterval : Set ℝ) :=
    hFc.comp (N17_2Window.continuous_run l).continuousOn (fun s hs=>hl ⟨s,hs,rfl⟩)
  have htI : t∈unitInterval := ⟨ht.1.le,ht.2⟩
  have htcl : t∈closure (Ico 0 t) := by rw [closure_Ico ht.1.ne]; exact ⟨ht.1.le,le_rfl⟩
  haveI : (𝓝[Ico 0 t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 htcl
  have hhit : F (l.run t)∈b.trace := by
    have hsubI : Ico 0 t⊆unitInterval := fun _ hs=>⟨hs.1,hs.2.le.trans ht.2⟩
    have hlim : Tendsto (F ∘ l.run) (𝓝[Ico 0 t] t) (𝓝 (F (l.run t))) :=
      (hc t htI).tendsto.mono_left (nhdsWithin_mono _ hsubI)
    apply (isCompact_trace b).isClosed.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hpoint r hr
  obtain ⟨s,hs,hst⟩ := hhit
  refine ⟨s,hs,hst,?_⟩
  let E := (F ∘ l.run) '' Icc 0 t
  have hpre : IsPreconnected E := isPreconnected_Icc.image _ (hc.mono (fun r hr=>⟨hr.1,hr.2.trans ht.2⟩))
  have hsub : E⊆b.trace := by
    rintro _ ⟨r,hr,rfl⟩
    rcases hr.2.eq_or_lt with rfl|hr'
    · exact ⟨s,hs,hst⟩
    · exact hpoint r ⟨hr.1,hr'⟩
  have hstart : b.start∈E := ⟨0,⟨le_rfl,ht.1.le⟩,by change F l.start=b.start; rw [hl0,hb0]; exact embedAt_zero h0⟩
  have hEnd : b.run s∈E := ⟨t,⟨ht.1.le,le_rfl⟩,hst.symm⟩
  have hP := prefix_subset_of_connected hbs hpre hsub hstart hs hEnd
  intro r hr
  obtain ⟨u,hu,he⟩ := hP ⟨r,⟨hr.1,hr.2.le⟩,rfl⟩
  change F (l.run u)=b.run r at he
  have hu' : u<t := lt_of_le_of_ne hu.2 (fun he' => by
    subst u
    exact hr.2.ne (hbs ⟨hr.1,hr.2.le.trans hs.2⟩ hs (he.symm.trans hst.symm)))
  exact ⟨u,⟨hu.1,hu'⟩,he⟩

end IGBlueprint.Lib.N6_3Transfer
