import IGBlueprint.Lib.N5_2PocketBufferSelection
import IGBlueprint.Lib.N5_2PocketInverse
import IGBlueprint.Lib.N5_2SegmentTransfer
import IGBlueprint.Lib.N5_2ConnectedPrefix

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L

private theorem translate_back (a : ℂ) (z : Sph) : translate (-a) (translate a z)=z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt (z+a+ -a)=pt z
    rw [add_neg_cancel_right]

/-- A finite compact initial arc in the genuine local region selects a
fixed physical nest with its entire image strictly before the edge. -/
theorem safe_prefix_buffer {Fset : Set {N : Nest // N.valid}}
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    {p : Pocket} {c l : Curve} (hp : p.ofChord c) {x y : ℝ} (hx : x∈p.side.ray)
    (h0 : p.chart (realPt x)=realPt y) (hl : l.trace⊆closure half) (hfin : pole∉l.trace)
    {t : ℝ} (ht : t∈unitInterval)
    (hbefore : ∀ r∈Icc 0 t,translate (x:ℂ) (l.run r)∈half∪p.side.physicalRay) :
    let F := embedAt p.chart x y
    ∃ N∈Fset,(∀ r∈Icc 0 t,F (l.run r)∈closure (onSphere N.val.inner.inside)\N.val.inner.edge.trace) ∧
      MapsTo (translate (y:ℂ)) (closure (onSphere N.val.outer.inside)) (onSphere p.dom∪p.base) := by
  intro F
  let K := value '' (l.run '' Icc 0 t)
  have hsub : l.run '' Icc 0 t⊆l.trace := image_mono (fun s hs=>⟨hs.1,hs.2.trans ht.2⟩)
  have hK : IsCompact K := (isCompact_Icc.image (N17_2Window.continuous_run l)).image_of_continuousOn
    (fun z hz=>(N4_5.continuousAt_value (fun he=>hfin (he ▸ hsub hz))).continuousWithinAt)
  have hpt (z : Sph) (hz : z∈l.run '' Icc 0 t) : pt (value z)=z :=
    N17_2Chart.pt_value (fun he=>hfin (he ▸ hsub hz))
  have hKH : K⊆QuantumZipper.Hbar := by
    rintro _ ⟨z,hz,rfl⟩
    apply N1_1.mem_closure_half
    rw [hpt z hz]
    exact hl (hsub hz)
  have hbase : ∀ z∈K,z.im=0 → z.re+x∈p.side.ray := by
    rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩ hz
    have he := hpt _ ⟨s,hs,rfl⟩
    have h := hbefore s ⟨hs.1,hs.2⟩
    rw [←he] at h
    have he' : translate (x:ℂ) (pt (value (l.run s)))=realPt ((value (l.run s)).re+x) := by
      change pt (value (l.run s)+(x:ℂ))=pt (((value (l.run s)).re+x:ℝ):ℂ)
      congr 1
      apply Complex.ext <;> simp [hz]
    rw [he'] at h
    rcases h with h|⟨a,ha,he⟩
    · exact ((N4_5B.realPt_mem_frontier _).2 h).elim
    · have he := Complex.ofReal_injective (OnePoint.coe_injective he)
      exact he ▸ ha
  obtain ⟨N,hN,hcover,hSafe⟩ := select_pocket_buffer hF hp hx h0 hK hKH hbase
  refine ⟨N,hN,?_,hSafe⟩
  intro r hr
  exact hcover ⟨l.run r,⟨value (l.run r),⟨l.run r,⟨r,hr,rfl⟩,rfl⟩,hpt _ ⟨r,hr,rfl⟩⟩,rfl⟩

/-- The two centered coordinates are inverse on each buffered cap. -/
theorem inverse_buffer {p : Pocket} {c : Curve} (hp : p.ofChord c) {x y : ℝ} {N : Nest}
    (hSafe : MapsTo (translate (y:ℂ)) (closure (onSphere N.outer.inside)) (onSphere p.dom∪p.base))
    (z : Sph) (hz : z∈closure (onSphere N.outer.inside)) :
    embedAt p.chart x y (embedAt (InverseOn p.chart (closure half)) y x z)=z := by
  have hz' := hSafe hz
  have hzcl : translate (y:ℂ) z∈closure (onSphere p.dom) :=
    (union_subset subset_closure (N6_6Region.base_closure hp)) hz'
  have hzimg : translate (y:ℂ) z∈p.chart '' closure half := by rwa [N6_6Branch.closed_image hp]
  have hInv := (N14_1.inverseOn_spec hzimg).2
  show translate (-(y:ℂ)) (p.chart (translate (x:ℂ) (translate (-(x:ℂ)) (InverseOn p.chart (closure half) (translate (y:ℂ) z)))))=z
  rw [show translate (x:ℂ) (translate (-(x:ℂ)) (InverseOn p.chart (closure half) (translate (y:ℂ) z)))=InverseOn p.chart (closure half) (translate (y:ℂ) z) by simpa only [neg_neg] using translate_back (-(x:ℂ)) _,hInv,translate_back]

/-- The fixed buffered records determine the actual first arrival at
an open pocket bank. All preceding points of the ambient curve are
in the pocket or on its genuine base. -/
theorem prefix_transfer_at_limit {Fset : Set {N : Nest // N.valid}}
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
      ∀ r∈Ico 0 s,translate (y:ℂ) (b.run r)∈onSphere p.dom∪p.base := by
  let F := embedAt p.chart x y
  let A : Launch := ⟨v,embedAt (InverseOn p.chart (closure half)) y x,
        fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+y))⟩
  have hFc : ContinuousOn F (closure half) :=
    (N5_2.continuous_translate (-(y:ℂ))).comp_continuousOn ((pocket_chart hp).1.comp
      (N5_2.continuous_translate (x:ℂ)).continuousOn (translate_closure (by simp)))
  have hshift (z : Sph) : translate (y:ℂ) (F z)=p.chart (translate (x:ℂ) z) := by
    change translate (y:ℂ) (translate (-(y:ℂ)) (p.chart (translate (x:ℂ) z))) = _
    simpa only [neg_neg] using translate_back (-(y:ℂ)) (p.chart (translate (x:ℂ) z))
  have hsafe (r : ℝ) (hr : r∈Ico 0 t) : translate (y:ℂ) (F (l.run r))∈onSphere p.dom∪p.base := by
    rw [hshift]
    rcases hbefore r hr with h|h
    · exact Or.inl (by rw [←N9_8.image_half hp]; exact mem_image_of_mem _ h)
    · exact Or.inr (mem_image_of_mem _ h)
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
  rw [←he]
  exact hsafe u ⟨hu.1,hu'⟩

/-- A first open-bank hit transfers to the ambient path and has a safe preceding prefix. -/
theorem bank_transfer {Fset : Set {N : Nest // N.valid}}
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
    {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) (htbank : translate (x:ℂ) (l.run t)∈p.side.opp.physicalRay)
    (hbefore : ∀ r∈Ico 0 t,translate (x:ℂ) (l.run r)∈half∪p.side.physicalRay) :
    ∃ s∈unitInterval,translate (y:ℂ) (b.run s)∈bank p.chart p.side.opp ∧
      ∀ r∈Ico 0 s,translate (y:ℂ) (b.run r)∈onSphere p.dom∪p.base := by
  obtain ⟨s,hs,he,hbefore'⟩ := prefix_transfer_at_limit hF hp hx h0 hw hv hb0 hb hbs hl0 hl hfin hrec ht hbefore
  refine ⟨s,hs,?_,hbefore'⟩
  rw [he]
  change translate (y:ℂ) (translate (-(y:ℂ)) (p.chart (translate (x:ℂ) (l.run t))))∈bank p.chart p.side.opp
  rw [show translate (y:ℂ) (translate (-(y:ℂ)) (p.chart (translate (x:ℂ) (l.run t))))=p.chart (translate (x:ℂ) (l.run t)) by simpa only [neg_neg] using translate_back (-(y:ℂ)) _]
  exact mem_image_of_mem _ htbank

end IGBlueprint.Lib.N5_2
