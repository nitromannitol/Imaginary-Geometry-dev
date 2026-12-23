import IGBlueprint.Lib.N23_1ObserverChartBase
import IGBlueprint.Lib.N24_5Scale
import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N22_1FinCongr

/-! # Node 24.3: compact hulls and their normalized exterior charts

`Hull K` is a nontrivial locally connected continuum containing zero. `capOf K` is its real log
capacity, `F K` the plane form of the normalized exterior chart, `J K` its inverse. A trace of a
geometric ray is a hull, and the continuous injective image of a hull (fixing zero) is a hull. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.SphereRiemann (LocConn)
open IGBlueprint.Lib.N21_3 (chart puncDisc)

structure Hull (K : Set ℂ) : Prop where
  comp : IsCompact K
  zero : (0 : ℂ) ∈ K
  conn : IsConnected K
  nontriv : K.Nontrivial
  lc : LocConn K

/-- The log capacity. -/
def capOf (K : Set ℂ) : ℝ :=
  Classical.epsilon fun s => ∃ f, reciprocalDisk K s f ∧ ∀ z ∉ closure disc, f z = pole

def mapOf (K : Set ℂ) : SphereMap := exteriorInverse K (capOf K)

/-- The plane part of the exterior domain. -/
def ext (K : Set ℂ) : Set ℂ := pt ⁻¹' unboundedComp K

/-- The exterior chart. -/
def F (K : Set ℂ) (w : ℂ) : ℂ := chart (mapOf K) w

/-- Its inverse. -/
def J (K : Set ℂ) : ℂ → ℂ := localCoord (InverseOn (mapOf K) disc)

theorem closure_D : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero

theorem mem_punc {w : ℂ} : w ∈ (puncDisc : Set ℂ) ↔ ‖w‖ < 1 ∧ w ≠ 0 := by
  show w ∈ ball (0 : ℂ) 1 \ {0} ↔ _
  simp

namespace Hull
variable {K : Set ℂ} (h : Hull K)
include h

theorem isClosed_pt : IsClosed (pt '' K) := (h.comp.image OnePoint.continuous_coe).isClosed

theorem capOf_spec : ∃ f, reciprocalDisk K (capOf K) f ∧ ∀ z ∉ closure disc, f z = pole := by
  obtain ⟨s,f,hf,ho⟩ := N74_1Norm.exists_reciprocalDisk_of h.zero (h.comp.image OnePoint.continuous_coe)
    (h.conn.image _ OnePoint.continuous_coe.continuousOn) (h.nontriv.image OnePoint.coe_injective)
    (SphereRiemann.locallyConnectedSpace_of_locConn (HydroTrack.locConn_pt_image h.lc))
  exact Classical.epsilon_spec (p := fun s => ∃ f, reciprocalDisk K s f ∧ ∀ z ∉ closure disc, f z = pole) ⟨s,f,hf,ho⟩

theorem spec : reciprocalDisk K (capOf K) (mapOf K) :=
  (Classical.epsilon_spec h.capOf_spec).1

theorem out : ∀ z ∉ closure disc, mapOf K z = pole :=
  (Classical.epsilon_spec h.capOf_spec).2

theorem capOf_eq {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f) : capOf K = t := by
  have h1 := N24_5Ray.exp_le_of_reciprocalDisk h.zero h.spec hf
  have h2 := N24_5Ray.exp_le_of_reciprocalDisk h.zero hf h.spec
  rw [Real.exp_le_exp] at h1 h2
  linarith

/-- Every statement about the chart of a ray applies to a hull. -/
theorem exists_ray : ∃ e : PlaneRay, e.trace (capOf K) = K := by
  have hc : Cardinal.mk K ≤ Cardinal.mk (Iic (capOf K)) := by
    rw [Cardinal.mk_Iic_real, ← Cardinal.mk_complex]
    exact Cardinal.mk_set_le K
  obtain ⟨g⟩ := hc
  have : Nonempty K := ⟨⟨0,h.zero⟩⟩
  have hs := Function.invFun_surjective g.injective
  refine ⟨⟨0,0,fun t => if ht : t ≤ capOf K then ((Function.invFun g ⟨t,ht⟩ : K) : ℂ) else 0⟩,?_⟩
  ext z
  simp only [PlaneRay.trace,mem_insert_iff,mem_image,mem_Iic]
  constructor
  · rintro (rfl | ⟨t,ht,rfl⟩)
    · exact h.zero
    · simp only [ht,dite_true]
      exact (Function.invFun g ⟨t,ht⟩).2
  · intro hz
    obtain ⟨⟨t,ht⟩,hte⟩ := hs ⟨z,hz⟩
    refine Or.inr ⟨t,ht,?_⟩
    have ht' : t ≤ capOf K := ht
    simp only [ht',dite_true]
    exact congrArg Subtype.val hte

omit h in
theorem ray_eq {e : PlaneRay} (he : e.trace (capOf K) = K) :
    e.inv (capOf K) = mapOf K ∧ e.exterior (capOf K) = ext K ∧ e.jCoord (capOf K) = J K := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [PlaneRay.inv,PlaneRay.exterior,PlaneRay.domain,PlaneRay.jCoord,PlaneRay.j,he,mapOf,ext,J]

theorem F_image : F K '' (puncDisc : Set ℂ) = ext K := by
  obtain ⟨e,he⟩ := h.exists_ray
  obtain ⟨h1,h2,-⟩ := ray_eq he
  have := N21_3.exterior_eq (e := e) (s := capOf K) (by rw [he,h1]; exact h.spec)
  rwa [h1,h2] at this

theorem F_mem {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) : F K w ∈ ext K :=
  h.F_image ▸ mem_image_of_mem _ hw

theorem J_F {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) : J K (F K w) = w := by
  obtain ⟨e,he⟩ := h.exists_ray
  obtain ⟨h1,-,h3⟩ := ray_eq he
  have := N21_3.jCoord_chart (e := e) (s := capOf K) (by rw [he,h1]; exact h.spec) hw
  rwa [h1,h3] at this

theorem J_mem {z : ℂ} (hz : z ∈ ext K) : J K z ∈ (puncDisc : Set ℂ) := by
  obtain ⟨e,he⟩ := h.exists_ray
  obtain ⟨h1,h2,h3⟩ := ray_eq he
  have := N21_3.jCoord_mem (e := e) (s := capOf K) (by rw [he,h1]; exact h.spec) (h2.symm ▸ hz)
  rwa [h3] at this

theorem F_J {z : ℂ} (hz : z ∈ ext K) : F K (J K z) = z := by
  obtain ⟨e,he⟩ := h.exists_ray
  obtain ⟨h1,h2,h3⟩ := ray_eq he
  have := N21_3.chart_jCoord (e := e) (s := capOf K) (by rw [he,h1]; exact h.spec) (h2.symm ▸ hz)
  rwa [h1,h3] at this

theorem isOpen_ext : IsOpen (ext K) :=
  h.spec.1.1.2.1.1.preimage OnePoint.continuous_coe

theorem J_diff : DifferentiableOn ℂ (J K) (ext K) := by
  obtain ⟨e,he⟩ := h.exists_ray
  obtain ⟨h1,h2,h3⟩ := ray_eq he
  have := N21_3.differentiableOn_jCoord (e := e) (s := capOf K) (by rw [he,h1]; exact h.spec)
  rwa [h2,h3] at this

theorem J_deriv {z : ℂ} (hz : z ∈ ext K) : HasDerivAt (J K) (deriv (F K) (J K z))⁻¹ z := by
  obtain ⟨e,he⟩ := h.exists_ray
  obtain ⟨h1,h2,h3⟩ := ray_eq he
  have := N21_3.hasDerivAt_jCoord (e := e) (s := capOf K) (by rw [he,h1]; exact h.spec) (h2.symm ▸ hz)
  rwa [h1,h3] at this

theorem F_diff : DifferentiableOn ℂ (F K) (puncDisc : Set ℂ) := (N21_3.isConformalBijection_chart h.spec).1

theorem F_inj : InjOn (F K) (puncDisc : Set ℂ) := (N21_3.isConformalBijection_chart h.spec).2.injOn

omit h in
theorem ext_disjoint {z : ℂ} (hz : z ∈ ext K) : z ∉ K := fun hK =>
  connectedComponentIn_subset _ _ hz ⟨z,hK,rfl⟩

omit h in
theorem ext_isComp : IsComp (pt '' K)ᶜ (unboundedComp K) :=
  ⟨pole,fun ⟨_,_,h0⟩ => OnePoint.coe_ne_infty _ h0,rfl⟩

theorem mapOf_circle {w : ℂ} (hw : ‖w‖ = 1) : mapOf K (pt w) ∈ pt '' K :=
  ArcNonconstancy.mapsTo_of_isComp h.isClosed_pt ext_isComp h.spec.1 ⟨w,by simpa [circle] using hw,rfl⟩

theorem mapOf_eq {w : ℂ} (hw : ‖w‖ ≤ 1) (h0 : w ≠ 0) : mapOf K (pt w) = pt (F K w) := by
  rcases hw.lt_or_eq with hl | he
  · exact N21_3.chart_spec h.spec (mem_punc.2 ⟨hl,h0⟩)
  · obtain ⟨z,-,hz⟩ := h.mapOf_circle he
    show _ = pt (value (mapOf K (pt w)))
    rw [← hz]; rfl

theorem F_circle {w : ℂ} (hw : ‖w‖ = 1) : F K w ∈ K := by
  obtain ⟨z,hz,he⟩ := h.mapOf_circle hw
  have h0 : w ≠ 0 := fun h0 => by rw [h0,norm_zero] at hw; exact zero_ne_one hw
  rw [h.mapOf_eq hw.le h0] at he
  rwa [← OnePoint.coe_injective he]

theorem F_cont : ContinuousOn (F K) (closedBall 0 1 \ {0}) := by
  intro w hw
  have hw1 : ‖w‖ ≤ 1 := by simpa using hw.1
  have h0 : w ≠ 0 := hw.2
  have h1 : ContinuousWithinAt (mapOf K ∘ pt) (closedBall 0 1 \ {0}) w := by
    have hc := h.spec.1.2 (pt w) (OnePoint.continuous_coe.closure_preimage_subset disc |>.trans subset_rfl
      <| by
        show w ∈ closure (pt ⁻¹' disc)
        rw [show pt ⁻¹' disc = D from OnePoint.coe_injective.preimage_image D,closure_D]
        exact hw.1)
    refine hc.comp OnePoint.continuous_coe.continuousWithinAt fun v hv => ?_
    refine OnePoint.continuous_coe.closure_preimage_subset disc ?_
    show v ∈ closure (pt ⁻¹' disc)
    rw [show pt ⁻¹' disc = D from OnePoint.coe_injective.preimage_image D,closure_D]
    exact hv.1
  unfold ContinuousWithinAt at h1 ⊢
  rw [Function.comp_apply,h.mapOf_eq hw1 h0] at h1
  have h2 : Tendsto (pt ∘ F K) (𝓝[closedBall 0 1 \ {0}] w) (𝓝 (pt (F K w))) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact h.mapOf_eq (by simpa using hv.1) hv.2
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h2

theorem F_est {w : ℂ} (hw : ‖w‖ ≤ 1) (h0 : w ≠ 0) :
    ‖F K w - (Real.exp (capOf K) : ℂ)/w‖ ≤ 5*Real.exp (capOf K) :=
  (KoebeAreaBound.exterior_estimates h.spec h.zero).2 w (by rw [closure_D]; simpa using hw) h0

theorem F_ne {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) : F K w ≠ 0 := N21_3.chart_ne_zero h.spec h.zero hw

theorem deriv_F_ne {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) : deriv (F K) w ≠ 0 := by
  have h1 := h.J_deriv (h.F_mem hw)
  rw [h.J_F hw] at h1
  have h2 : HasDerivAt (F K) (deriv (F K) w) w :=
    ((h.F_diff w hw).differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hw)).hasDerivAt
  have h3 := h1.comp w h2
  intro h4
  rw [h4,mul_zero] at h3
  have h5 : HasDerivAt (J K ∘ F K) 1 w := (hasDerivAt_id w).congr_of_eventuallyEq
    (eventuallyEq_of_mem (N21_3.isOpen_puncDisc.mem_nhds hw) fun v hv => h.J_F hv)
  exact zero_ne_one (h3.unique h5)

/-- Points of the exterior near the hull are read near the circle. -/
theorem J_near {ρ : ℝ} (hρ : ρ < 1) : ∃ ε > 0, ∀ z ∈ ext K, (∃ y ∈ K, dist z y < ε) → ρ < ‖J K z‖ := by
  have hc := N21_3.isClosed_chart_image h.spec hρ
  have hd : Disjoint K (chart (mapOf K) '' (closedBall 0 ρ \ {0})) := by
    rw [disjoint_left]
    rintro _ hz ⟨w,hw,rfl⟩
    have hw1 : ‖w‖ ≤ ρ := by simpa using hw.1
    exact ext_disjoint (h.F_mem (mem_punc.2 ⟨hw1.trans_lt hρ,hw.2⟩)) hz
  obtain ⟨ε,hε,hd'⟩ := hd.exists_thickenings h.comp hc
  refine ⟨ε,hε,fun z hz ⟨y,hy,hzy⟩ => ?_⟩
  by_contra! hle
  refine hd'.le_bot ⟨mem_thickening_iff.2 ⟨y,hy,hzy⟩,self_subset_thickening hε _ ?_⟩
  exact ⟨J K z,⟨by simpa using hle,(mem_punc.1 (h.J_mem hz)).2⟩,h.F_J hz⟩

theorem image {f : ℂ → ℂ} (hf : ContinuousOn f K) (hi : InjOn f K) (h0 : f 0 = 0) : Hull (f '' K) where
  comp := h.comp.image_of_continuousOn hf
  zero := ⟨0,h.zero,h0⟩
  conn := h.conn.image _ hf
  nontriv := h.nontriv.image_of_injOn hi
  lc := by
    have : LocallyConnectedSpace K := SphereRiemann.locallyConnectedSpace_of_locConn h.lc
    have : CompactSpace K := isCompact_iff_compactSpace.1 h.comp
    have h1 := InteractingSLE.locallyConnectedSpace_range (continuousOn_iff_continuous_domRestrict.1 hf)
    rw [range_domRestrict] at h1
    exact @SphereRiemann.locConn_of_locallyConnectedSpace _ _ _ h1

end Hull

/-! ### Traces are hulls -/

theorem nontrivial_of_reciprocal {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f)
    (h0 : (0 : ℂ) ∈ K) : K.Nontrivial := by
  by_contra hn
  rw [not_nontrivial_iff] at hn
  have htr : K = {0} := hn.eq_singleton_of_mem h0
  subst htr
  have hcl : IsClosed (pt '' ({0} : Set ℂ)) := by rw [image_singleton]; exact isClosed_singleton
  have hU : IsComp (pt '' {0})ᶜ (unboundedComp {0}) :=
    ⟨pole,fun ⟨_,_,h0⟩ => OnePoint.coe_ne_infty _ h0,rfl⟩
  have hm := ArcNonconstancy.mapsTo_of_isComp hcl hU hf.1
  refine ArcNonconstancy.not_const_on_arc hf.1 zero_lt_one (pt 0) fun t _ => ?_
  obtain ⟨z,hz,hzt⟩ := hm (SectorSeparation.cpt_mem_unitCircle t)
  rw [← hzt,mem_singleton_iff.1 hz]

/-- The trace is one continuous image of an interval. -/
theorem trace_param {e : PlaneRay} {s : ℝ} (h0 : Tendsto e.η atBot (𝓝 0)) (hc : ContinuousOn e.η (Iic s)) :
    ∃ γ : ℝ≥0 → ℂ, Continuous γ ∧ γ '' Icc 0 1 = e.trace s := by
  let γ : ℝ≥0 → ℂ := fun u => if u = 0 then 0 else e.η (min s (s + Real.log u))
  have hg0 : γ 0 = 0 := by simp [γ]
  have hη : Continuous fun x : ℝ => e.η (min s x) :=
    continuousOn_univ.1 (hc.comp (continuous_const.min continuous_id).continuousOn fun x _ => min_le_left s x)
  refine ⟨γ,continuous_iff_continuousAt.2 fun u => ?_,?_⟩
  · rcases eq_or_ne u 0 with rfl | hu
    · unfold ContinuousAt
      rw [hg0]
      have h1 : Tendsto (fun u : ℝ≥0 => min s (s + Real.log u)) (𝓝[≠] 0) atBot := by
        refine tendsto_atBot_mono (fun u => min_le_right _ _) (tendsto_atBot_add_const_left _ s ?_)
        refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩)
        · exact (NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 hu)
      have h2 : Tendsto γ (𝓝[≠] 0) (𝓝 0) := by
        refine (h0.comp h1).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (ite_eq_right hu).symm
      rw [← nhdsNE_sup_pure (0 : ℝ≥0)]
      exact h2.sup (by rw [tendsto_pure_left]; intro s hs; rw [hg0]; exact mem_of_mem_nhds hs)
    · have h1 : ContinuousAt (fun u : ℝ≥0 => e.η (min s (s + Real.log u))) u := by
        refine hη.continuousAt.comp (f := fun u : ℝ≥0 => s + Real.log u) ?_
        exact continuousAt_const.add ((Real.continuousAt_log (NNReal.coe_ne_zero.2 hu)).comp
          NNReal.continuous_coe.continuousAt)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hu] with v hv
      exact (ite_eq_right hv).symm
  · ext z
    simp only [PlaneRay.trace,mem_insert_iff,mem_image,mem_Iic]
    constructor
    · rintro ⟨u,-,rfl⟩
      by_cases hu : u = 0
      · exact Or.inl (by simp [γ,hu])
      · exact Or.inr ⟨_,min_le_left s (s+Real.log u),(ite_eq_right hu).symm⟩
    · rintro (rfl | ⟨r,hr,rfl⟩)
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,hg0⟩
      · have hv : ((Real.exp (r-s)).toNNReal : ℝ) = Real.exp (r-s) := Real.coe_toNNReal _ (Real.exp_pos _).le
        refine ⟨(Real.exp (r-s)).toNNReal,⟨bot_le,?_⟩,?_⟩
        · rw [← NNReal.coe_le_coe,hv]
          exact Real.exp_le_one_iff.2 (by linarith)
        · have h2 : (Real.exp (r-s)).toNNReal ≠ 0 := by
            rw [ne_eq,← NNReal.coe_eq_zero,hv]; exact (Real.exp_pos _).ne'
          simp only [γ,h2,ite_false]
          rw [hv,Real.log_exp,min_eq_right (by linarith)]
          congr 1; ring

theorem hull_trace {e : PlaneRay} {T s : ℝ} (hg : e.geometricTo T) (hs : s ≤ T) : Hull (e.trace s) := by
  obtain ⟨γ,hγ,hi⟩ := trace_param hg.1 (hg.2.2.1.mono (Iic_subset_Iic.2 hs))
  exact ⟨hi ▸ HydroTrack.isCompact_track hγ 1,mem_insert _ _,hi ▸ HydroTrack.isConnected_track hγ 1,
    nontrivial_of_reciprocal (hg.2.2.2 s hs).2.1.1 (mem_insert _ _),hi ▸ HydroTrack.locConn_track hγ 1⟩

theorem capOf_trace {e : PlaneRay} {T s : ℝ} (hg : e.geometricTo T) (hs : s ≤ T) : capOf (e.trace s) = s :=
  (hull_trace hg hs).capOf_eq (hg.2.2.2 s hs).2.1.1

theorem mapOf_trace {e : PlaneRay} {T s : ℝ} (hg : e.geometricTo T) (hs : s ≤ T) :
    mapOf (e.trace s) = e.inv s := by
  rw [mapOf,capOf_trace hg hs]; rfl

end IGBlueprint.Lib.N24_3Fin
