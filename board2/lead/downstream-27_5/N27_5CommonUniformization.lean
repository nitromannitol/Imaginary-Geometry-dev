import IGBlueprint.Lib.N27_5RationalSquares
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.SphereRiemann

/-! The bounded polygonal component with two attached complete past
traces has a genuine extended disk uniformization. Local connectedness
of the pasts follows from their continuous compact representatives;
physical simplicity of the whole earlier histories is unnecessary. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical unitInterval
namespace IGBlueprint.Lib.N27_5CommonUniformization
open SphereRiemann (LocConn locallyConnectedSpace_of_locConn locConn_of_locallyConnectedSpace)
open N27_5RationalSquares

/-- Convex plane sets, including each closed rational square, are
locally connected in the precise set formulation. -/
theorem locConn_convex {V : Set ℂ} (hV : Convex ℝ V) : LocConn V := by
  intro z hz O hO
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.1 hO
  exact ⟨V∩ball z r,inter_subset_inter_right _ hs,
    (hV.inter (convex_ball _ _)).isPreconnected,
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds z hr))⟩

/-- A full continuous compact raw path has locally connected range,
by the quotient map from its connected locally connected interval. -/
theorem locConn_raw (P : RawCurve) : LocConn (range P) := by
  have hloc : LocConn (Icc (0:ℝ) 1) := by
    intro z hz O hO
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.1 hO
    exact ⟨Icc (0:ℝ) 1∩ball z r,inter_subset_inter_right _ hs,
      ((convex_Icc _ _).inter (convex_ball _ _)).isPreconnected,
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds z hr))⟩
  letI : LocallyConnectedSpace unitInterval := locallyConnectedSpace_of_locConn hloc
  let Q (t : unitInterval) : range P := ⟨P t,mem_range_self _⟩
  have hQ : Continuous Q := P.continuous.subtype_mk _
  have hS : Function.Surjective Q := by rintro ⟨_,t,rfl⟩;exact ⟨t,rfl⟩
  letI : LocallyConnectedSpace (range P) :=
    (Topology.IsQuotientMap.of_surjective_continuous hS hQ).isCoinducing.locallyConnectedSpace
  exact locConn_of_locallyConnectedSpace _

/-- The exterior of the unit disk is the inversion of the finite
closed disk, as an actual subset of the sphere. -/
theorem unit_exterior_image :
    SphereTopology.invertHomeo '' (pt '' closedBall (0:ℂ) 1)=discᶜ := by
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change invert (pt z)∉disc
    by_cases hn : z=0
    · rw [hn,SphereTopology.invert_pt_zero]
      exact fun ⟨w,_,he⟩=>OnePoint.coe_ne_infty w he
    · rw [SphereTopology.invert_pt_of_ne hn]
      rintro ⟨w,hw,he⟩
      have h := mem_ball_zero_iff.1 hw
      rw [OnePoint.coe_injective he,norm_inv] at h
      exact h.not_ge ((one_le_inv₀ (norm_pos_iff.2 hn)).2 (mem_closedBall_zero_iff.1 hz))
  · intro hx
    induction x using OnePoint.rec with
    | infty => exact ⟨pt 0,mem_image_of_mem pt (mem_closedBall_self zero_le_one),SphereTopology.invert_pt_zero⟩
    | coe z =>
      have hz : 1≤‖z‖ := le_of_not_gt (fun h=>hx (mem_image_of_mem pt (mem_ball_zero_iff.2 h)))
      have hz0 : z≠0 := norm_pos_iff.1 (zero_lt_one.trans_le hz)
      refine ⟨pt z⁻¹,mem_image_of_mem pt ?_,?_⟩
      · rw [mem_closedBall_zero_iff,norm_inv]
        exact (inv_le_one₀ (norm_pos_iff.2 hz0)).2 hz
      · change invert (pt z⁻¹)=pt z
        rw [SphereTopology.invert_pt_of_ne (inv_ne_zero hz0),inv_inv]

/-- A finite radius Euclidean disk has compact connected and locally
connected spherical exterior. -/
theorem ball_exterior (c : ℂ) {r : ℝ} (hr : 0<r) :
    let K := (pt '' ball c r)ᶜ
    IsCompact K ∧ IsConnected K ∧ LocConn K ∧ K.Nontrivial := by
  intro K
  let T := (HydroBdry.mulH (r:ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).trans (SphereRiemann.shiftH c)
  have hT : T '' disc=pt '' ball c r := by
    ext x
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      change pt ((r:ℂ)*w+c)∈pt '' ball c r
      refine mem_image_of_mem pt ?_
      rw [mem_ball,Complex.dist_eq,add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw) hr).trans_eq (mul_one r)
    · rintro ⟨w,hw,rfl⟩
      let v := (w-c)/(r:ℂ)
      have hv : v∈D := by
        rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
        apply (div_lt_iff₀ hr).2
        simpa [mem_ball,Complex.dist_eq] using hw
      refine ⟨pt v,mem_image_of_mem pt hv,?_⟩
      change pt ((r:ℂ)*v+c)=pt w
      congr 1
      unfold v
      rw [mul_comm,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'),sub_add_cancel]
  have hEq : K=T '' (SphereTopology.invertHomeo '' (pt '' closedBall (0:ℂ) 1)) := by
    rw [unit_exterior_image,T.image_compl,hT]
    rfl
  have hC := (isCompact_closedBall (0:ℂ) 1).image OnePoint.continuous_coe
  have hL := HydroTrack.locConn_pt_image (locConn_convex (convex_closedBall 0 1))
  have hConn := (convex_closedBall (0:ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one)
  refine ⟨hEq ▸ ((hC.image SphereTopology.invertHomeo.continuous).image T.continuous),
    hEq ▸ (((hConn.image pt OnePoint.continuous_coe.continuousOn).image _ SphereTopology.invertHomeo.continuous.continuousOn).image _ T.continuous.continuousOn),
    hEq ▸ ((hL.image_homeomorph SphereTopology.invertHomeo).image_homeomorph T),?_⟩
  have hp : pole∈K := fun ⟨w,_,hw⟩=>OnePoint.coe_ne_infty w hw
  have hz : pt (c+(r:ℂ))∈K := by
    rintro ⟨w,hw,he⟩
    have hh := OnePoint.coe_injective he
    rw [hh,mem_ball,Complex.dist_eq,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg hr.le] at hw
    exact lt_irrefl _ hw
  exact ⟨pole,hp,_,hz,(OnePoint.coe_ne_infty _).symm⟩

/-- The full sphere image of a finite union of rational closed squares
is compact and locally connected. -/
theorem square_union_local (I : Finset SquareIndex) :
    LocConn (pt '' closedUnion I) := by
  induction I using Finset.induction_on with
  | empty => intro x hx;simp [closedUnion] at hx
  | insert b I hb ih =>
    rw [closedUnion,Finset.set_biUnion_insert,image_union]
    exact HydroTrack.locConn_union
      ((isCompact_square b).image OnePoint.continuous_coe).isClosed
      ((isCompact_union I).image OnePoint.continuous_coe).isClosed
      (HydroTrack.locConn_pt_image (locConn_convex (convex_closed_square b))) ih

/-- The actual common component of a bounded disk cut by an attached
rational polygon and both complete compact histories has an extended
disk chart. The attachment assumption concerns the actual whole
closed obstacle; no approximation of the removed past is made. -/
theorem exists_common_chart (c : ℂ) {r : ℝ} (hr : 0<r)
    (I : Finset SquareIndex) (P Q : RawCurve)
    (hConn : IsConnected (((pt '' ball c r)ᶜ∪pt '' closedUnion I)∪range P∪range Q))
    {x : ℂ} (hx : x∈ball c r\(closedUnion I∪pt ⁻¹' range P∪pt ⁻¹' range Q)) :
    let S := connectedComponentIn (ball c r\(closedUnion I∪pt ⁻¹' range P∪pt ⁻¹' range Q)) x
    ∃ F,Extended F disc (pt '' S) := by
  intro S
  let K := ((pt '' ball c r)ᶜ∪pt '' closedUnion I)∪range P∪range Q
  obtain ⟨hExtC,_,hExtL,hExtN⟩ := ball_exterior c hr
  have hPoly := (isCompact_union I).image OnePoint.continuous_coe
  have hPC : IsCompact (range P) := isCompact_range P.continuous
  have hQC : IsCompact (range Q) := isCompact_range Q.continuous
  have hKc : IsCompact K := ((hExtC.union hPoly).union hPC).union hQC
  have hKL : LocConn K := HydroTrack.locConn_union
    ((hExtC.union hPoly).union hPC).isClosed hQC.isClosed
    (HydroTrack.locConn_union (hExtC.union hPoly).isClosed hPC.isClosed
      (HydroTrack.locConn_union hExtC.isClosed hPoly.isClosed hExtL (square_union_local I))
      (locConn_raw P)) (locConn_raw Q)
  have hKn : K.Nontrivial := hExtN.mono (fun _ hx=>Or.inl (Or.inl (Or.inl hx)))
  have hEq : Kᶜ=pt '' (ball c r\(closedUnion I∪pt ⁻¹' range P∪pt ⁻¹' range Q)) := by
    ext z
    constructor
    · intro hz
      have hzB : z∈pt '' ball c r := by by_contra! hn;exact hz (Or.inl (Or.inl (Or.inl hn)))
      obtain ⟨w,hw,rfl⟩ := hzB
      refine ⟨w,⟨hw,?_⟩,rfl⟩
      rintro ((hwI|hwP)|hwQ)
      · exact hz (Or.inl (Or.inl (Or.inr ⟨w,hwI,rfl⟩)))
      · exact hz (Or.inl (Or.inr hwP))
      · exact hz (Or.inr hwQ)
    · rintro ⟨w,⟨hw,hNot⟩,rfl⟩ (((hOut|hI)|hP')|hQ')
      · exact hOut ⟨w,hw,rfl⟩
      · obtain ⟨v,hv,he⟩ := hI
        exact hNot (Or.inl (Or.inl (OnePoint.coe_injective he ▸ hv)))
      · exact hNot (Or.inl (Or.inr hP'))
      · exact hNot (Or.inr hQ')
  have hComp : IsComp Kᶜ (pt '' S) := by
    rw [hEq,HydroTrack.pt_image_connectedComponentIn]
    exact ⟨pt x,mem_image_of_mem pt hx,rfl⟩
  exact SphereRiemann.exists_extended hKc hConn hKn (locallyConnectedSpace_of_locConn hKL) hComp

end IGBlueprint.Lib.N27_5CommonUniformization

#print axioms IGBlueprint.Lib.N27_5CommonUniformization.locConn_raw
#print axioms IGBlueprint.Lib.N27_5CommonUniformization.ball_exterior
#print axioms IGBlueprint.Lib.N27_5CommonUniformization.exists_common_chart
