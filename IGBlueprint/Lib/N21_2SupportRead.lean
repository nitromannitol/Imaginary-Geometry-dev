import IGBlueprint.Lib.N21_2BanksAll
import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N20_2ColD

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair
open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr enc)

def residualCert (K : Set ℂ) (t : ℝ≥0) (r : Radial) : Prop :=
    K⊆D ∧ ∃ n : ℕ,∀ m k,dyad m k≤t →
      (1:ℝ≥0∞)/(n+1) ≤ infEDist (N20_1T.tipM (dyad m k) r.W) K

theorem measurableSet_residualCert (K : Set ℂ) (t : ℝ≥0) :
    MeasurableSet {r : Radial|residualCert K t r} := by
  unfold residualCert
  simp only [Set.setOf_and,Set.setOf_exists,Set.setOf_forall]
  refine (MeasurableSet.const _).inter (MeasurableSet.iUnion fun n=>MeasurableSet.iInter fun m=>
    MeasurableSet.iInter fun k=>MeasurableSet.iInter fun _=>?_ )
  exact measurableSet_le measurable_const (continuous_infEDist.measurable.comp ((N20_1T.measurable_tipM _).comp N20_1T.measurable_W))

theorem residualCert_iff {K : Set ℂ} (hK : IsCompact K) (t : ℝ≥0)
    {r : Radial} (hv : r.valid) (hl : r.life=⊤) (hc : Continuous r.W) :
    residualCert K t r ↔ K⊆r.residual t := by
  have htip (s : ℝ≥0) : N20_1T.tipM s r.W=r.tip s :=
    N20_1T.tipM_eq hc (hv.2 s (hl.symm ▸ ENNReal.coe_lt_top))
  have hct : ContinuousOn r.tip (Icc 0 t) := hv.1.mono fun s _=>hl.symm ▸ ENNReal.coe_lt_top
  constructor
  · rintro ⟨hKD,n,hn⟩ z hz
    refine ⟨hKD hz,?_⟩
    rintro ⟨s,hs,he⟩
    let u (m : ℕ) := dyad m (flr m s)
    have hu : Tendsto u atTop (𝓝[Icc (0:ℝ≥0) t] s) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_dyad_flr s,Eventually.of_forall fun m=>⟨zero_le,(dyad_flr_le m s).trans hs.2⟩⟩
    have hlim := ((continuous_infEDist (s:=K)).tendsto (r.tip s)).comp ((show Tendsto r.tip (𝓝[Icc 0 t] s) (𝓝 (r.tip s)) from hct s hs).comp hu)
    have he' : (1:ℝ≥0∞)/(n+1) ≤ infEDist (r.tip s) K := ge_of_tendsto' hlim fun m=>by
      have hh := hn m (flr m s) ((dyad_flr_le m s).trans hs.2)
      rw [htip] at hh
      exact hh
    rw [he,infEDist_zero_of_mem hz] at he'
    exact (not_le_of_gt (by rw [pos_iff_ne_zero]; exact ENNReal.div_ne_zero.2 ⟨by simp,by simp⟩ : 0<(1:ℝ≥0∞)/(n+1))) he'
  · intro h
    have hd : Disjoint (r.trace t) K := Set.disjoint_left.2 (fun z hz hk=>(h hk).2 hz)
    obtain ⟨δ,hδ,hsep⟩ := exists_pos_forall_lt_edist (isCompact_Icc.image_of_continuousOn hct) hK.isClosed hd
    obtain ⟨n,hn⟩ := exists_nat_gt (1/(δ:ℝ))
    have hb : (1:ℝ≥0∞)/(n+1)≤δ := by
      rw [ENNReal.div_le_iff (by simp) (by simp)]
      exact_mod_cast (show (1:ℝ)≤(δ:ℝ)*((n:ℝ)+1) by
        have h := (div_lt_iff₀ (show (0:ℝ)<δ from hδ)).1 hn
        nlinarith)
    refine ⟨fun z hz=>(h hz).1,n,fun m k ht=>?_⟩
    rw [htip,le_infEDist]
    exact fun y hy=>hb.trans (hsep _ ⟨dyad m k,⟨zero_le,ht⟩,rfl⟩ y hy).le

theorem exists_measurable_sealedCert (K : Set ℂ) (hK : IsCompact K) (t : ℝ≥0) :
    ∃ S : Set Radial,MeasurableSet S ∧ ∀ r : Radial,r.valid → r.life=⊤ → Continuous r.W →
      (r∈S ↔ K⊆r.residual t\r.dom t) := by
  obtain ⟨C,hC,hCK,hKC⟩ := TopologicalSpace.exists_countable_dense_subset K
  letI : Countable C := hC.to_subtype
  let S : Set Radial := {r|residualCert K t r} ∩
    ⋂ z : C,{r| (enc r.W,t,z.1) ∉ {p : DiskFlowInput|p.2.2∈radialDomain (decodeAngle p.1) p.2.1}}
  refine ⟨S,(measurableSet_residualCert K t).inter (MeasurableSet.iInter fun z=>?_ ),?_⟩
  · exact (((measurable_encodeRadial.fst).prodMk (measurable_const.prodMk measurable_const)) measurableSet_diskSurvives).compl
  · intro r hv hl hc
    have hO : IsOpen (r.dom t) := RadGen.isOpen_radialDomain (RadSew.contW hc t)
    change (residualCert K t r ∧ r∈⋂ z : C,_) ↔ _
    rw [residualCert_iff hK t hv hl hc,mem_iInter]
    simp only [mem_setOf_eq,decodeAngle_enc hc]
    constructor
    · rintro ⟨hR,hD⟩ z hz
      refine ⟨hR hz,?_⟩
      have hsub : C⊆(r.dom t)ᶜ := fun y hy=>hD ⟨y,hy⟩
      exact (closure_minimal hsub hO.isClosed_compl (hKC hz))
    · intro h
      exact ⟨fun z hz=>(h hz).1,fun z=>(h (hCK z.2)).2⟩

/-- For a closed ball it suffices to read residual avoidance and
survival of its centre. -/
theorem exists_measurable_survivorBall (z : ℂ) (δ : ℝ) (t : ℝ≥0) (hδ : 0≤δ) :
    ∃ S : Set Radial,MeasurableSet S ∧ ∀ r : Radial,r.valid → r.life=⊤ → Continuous r.W →
      (r∈S ↔ closedBall z δ⊆r.dom t) := by
  let S : Set Radial := {r|residualCert (closedBall z δ) t r} ∩
    {r| (enc r.W,t,z)∈{p : DiskFlowInput|p.2.2∈radialDomain (decodeAngle p.1) p.2.1}}
  refine ⟨S,(measurableSet_residualCert _ _).inter
    (((measurable_encodeRadial.fst).prodMk (measurable_const.prodMk measurable_const)) measurableSet_diskSurvives),?_⟩
  intro r hv hl hc
  change (residualCert (closedBall z δ) t r ∧ z∈radialDomain (decodeAngle (enc r.W)) t) ↔ _
  rw [residualCert_iff (isCompact_closedBall z δ) t hv hl hc,decodeAngle_enc hc]
  have hdom : r.dom t=connectedComponentIn (r.residual t) 0 := (hv.2 t (hl.symm ▸ ENNReal.coe_lt_top)).2.2.2.2.2
  change (closedBall z δ⊆r.residual t ∧ z∈r.dom t) ↔ _
  constructor
  · rintro ⟨hB,hz⟩
    rw [hdom] at hz ⊢
    have h := (convex_closedBall z δ).isPreconnected.subset_connectedComponentIn (mem_closedBall_self hδ) hB
    rwa [← connectedComponentIn_eq hz] at h
  · intro h
    rw [hdom] at h
    exact ⟨h.trans (connectedComponentIn_subset _ _),hdom.symm ▸ h (mem_closedBall_self hδ)⟩

end IGBlueprint.Lib.N21_2
