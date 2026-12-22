import IGBlueprint.Lib.N24_3ImageTipIdentity
import IGBlueprint.Lib.N24_3PhysicalClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The physical chart data up to the mapped exit, before imposing
the target radial generation relation. All circle transitions are
the actual normalized exterior chart changes. -/
structure PhysicalRayChartData (e y : PlaneRay) (E E' : ℝ) (σ : ℝ≃oℝ)
    (H : Sph≃ₜSph) (A B : ℝ→ℂ→ℂ) : Prop where
  source : e.geometricTo E
  targetPath : ContinuousOn y.η (Iic E')
  targetEntrance : Tendsto y.η atBot (𝓝 0)
  targetRec : ∀ u≤E',reciprocalDisk (y.trace u) u (y.inv u)
  targetDriver : Continuous y.U
  clock : σ E=E'
  pole : H pole=pole
  domain : ∀ u≤E,H '' e.domain u=y.domain (σ u)
  physical : ∀ u≤E,H (pt (e.η u))=pt (y.η (σ u))
  forward : ∀ u≤E,BijOn (A u) D D
  backward : ∀ u≤E,BijOn (B u) D D
  forwardCont : ∀ u≤E,ContinuousOn (A u) (closure D)
  backwardCont : ∀ u≤E,ContinuousOn (B u) (closure D)
  inverse : ∀ u≤E,InvOn (A u) (B u) (closure D) (closure D)
  chart : ∀ u≤E,∀ z∈D,y.inv (σ u) (pt (A u z))=H (e.inv u (pt z))
  tip : ∀ u≤E,A u (cis ((e.inward u).W 0))=cis (-y.U (σ u))
  mark : ∀ u≤E',y.X u∈Icc 0 fullTurn

namespace PhysicalRayChartData

variable {e y : PlaneRay} {E E' : ℝ} {σ : ℝ≃oℝ}
    {H : Sph≃ₜSph} {A B : ℝ→ℂ→ℂ}
    (h : PhysicalRayChartData e y E E' σ H A B)

include h

theorem forward_zero {s : ℝ} (hs : s≤E) : A s 0=0 := by
  have hrec := h.targetRec (σ s) (h.clock ▸ σ.monotone hs)
  have hsource := ((h.source.2.2.2 s hs).2.1).1
  have he := h.chart s hs 0 (mem_ball_self one_pos)
  rw [hsource.2.1,h.pole] at he
  exact OnePoint.coe_injective (hrec.1.1.2.2.1.injOn
    (mem_image_of_mem pt ((h.forward s hs).mapsTo (mem_ball_self one_pos)))
    (mem_image_of_mem pt (mem_ball_self one_pos)) (he.trans hrec.2.1.symm))

theorem backward_zero {s : ℝ} (hs : s≤E) : B s 0=0 := by
  have h1 := (h.inverse s hs).2 (subset_closure (mem_ball_self one_pos))
  rwa [h.forward_zero hs] at h1

theorem tip_identity {s t : ℝ} (hst : s≤ t) (ht : t≤E) :
    radialTip (y.inward (σ s)).W (σ t-σ s).toNNReal=
      A s (radialTip (e.inward s).W (t-s).toNNReal) :=
  image_tip_at_mapped_cut h.source h.targetPath h.targetEntrance h.targetRec h.targetDriver σ h.clock
    H h.domain h.forward h.backward h.forwardCont h.backwardCont h.inverse h.chart h.tip hst ht

/-- The whole directed relative trace in the mapped radial clock is
the physical image of the genuine relative source trace. -/
theorem relative_tip_trace {s t : ℝ} (hst : s< t) (ht : t≤E) :
    radialTip (y.inward (σ s)).W '' Icc 0 (σ t-σ s).toNNReal =
      A s '' (radialTip (e.inward s).W '' Icc 0 (t-s).toNNReal) := by
  have hS : ((t-s).toNNReal:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hT : ((σ t-σ s).toNNReal:ℝ)=σ t-σ s := Real.coe_toNNReal _
    (sub_nonneg.2 (σ.monotone hst.le))
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    let v := σ.symm (σ s+(u:ℝ))
    have hv₀ : s≤ v := by apply σ.le_iff_le.1;rw [show σ v=σ s+(u:ℝ) from σ.apply_symm_apply _];linarith [u.coe_nonneg]
    have hvt : v≤ t := by
      apply σ.le_iff_le.1
      rw [show σ v=σ s+(u:ℝ) from σ.apply_symm_apply _]
      have hu' := NNReal.coe_le_coe.2 hu.2
      rw [hT] at hu'
      linarith
    refine ⟨radialTip (e.inward s).W (v-s).toNNReal,
      ⟨(v-s).toNNReal,⟨zero_le,Real.toNNReal_le_toNNReal (sub_le_sub_right hvt _)⟩,rfl⟩,?_⟩
    have he := h.tip_identity hv₀ (hvt.trans ht)
    rw [show σ v=σ s+(u:ℝ) from σ.apply_symm_apply _,
      show σ s+(u:ℝ)-σ s=(u:ℝ) by ring,Real.toNNReal_coe] at he
    exact he.symm
  · rintro ⟨w,⟨u,hu,rfl⟩,rfl⟩
    let v := s+(u:ℝ)
    have hv₀ : s≤ v := by dsimp [v];linarith [u.coe_nonneg]
    have hvt : v≤ t := by dsimp [v];have := NNReal.coe_le_coe.2 hu.2;rw [hS] at this;linarith
    refine ⟨(σ v-σ s).toNNReal,⟨zero_le,Real.toNNReal_le_toNNReal
      (sub_le_sub_right (σ.monotone hvt) _)⟩,?_⟩
    have he := h.tip_identity hv₀ (hvt.trans ht)
    rw [show v-s=(u:ℝ) by dsimp [v];ring,Real.toNNReal_coe] at he
    exact he

/-- At every positive mapped capacity the actual radial domain is
the component of the disk minus the exact relative mapped tip trace
that contains the marked centre. The closed inverse is the
conjugate of the source inverse. -/
theorem generated_relative {s t : ℝ} (hst : s< t) (ht : t≤E) :
    diskGenerated (y.inward (σ s)).W (σ t-σ s).toNNReal := by
  let S := (t-s).toNNReal
  let T := (σ t-σ s).toNNReal
  let W := (y.inward (σ s)).W
  let f := fun z=>A s (radialInv (e.inward s).W S (B t z))
  have hs := hst.le.trans ht
  have hS : (S:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hg := ((h.source.2.2.2 s hs).2.2.2 S (by rw [hS];linarith)).1
  obtain ⟨hD,hinv,hder,hfd,hfc,-⟩ := image_relative_inverse h.source h.targetPath h.targetEntrance
    h.targetRec h.targetDriver σ h.clock H h.domain h.forward h.backward
    h.forwardCont h.backwardCont h.inverse h.chart h.tip hst ht
  have hsourceD : radialDomain (e.inward s).W S⊆D := fun z hz=>N20_2.mem_D_of_mem hz
  have hA : BijOn (A s) (radialDomain (e.inward s).W S) (A s '' radialDomain (e.inward s).W S) :=
    ⟨fun z hz=>mem_image_of_mem _ hz,(h.forward s hs).injOn.mono hsourceD,fun z hz=>hz⟩
  have hbij : BijOn f D (radialDomain W T) := by
    rw [hD]
    exact hA.comp (hg.2.2.1.comp (h.backward t ht))
  have hbij' : BijOn (radialInv W T) D (radialDomain W T) :=
    hbij.congr (hinv.mono subset_closure).symm
  have hI : InvOn (radialMap W T) (radialInv W T) D (radialDomain W T) := by
    refine ⟨?_,fun z hz=>radialInv_radialMap hz⟩
    intro z hz
    have hz' := hbij'.mapsTo hz
    have hm := radialMap_mem hz'
    exact hbij'.injOn hm hz (radialInv_radialMap hz')
  have hK : radialTip (e.inward s).W '' Icc 0 S⊆closure D := by
    rintro z ⟨u,hu,rfl⟩
    have hu' := NNReal.coe_le_coe.2 hu.2
    rw [hS] at hu'
    have hgen := ((h.source.2.2.2 s hs).2.2.2 u (by linarith)).1
    have hmap : MapsTo (radialInv (e.inward s).W u) D D :=
      fun z hz=>N20_2.mem_D_of_mem (N20_2.radialInv_mem hgen hz)
    exact mapsTo_closedDisk hgen.1 hmap (N20_2.mem_closure_D (norm_cis _))
  have h0 : (0:ℂ)∈D\(radialTip (e.inward s).W '' Icc 0 S) := by
    have hz : (0:ℂ)∈radialDomain (e.inward s).W S := ⟨_,N21_3.diskSol_zero _ _⟩
    rw [hg.2.2.2.2.2] at hz
    exact connectedComponentIn_subset _ _ hz
  refine ⟨hfc.congr (fun z hz=>hinv hz),hfd.congr (fun z hz=>hinv (subset_closure hz)),hbij',hI,hder,?_⟩
  rw [hD,hg.2.2.2.2.2,h.relative_tip_trace hst ht]
  exact closed_disk_component_conjugacy (h.forwardCont s hs) (h.backwardCont s hs)
    (h.forward s hs) (h.backward s hs) (h.inverse s hs) (h.forward_zero hs) (h.backward_zero hs) hK h0



/-- The absolute marked driver tip at every cut is the physical
mapped source tip, including the actual closed circle access. -/
theorem atTip_image {t : ℝ} (ht : t≤E) : y.atTip (σ t) := by
  have ht' : σ t≤E' := h.clock ▸ σ.monotone ht
  have hs := ((h.source.2.2.2 t ht).2.1)
  have hg := h.targetRec (σ t) ht'
  have hcl₁ : ContinuousOn (fun z : ℂ=>y.inv (σ t) (pt (A t z))) (closure D) := by
    apply hg.1.2.comp (OnePoint.continuous_coe.continuousOn.comp
      (h.forwardCont t ht) (mapsTo_closedDisk (h.forwardCont t ht) (h.forward t ht).mapsTo))
    intro z hz
    rw [N20_0.closure_disc_eq_image]
    exact mem_image_of_mem pt (mapsTo_closedDisk (h.forwardCont t ht) (h.forward t ht).mapsTo hz)
  have hcl₂ : ContinuousOn (fun z : ℂ=>H (e.inv t (pt z))) (closure D) :=
    H.continuous.comp_continuousOn (hs.1.1.2.comp OnePoint.continuous_coe.continuousOn
      (fun z hz=>by rw [N20_0.closure_disc_eq_image];exact mem_image_of_mem pt hz))
  have hclosed := (show EqOn (fun z : ℂ=>y.inv (σ t) (pt (A t z)))
    (fun z=>H (e.inv t (pt z))) D from h.chart t ht).of_subset_closure hcl₁ hcl₂ subset_closure Subset.rfl
  have he : cis ((e.inward t).W 0)=cis (e.w t) := by
    change cis (-fracTurn (e.U t)-(e.U (t+0)-e.U t))=_
    rw [add_zero,sub_self,sub_zero]
    rfl
  have htphase : A t (cis (e.w t))=cis (y.w (σ t)) := by
    rw [←he,h.tip t ht]
    exact (N29_1.cis_neg_fracTurn _).symm
  refine ⟨hg,?_⟩
  change y.inv (σ t) (pt (cis (y.w (σ t))))=pt (y.η (σ t))
  rw [←htphase]
  exact (hclosed (N20_2.mem_closure_D (norm_cis _))).trans ((congrArg H hs.2).trans (h.physical t ht))

/-- The full target geometric ray property, derived through the
actual mapped shrinkage, interior ODE, inverse access relation,
and filled relative radial traces. -/
theorem geometric_image : y.geometricTo E' := by
  refine ⟨h.targetEntrance,h.targetDriver.continuousOn,h.targetPath,?_⟩
  intro a ha
  let s := σ.symm a
  have hsa : σ s=a := σ.apply_symm_apply _
  have hs : s≤E := by apply σ.le_iff_le.1;rw [hsa,h.clock];exact ha
  have hAt : y.atTip a := by rw [←hsa];exact h.atTip_image hs
  have hsource := h.source.2.2.2 s hs
  refine ⟨h.mark a ha,hAt,?_,?_⟩
  · let clk := fun u : ℝ≥0=>(σ.symm (a+(u:ℝ))-s).toNNReal
    have hclk : Continuous clk :=
      continuous_real_toNNReal.comp ((σ.symm.continuous.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    have hmap : MapsTo clk {u : ℝ≥0|a+(u:ℝ)≤E'} {u : ℝ≥0|s+(u:ℝ)≤E} := by
      intro u hu
      have hge : s≤σ.symm (a+(u:ℝ)) := by
        apply σ.le_iff_le.1
        rw [hsa,σ.apply_symm_apply]
        linarith [u.coe_nonneg]
      have hle : σ.symm (a+(u:ℝ))≤E := by
        apply σ.le_iff_le.1
        rw [σ.apply_symm_apply,h.clock]
        exact hu
      change s+((clk u:ℝ≥0):ℝ)≤E
      dsimp [clk]
      rw [max_eq_left (sub_nonneg.2 hge)]
      linarith
    have hSource : MapsTo (e.inward s).tip {u : ℝ≥0|s+(u:ℝ)≤E} (closure D) := by
      intro u hu
      have hg := (hsource.2.2.2 u hu).1
      have hD : MapsTo (radialInv (e.inward s).W u) D D :=
        fun z hz=>N20_2.mem_D_of_mem (N20_2.radialInv_mem hg hz)
      exact mapsTo_closedDisk hg.1 hD (N20_2.mem_closure_D (norm_cis _))
    have hc := (h.forwardCont s hs).comp
      (hsource.2.2.1.comp hclk.continuousOn hmap) (hSource.comp hmap)
    apply hc.congr
    intro u hu
    let t := σ.symm (a+(u:ℝ))
    have hst : s≤ t := by apply σ.le_iff_le.1;rw [hsa,σ.apply_symm_apply];linarith [u.coe_nonneg]
    have ht : t≤E := by apply σ.le_iff_le.1;rw [σ.apply_symm_apply,h.clock];exact hu
    have heq := h.tip_identity hst ht
    rw [hsa,show σ t=a+(u:ℝ) from σ.apply_symm_apply _,
      show a+(u:ℝ)-a=(u:ℝ) by ring,Real.toNNReal_coe] at heq
    exact heq
  · intro r hr
    let t := σ.symm (a+(r:ℝ))
    have hst : s≤ t := by apply σ.le_iff_le.1;rw [hsa,show σ t=a+(r:ℝ) from σ.apply_symm_apply _];linarith [r.coe_nonneg]
    have ht : t≤E := by apply σ.le_iff_le.1;rw [show σ t=a+(r:ℝ) from σ.apply_symm_apply _,h.clock];exact hr
    have hre : (σ t-σ s).toNNReal=r := by
      rw [hsa,show σ t=a+(r:ℝ) from σ.apply_symm_apply _,
        show a+(r:ℝ)-a=(r:ℝ) by ring,Real.toNNReal_coe]
    have hWc : Continuous (y.inward a).W := by
      change Continuous (fun u : ℝ≥0=> -fracTurn (y.U a)-(y.U (a+(u:ℝ))-y.U a))
      exact continuous_const.sub ((h.targetDriver.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    rcases eq_zero_or_pos r with rfl|hrpos
    · have hg := diskGenerated_at_zero hWc
      refine ⟨hg,?_,?_⟩
      · rw [show a+(0:ℝ≥0)=a by simp]
        change y.inv a (pt (radialTip (y.inward a).W 0)) = pt (y.η a)
        rw [N20_2.radialTip_time_zero hg]
        have he : (y.inward a).W 0=y.w a := by
          change -fracTurn (y.U a)-(y.U (a+0)-y.U a)=_
          rw [add_zero,sub_self,sub_zero]
          rfl
        rw [he]
        exact hAt.2
      · intro z hz
        change y.inv (a+((0:ℝ≥0):ℝ)) (pt z) = y.inv a (pt (radialInv (y.inward a).W 0 z))
        rw [N20_2.radialInv_time_zero hg hz]
        simp
    · have hst' : s< t := by
        apply σ.lt_iff_lt.1
        rw [hsa,show σ t=a+(r:ℝ) from σ.apply_symm_apply _]
        linarith [NNReal.coe_pos.2 hrpos]
      have hg := h.generated_relative hst' ht
      obtain ⟨-,hinv,-,-,-,hrel⟩ := image_relative_inverse h.source h.targetPath h.targetEntrance
        h.targetRec h.targetDriver σ h.clock H h.domain h.forward h.backward
        h.forwardCont h.backwardCont h.inverse h.chart h.tip hst' ht
      rw [hsa] at hre
      rw [hsa,hre] at hg hinv
      rw [hsa,show σ t=a+(r:ℝ) from σ.apply_symm_apply _] at hrel
      have hstep (z : ℂ) (hz : z∈closure D) :
          y.inv (a+(r:ℝ)) (pt z)=y.inv a (pt (radialInv (y.inward a).W r z)) := by
        rw [hinv hz]
        exact (hrel z hz).symm
      refine ⟨hg,?_,hstep⟩
      have hat := h.atTip_image ht
      rw [show σ t=a+(r:ℝ) from σ.apply_symm_apply _] at hat
      have hphase : cis ((y.inward a).W r)=cis (y.w (a+(r:ℝ))) := by
        rw [inward_cis_at_cut]
        exact (N29_1.cis_neg_fracTurn _).symm
      have h := hstep (cis ((y.inward a).W r)) (N20_2.mem_closure_D (norm_cis _))
      rw [hphase] at h
      rw [←hphase] at h
      exact h.symm.trans (by rw [hphase];exact hat.2)

end PhysicalRayChartData
end IGBlueprint.Lib.N24_3
