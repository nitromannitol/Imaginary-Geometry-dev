import IGBlueprint.Lib.N24_3PhysicalRadialRead
import IGBlueprint.Lib.N24_3RadialRightODE

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint IGBlueprint.Lib N21_3

/-- Actual physical survivors satisfy the radial equation in the
mapped capacity clock. The target geometry is derived using only
its normalized exterior charts and the source geometric ray. -/
theorem image_radial_ode_of_survival {e y : PlaneRay} {E E' : ℝ}
    (he : e.geometricTo E) (hη : ContinuousOn y.η (Iic E'))
    (hη₀ : Tendsto y.η atBot (𝓝 0))
    (hrec : ∀ u≤E',reciprocalDisk (y.trace u) u (y.inv u))
    (hUy : Continuous y.U)
    (σ : ℝ≃oℝ) (hσE : σ E=E')
    (H : Sph≃ₜSph) (hdom : ∀ u≤E,H '' e.domain u=y.domain (σ u))
    {A : ℝ→ℂ→ℂ} (hAD : ∀ u≤E,MapsTo (A u) D D)
    (hEq : ∀ u≤E,∀ z∈D,y.inv (σ u) (pt (A u z))=H (e.inv u (pt z)))
    (hAc : ∀ u≤E,ContinuousWithinAt (A u) D (cis ((e.inward u).W 0)))
    (hTip : ∀ u≤E,A u (cis ((e.inward u).W 0))=cis (-y.U (σ u)))
    {s t : ℝ} (hst : s< t) (ht : t≤E)
    {z : Sph} (hz : z∈y.domain (σ t)) :
    let T := (σ t-σ s).toNNReal
    let Y := fun u : ℝ=>physicalRadialRead y (σ s+u) z
    DiskSol (y.inward (σ s)).W T (Y 0) Y := by
  intro T Y
  have hst' := σ.strictMono hst
  have ht' : σ t≤E' := hσE ▸ σ.monotone ht
  have hs' := hst'.le.trans ht'
  have hT : (T:ℝ)=σ t-σ s := Real.coe_toNNReal _ (sub_nonneg.2 hst'.le)
  have htime : MapsTo (fun u : ℝ=>σ s+u) (Icc 0 (T:ℝ)) (Icc (σ s) (σ t)) := by
    intro u hu
    rw [hT] at hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hYc : ContinuousOn Y (Icc 0 (T:ℝ)) :=
    (physicalRadialRead_continuousOn hη hη₀ hrec ht' hz).comp
      (continuous_const.add continuous_id).continuousOn htime
  have hYread (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) :
      Y u∈D ∧ y.inv (σ s+u) (pt (Y u))=z :=
    physicalRadialRead_spec (hrec _ ((htime hu).2.trans ht'))
      (unboundedComp_anti (trace_mono y (htime hu).2) hz)
  have hWc : Continuous (y.inward (σ s)).W := by
    change Continuous (fun u : ℝ≥0=> -fracTurn (y.U (σ s))-(y.U (σ s+(u:ℝ))-y.U (σ s)))
    exact continuous_const.sub ((hUy.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  refine diskSol_of_right_radial_derivative hWc rfl hYc (fun u hu=>(hYread u hu).1) ?_
  intro r hr
  let b := σ.symm (σ s+r)
  have hb : σ b=σ s+r := σ.apply_symm_apply _
  have hbE : b<E := by
    apply σ.lt_iff_lt.1
    rw [hb,hσE]
    have hrT : r<σ t-σ s := hr.2.trans_eq hT
    linarith
  have hbr : σ b≤σ t := by rw [hb];exact (htime (Ioo_subset_Icc_self hr)).2
  let p := A b (cis ((e.inward b).W 0))
  have hp : ‖p‖=1 := by rw [show p=A b (cis ((e.inward b).W 0)) from rfl,hTip b hbE.le,norm_cis]
  have hpW : p=cis ((y.inward (σ s)).W r.toNNReal) := by
    have hsin := N21_3.cis_neg_inward y (σ s) r.toNNReal
    rw [Real.coe_toNNReal _ hr.1.le] at hsin
    have he : cis ((y.inward (σ s)).W r.toNNReal)=cis (-y.U (σ s+r)) := by
      rw [←neg_neg ((y.inward (σ s)).W r.toNNReal),SW.cis_neg,hsin,←SW.cis_neg]
    rw [he,←hb]
    exact hTip b hbE.le
  have hYat : ContinuousAt Y r := hYc.continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hYr := hYread r (Ioo_subset_Icc_self hr)
  have hD : ∀ᶠ u in 𝓝[Ioi r] r,Y u∈D :=
    (hYat.tendsto.mono_left nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds hYr.1)
  have hseq : ∀ v : ℕ→ℝ,Tendsto v atTop (𝓝[Ioi r] r)→(∀ n,r< v n)→
      ∃ Q : ℕ→ℂ→ℂ,
        TendstoLocallyUniformlyOn Q (fun z=>herglotzRieszKernel 0 z p) atTop D ∧
        ∀ᶠ n in atTop,Y r=Y (v n)*Complex.exp (-((v n-r:ℝ):ℂ)*Q n (Y (v n))) := by
    intro v hv hvpos
    let v' := fun n=>if v n≤(T:ℝ) then v n else (r+T)/2
    have hve : v'=ᶠ[atTop] v := (hv.mono_right nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds hr.2) |>.mono fun n hn=>if_pos hn.le
    have hv'lim := (hv.mono_right nhdsWithin_le_nhds).congr' hve.symm
    have hv' (n : ℕ) : v' n∈Ioc r (T:ℝ) := by
      dsimp [v']
      split_ifs with h
      · exact ⟨hvpos n,h⟩
      · exact ⟨by linarith [hr.2],by linarith [hr.2]⟩
    let u := fun n=>σ.symm (σ s+v' n)
    have hu (n : ℕ) : u n∈Ioc b E := by
      constructor
      · apply σ.lt_iff_lt.1
        rw [hb,show σ (u n)=σ s+v' n from σ.apply_symm_apply _]
        linarith [(hv' n).1]
      · apply σ.le_iff_le.1
        rw [hσE,show σ (u n)=σ s+v' n from σ.apply_symm_apply _]
        exact (htime ⟨hr.1.le.trans (hv' n).1.le,(hv' n).2⟩).2.trans ht'
    have hulim : Tendsto u atTop (𝓝 b) :=
      σ.symm.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.add hv'lim)
    obtain ⟨F,Q,hFi,hFD,hFread,hQlim,hQEq⟩ := mapped_increment_generators he hrec
      σ.continuous.continuousOn (σ.strictMono.strictMonoOn _)
      (fun a ha=>hσE ▸ σ.monotone ha) H hdom hAD hEq hbE
      (hAc b hbE.le) hp hu hulim
    refine ⟨Q,hQlim,?_⟩
    filter_upwards [hve] with n hn
    have hvI : v' n∈Icc 0 (T:ℝ) := ⟨hr.1.le.trans (hv' n).1.le,(hv' n).2⟩
    have hread := hYread (v' n) hvI
    have huEq : σ (u n)=σ s+v' n := σ.apply_symm_apply _
    have hF := hFread n _ hread.1
    rw [hb,huEq,hread.2] at hF
    have hrec_r := hrec (σ s+r) ((htime (Ioo_subset_Icc_self hr)).2.trans ht')
    have heq : F n (Y (v' n))=Y r := OnePoint.coe_injective
      (hrec_r.1.1.2.2.1.injOn
        (mem_image_of_mem pt (hFD n hread.1)) (mem_image_of_mem pt hYr.1)
        (hF.trans hYr.2.symm))
    have hQ := hQEq n _ hread.1
    rw [heq,hb,huEq,show σ s+v' n-(σ s+r)=v' n-r by ring,hn] at hQ
    exact hQ

  have hd := radial_mapping_right_derivative hp hYr.1
    (hYat.tendsto.mono_left nhdsWithin_le_nhds) hD hseq
  rw [hpW,herglotz_radial_field] at hd
  exact hd

end IGBlueprint.Lib.N24_3
