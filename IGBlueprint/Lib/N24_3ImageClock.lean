import IGBlueprint.Lib.N24_3Ambient
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N23_1PrefixCharts
import Mathlib.Topology.Sets.VietorisTopology

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
open scoped ComplexOrder
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N21_3 N23_1 N24_5Ray

/-- A continuous physical trace with its seed included at time zero
in the exponential clock has a continuous physical parametrization. -/
theorem continuous_seed_arc {e : PlaneRay} (he : GoodRay e) :
    Continuous (arcFun e 0) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with h|rfl|h
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ=>(0:ℂ)) t).congr ?_
    filter_upwards [gt_mem_nhds h] with u hu
    simp [arcFun,hu.le]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (continuousWithinAt_const (b:=(0:ℂ))).congr (fun t ht=>?_) (by simp [arcFun])
      simp [arcFun,show t≤0 from ht]
    · rw [←continuousWithinAt_Ioi_iff_Ici]
      show Tendsto (arcFun e 0) (𝓝[>] 0) (𝓝 (arcFun e 0 0))
      rw [show arcFun e 0 0=0 from by simp [arcFun]]
      refine (he.2.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [arcFun,not_le.2 (show 0<t from ht),Function.comp_apply]
  · have heq : (fun u=>e.η (Real.log u))=ᶠ[𝓝 t] arcFun e 0 := by
      filter_upwards [lt_mem_nhds h] with u hu
      simp [arcFun,not_le.2 hu]
    exact (he.1.continuousAt.comp (Real.continuousAt_log h.ne')).congr heq

/-- At every real capacity parameter the compact prefix in the
ambient chart has a continuous compact-set record. -/
theorem continuous_image_hullNC {e : PlaneRay} (he : GoodRay e) (W : ℂ ≃ₜ ℂ) :
    Continuous (fun s=>(hullNC e s).map W W.continuous) := by
  let C : NonemptyCompacts ℝ := ⟨⟨Icc 0 1,isCompact_Icc⟩,nonempty_Icc.2 zero_le_one⟩
  let F : ℝ→ℝ→ℂ := fun s u=>W (arcFun e 0 (Real.exp s*u))
  have hF : Continuous F.uncurry :=
    W.continuous.comp ((continuous_seed_arc he).comp
      (Real.continuous_exp.comp continuous_fst |>.mul continuous_snd))
  have heq (s u : ℝ) : arcFun e 0 (Real.exp s*u)=arcFun e s u := by
    by_cases hu : u≤0
    · simp [arcFun,hu,mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le hu]
    · have hp : 0<u := lt_of_not_ge hu
      have hprod := mul_pos (Real.exp_pos s) hp
      simp only [arcFun,not_le.2 hprod,not_le.2 hp,if_false,zero_add]
      rw [Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]
  have hEq : (fun s=>(hullNC e s).map W W.continuous)=
      fun s=>C.map (F s) (by exact hF.comp (continuous_const.prodMk continuous_id)) := by
    funext s
    apply NonemptyCompacts.ext
    rw [NonemptyCompacts.coe_map,coe_hullNC he]
    change W '' closure (e.trace s) = F s '' (C : Set ℝ)
    have hCompact : IsCompact (e.trace s) := by
      rw [←image_arcFun e s]
      exact isCompact_Icc.image_of_continuousOn
        (show ContinuousOn (arcFun e s) (Icc 0 1) from
          ((continuous_seed_arc he).comp (continuous_const.mul continuous_id)).continuousOn.congr
            (fun u _=> (heq s u).symm))
    rw [hCompact.isClosed.closure_eq,←image_arcFun e s,image_image]
    exact image_congr (fun u _=>congrArg W (heq s u).symm)
  rw [hEq]
  exact Continuous.nonemptyCompacts_map' continuous_const hF

/-- A physical image prefix is a locally connected compact continuum,
and hence has the very normalized exterior chart and capacity used
by its Borel hull record. -/
theorem image_hull_exterior {e : PlaneRay} (he : GoodRay e) {s : ℝ}
    (hg : e.geometricTo s) (W : ℂ ≃ₜ ℂ) (hW : W 0=0) :
    (hullNC e s).map W W.continuous∈ExteriorHull := by
  let F : unitInterval→Sph := fun u=>pt (W (arcFun e 0 (Real.exp s*u)))
  have hF : Continuous F := OnePoint.continuous_coe.comp (W.continuous.comp
    ((continuous_seed_arc he).comp (continuous_const.mul continuous_subtype_val)))
  have hEq (u : ℝ) : arcFun e 0 (Real.exp s*u)=arcFun e s u := by
    by_cases hu : u≤0
    · simp [arcFun,hu,mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le hu]
    · have hp : 0<u := lt_of_not_ge hu
      simp only [arcFun,not_le.2 (mul_pos (Real.exp_pos s) hp),not_le.2 hp,if_false,zero_add]
      rw [Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]
  have hKc : IsCompact (e.trace s) := by
    rw [←image_arcFun e s]
    exact isCompact_Icc.image_of_continuousOn
      (((continuous_seed_arc he).comp (continuous_const.mul continuous_id)).continuousOn.congr
        (fun u _=>(hEq u).symm))
  let K := (hullNC e s).map W W.continuous
  have hK : (K:Set ℂ)=W '' e.trace s := by
    rw [NonemptyCompacts.coe_map,coe_hullNC he,hKc.isClosed.closure_eq]
  have hRange : range F=pt '' (K:Set ℂ) := by
    rw [hK,←image_arcFun e s,image_image,image_image]
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u,u.2,congrArg (pt ∘ W) (hEq u).symm⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,congrArg (pt ∘ W) (hEq u)⟩
  have h0 : (0:ℂ)∈K := by
    change (0:ℂ)∈(K:Set ℂ)
    rw [hK,←hW];exact mem_image_of_mem W (mem_insert _ _)
  have hRec := (hg.2.2.2 s le_rfl).2.1.1
  obtain ⟨z,hz,hz0⟩ := exists_ne_zero_of_reciprocalDisk hRec (mem_insert _ _)
  have hnon : (pt '' (K:Set ℂ)).Nontrivial := by
    refine ⟨pt 0, mem_image_of_mem pt h0,pt (W z),mem_image_of_mem pt (hK.symm ▸ mem_image_of_mem W hz),?_⟩
    intro h
    exact hz0 (W.injective ((OnePoint.coe_injective h).symm.trans hW.symm))
  exact mem_exteriorHull_of_continuum h0 (hRange ▸ isConnected_range hF) hnon
    (hRange ▸ locallyConnected_range_interval hF)

/-- Equality of the unbounded components forces equality of the
original capacity normalizations. -/
theorem capacity_eq_of_exterior_eq {K L : Set ℂ} {s t : ℝ} {f g : SphereMap}
    (hK : (0:ℂ)∈K) (hL : (0:ℂ)∈L)
    (hf : reciprocalDisk K s f) (hg : reciprocalDisk L t g)
    (he : unboundedComp K=unboundedComp L) : s=t := by
  have himg : recipChart f '' D=recipChart g '' D := by
    change recipChart f '' ball (0:ℂ) 1=recipChart g '' ball (0:ℂ) 1
    rw [image_recipChart hf hK,image_recipChart hg hL]
    unfold recipDom
    rw [he]
  have h0 : recipChart f 0=recipChart g 0 := by
    rw [recipChart_zero hf,recipChart_zero hg]
  have h := QuantumZipper.CA.Kernel.eqOn_of_image_eq_of_deriv_pos
    (differentiableOn_recipChart hf hK) (injOn_recipChart hf hK)
    (differentiableOn_recipChart hg hL) (injOn_recipChart hg hL)
    himg h0 (deriv_recipChart_pos hf) (deriv_recipChart_pos hg)
  have hd := h.deriv isOpen_ball (mem_ball_self one_pos)
  have ef : deriv (recipChart f) 0=(Real.exp (-s):ℂ) := hf.2.2
  have eg : deriv (recipChart g) 0=(Real.exp (-t):ℂ) := hg.2.2
  rw [ef,eg] at hd
  have hexp := Complex.ofReal_injective hd
  have hn := Real.exp_injective hexp
  linarith

/-- The image prefix clock is continuous and strictly increasing
all the way to the prescribed compact exit. -/
theorem image_clock_continuous_strict {e : PlaneRay} (he : GoodRay e) {T : ℝ}
    (hg : e.geometricTo T) (W : ℂ ≃ₜ ℂ) (hW : W 0=0) :
    let θ := fun s=>hullCapacity ((hullNC e s).map W W.continuous)
    ContinuousOn θ (Iic T) ∧ StrictMonoOn θ (Iic T) := by
  dsimp
  let K := fun s=>(hullNC e s).map W W.continuous
  have hKc := continuous_image_hullNC he W
  have hgeo (s : ℝ) (hs : s≤T) : e.geometricTo s := by
    refine ⟨hg.1,hg.2.1.mono (Iic_subset_Iic.2 hs),
      hg.2.2.1.mono (Iic_subset_Iic.2 hs),fun u hu=>?_⟩
    obtain ⟨hx,ht,hc,hstep⟩ := hg.2.2.2 u (hu.trans hs)
    exact ⟨hx,ht,hc.mono (fun r hr=>hr.trans hs),fun r hr=>hstep r (hr.trans hs)⟩
  have hExt (s : ℝ) (hs : s≤T) := image_hull_exterior he (hgeo s hs) W hW
  have hset (s : ℝ) : (K s : Set ℂ)=W '' e.trace s := by
    have hCompact : IsCompact (e.trace s) := by
      have hc : Continuous (fun u : ℝ=>arcFun e 0 (Real.exp s*u)) :=
        (continuous_seed_arc he).comp (continuous_const.mul continuous_id)
      rw [←image_arcFun e s]
      apply isCompact_Icc.image_of_continuousOn
      apply hc.continuousOn.congr
      intro u hu
      by_cases hz : u≤0
      · simp [arcFun,hz,mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le hz]
      · have hp : 0<u := lt_of_not_ge hz
        simp only [arcFun,not_le.2 (mul_pos (Real.exp_pos s) hp),not_le.2 hp,if_false,zero_add]
        rw [Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]
    rw [NonemptyCompacts.coe_map,coe_hullNC he,hCompact.isClosed.closure_eq]
  refine ⟨?_,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    rw [continuous_iff_continuousAt]
    intro s
    rw [ContinuousAt,tendsto_iff_seq_tendsto]
    intro u hu
    exact tendsto_hullCapacity (hExt s s.2) (fun n=>K (u n))
      (fun n=>hExt (u n) (u n).2)
      ((hKc.continuousAt.tendsto).comp (continuous_subtype_val.continuousAt.tendsto.comp hu))
  · intro s hs t ht hst
    apply hullCapacity_lt (hExt s hs) (hExt t ht)
    rw [hset s,hset t,←unboundedComp_chart_image (W:=W) (f:=W) (fun _ _=>rfl),
      ←unboundedComp_chart_image (W:=W) (f:=W) (fun _ _=>rfl)]
    have hsub : unboundedComp (e.trace t)⊆unboundedComp (e.trace s) := by
      apply connectedComponentIn_mono pole
      exact compl_subset_compl.2 (image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 hst.le))))
    have hne : unboundedComp (e.trace t)≠unboundedComp (e.trace s) := by
      intro h
      have hs' := (hg.2.2.2 s hs).2.1.1
      have ht' := (hg.2.2.2 t ht).2.1.1
      exact hst.ne (capacity_eq_of_exterior_eq (mem_insert _ _) (mem_insert _ _) hs' ht' h.symm)
    exact (W.onePointCongr.injective.injOn.image_ssubset_image_iff
      (subset_univ _) (subset_univ _)).2 ⟨hsub,fun h=>hne (Subset.antisymm hsub h)⟩

end IGBlueprint.Lib.N24_3
