import IGBlueprint.Lib.N80_5FinJnEru2

/-! # Node 80.5: `ExteriorRayUnique`: uniqueness of node 22.1 for the path, exterior form (3 of 5)

Taken over from the other group, `80.5/ExteriorRayUnique.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Real Classical

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Real

open LQGMetric

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer

/-- Forgetting the initial gap in the actual independent restart
gives the common completed center path law at a deterministic cut. -/
theorem absolute_completed_center_cut {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    P.map (C s)=volume ∧
    ∃ H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath,Measurable H ∧
      P.map (fun z=>(C s z,H z))=volume.prod W ∧
      ∀ᵐ z∂P,∀ u : ℝ≥0,C (s+u) z=C s z+canonBM0 u (H z) := by
  intro P C
  letI := hJ.1
  let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
  let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
    ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  let H := toCPath F hFc
  obtain ⟨hHm,hLaw⟩ := completed_center_restart hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hν hW hW0
  have hInit : C s=ᵐ[P] fun z=>centerValue z.1.1 p s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ.2.1,
      Measure.quasiMeasurePreserving_fst.ae hs] with z hz hsx
    simp [C,completedAbsoluteCenter,extendedCenter,planeContinuous,continuous_stopped_plane hz.1 hz.2.1,min_eq_left hsx]
  have hVol : P.map (C s)=volume := by
    rw [Measure.map_congr hInit]
    change (J.prod ν).map ((fun x : PlaneRay×PlaneField=>centerValue x.1 p s)∘Prod.fst)=_
    have hCM : Measurable (fun x : PlaneRay×PlaneField=>centerValue x.1 p s) :=
      (measurable_centerValue p s).comp measurable_fst
    rw [←Measure.map_map hCM measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,hCenter]
  refine ⟨hVol,H,hHm,?_,?_⟩
  · let A (z : (PlaneRay×PlaneField)×(CPath×CPath)) := (centerValue z.1.1 p s,z.1.1.X s)
    have hAm : Measurable A := ((measurable_centerValue p s).comp measurable_fst.fst).prodMk
      (((measurable_pi_apply s).comp measurable_planeX).comp measurable_fst.fst)
    have hh := congrArg (fun m : Measure ((ℝ×ℝ)×CPath)=>m.map (Prod.map Prod.fst id)) hLaw
    have hm : Measurable (Prod.map Prod.fst id : (ℝ×ℝ)×CPath→ℝ×CPath) :=
      measurable_fst.fst.prodMk measurable_snd
    rw [Measure.map_map hm (hAm.prodMk hHm),←Measure.map_prod_map _ _ measurable_fst measurable_id,
      Measure.map_id,Measure.map_map measurable_fst hAm] at hh
    change P.map (fun z=>(centerValue z.1.1 p s,H z))=(P.map (fun z=>centerValue z.1.1 p s)).prod W at hh
    rw [←Measure.map_congr hInit, hVol] at hh
    exact (Measure.map_congr (hInit.prodMk EventuallyEq.rfl)).trans hh
  · exact ae_of_all _ fun z u=>by
      change C (s+u) z=C s z+(F u z-F 0 z)
      simp [F]

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Real

open LQGMetric

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw QuantumZipper.RS RadTransfer

attribute [local irreducible] completedAbsoluteCenter

theorem absolute_ray_uniqueness_passive {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J) (hJ' : AbsoluteExtLaw Θ p V J')
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hs' : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : ∀ s : ℝ,s ≤ base→J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hδ : 0<δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha0 : ∀ z,0≤a z) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0)
    (hvar : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-base)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) (hρ : p.ρ=0) :
    J.map Prod.fst=J'.map Prod.fst ∧
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
        extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
          (p.ρ≠0→X t z=z.1.1.X t)) ∧
      ∀ s : ℝ,s ≤ base→∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
        (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
        (fun u=>X (s+u) z) := by
  letI := hJ.1
  letI := hJ'.1
  let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := completedAbsoluteCenter p V z.1.1 z.2 t
  let read (z : (PlaneRay×PlaneField)×(CPath×CPath)) : PlaneRay×(CPath×CPath) := (z.1.1,z.2)
  have hRead : Measurable read := measurable_fst.fst.prodMk measurable_snd
  have hCm (t : ℝ) : Measurable (C t) :=
    (measurable_completedAbsoluteCenter p V t).comp hRead
  have hCc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (fun t=>C t z) :=
    continuous_completedAbsoluteCenter p V z.1.1 z.2
  have hr : 0<B⁻¹ := inv_pos.2 hB
  have hCut (s : ℝ) (h : s≤base) := absolute_completed_center_cut hJ (hs s h) (hCenter s h)
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har (by linarith : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s) hν hW hW0
  have hCut' (s : ℝ) (h : s≤base) := absolute_completed_center_cut hJ' (hs' s h) (hCenter' s h)
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har (by linarith : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s) hν hW hW0
  have hLaw := completed_center_path_law hCm hCm (fun s h=>(hCut s h).2) (fun s h=>(hCut' s h).2)
  let X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ := fun _ _=>0
  let F (c : ℝ→ℝ) (t : ℝ) := (c t,(0:ℝ))
  have hF : Measurable F := Measurable.of_eval fun t=>(measurable_pi_apply t).prodMk measurable_const
  have hPath := congrArg (fun m : Measure (ℝ→ℝ)=>m.map F) hLaw
  rw [Measure.map_map hF (Measurable.of_eval hCm),Measure.map_map hF (Measurable.of_eval hCm)] at hPath
  have hPre (J₀ : Measure (PlaneRay×PlaneField)) (hJ₀ : AbsoluteExtLaw Θ p V J₀) :
      ∀ᵐ z∂J₀.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t ∧ (p.ρ≠0→X t z=z.1.1.X t) := by
    letI := hJ₀.1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ₀.2.1] with z hz t ht
    have hh := extended_angles_prefix p hp z.1.1 (z.1.1.exitTime V) (fun u=>bilateralNoise u z.2) (fun _=>0) ht
    refine ⟨?_,fun hn=>False.elim (hn hρ)⟩
    have hu : uu p=0 := by simp [uu,hρ]
    have hcz : C t z=extendedCenter p z.1.1 (z.1.1.exitTime V) (fun u=>bilateralNoise u z.2) t := by
      simp [C,completedAbsoluteCenter,planeContinuous,continuous_stopped_plane hz.1 hz.2.1]
    have hangle := hh.1
    simp only [extendedDriver,hu,zero_mul,sub_zero,add_zero] at hangle ⊢
    rw [hcz]
    exact hangle
  refine ⟨absolute_completed_ray_law hJ hJ' (hCenter' base le_rfl) hCm (fun _=>measurable_const)
    hCm (fun _=>measurable_const) hCc (fun _=>continuous_const) hCc (fun _=>continuous_const)
    (hPre J hJ) (hPre J' hJ') hPath (hCut' base le_rfl).1, X,hPre J hJ,?_⟩
  exact fun _ _=>ae_of_all _ fun _ hn=>False.elim (hn hρ)

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter gapPath

/-- All canonical completions retain the actual pre-exit angles. -/
theorem absolute_completed_gap_prefix {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath) :
    ∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      canonicalExtendedGap p V z.1.1 (H z) t=z.1.1.X t ∧
      extendedDriver p (completedAbsoluteCenter p V z.1.1 z.2) (canonicalExtendedGap p V z.1.1 (H z)) t=z.1.1.U t := by
  letI := hJ.1
  have hPGood : ∀ᵐ z∂J.prod ν,z.1.1.stoppedAt V ∧ z.1.1.admissibleTo (z.1.1.exitTime V) ∧
      (p.ρ=0→z.1.1.passiveTo (z.1.1.exitTime V)) :=
    Measure.quasiMeasurePreserving_fst.ae hJ.2.1
  filter_upwards [hPGood] with z hz t ht
  exact canonical_extended_gap_prefix hp (continuous_stopped_plane hz.1 hz.2.1) z.2 (H z) ht

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter gapPath

/-- The actual exit-future certificate and pre-exit integral
identify the entire continued gap at any earlier admissible cut. -/
theorem absolute_completed_gap_good {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath)
    (hNoise : ∀ z u,canonBM0 u (H z)=entranceFuture bilateralNoise ((planeContinuous z.1.1).exitTime V) u z.2)
    (hEvent : ∀ᵐ z∂J.prod ν,((planeContinuous z.1.1).X ((planeContinuous z.1.1).exitTime V),H z)
      ∈canonicalGapEvent p.q p.ρ p.μ)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hForce : ∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t) :
    ∀ᵐ z∂J.prod ν,GoodGap p.q p.ρ p.μ (canonicalExtendedGap p V z.1.1 (H z) s)
      (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
      (fun u=>canonicalExtendedGap p V z.1.1 (H z) (s+u)) := by
  letI := hJ.1
  have hPGood : ∀ᵐ z∂J.prod ν,z.1.1.stoppedAt V ∧ z.1.1.admissibleTo (z.1.1.exitTime V) ∧
      (p.ρ=0→z.1.1.passiveTo (z.1.1.exitTime V)) :=
    Measure.quasiMeasurePreserving_fst.ae hJ.2.1
  have hPS : ∀ᵐ z∂J.prod ν,s≤z.1.1.exitTime V := Measure.quasiMeasurePreserving_fst.ae hs
  have hPF : ∀ᵐ z∂J.prod ν,noCollisionTime (fun t=>z.1.1.X (s+t)) (z.1.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(z.1.1.exitTime V-s).toNNReal→z.1.1.V (s+t)-z.1.1.V s=
        cotInt (fun u=>z.1.1.X (s+u)) t := Measure.quasiMeasurePreserving_fst.ae hForce
  filter_upwards [hPGood,hPS,hPF,hEvent] with z hz hs hf he
  have hc := continuous_stopped_plane hz.1 hz.2.1
  have hEvent' : (z.1.1.X (z.1.1.exitTime V),H z)∈canonicalGapEvent p.q p.ρ p.μ := by
    simpa only [planeContinuous,if_pos hc] using he
  have hNoise' (u : ℝ≥0) : canonBM0 u (H z)=entranceFuture bilateralNoise (z.1.1.exitTime V) u z.2 := by
    simpa only [planeContinuous,if_pos hc] using hNoise z u
  have hRange (t : ℝ) (ht : t≤z.1.1.exitTime V) : z.1.1.X t∈Icc 0 (2*π) := by
    simpa [fullTurn] using (hz.2.1.1.2.2.2 t ht).1
  have hN (t : ℝ≥0) (ht : t≤(z.1.1.exitTime V-s).toNNReal) :
      noCollisionTime (fun u=>z.1.1.X (s+u)) t := noCollisionTime_mono hf.1 ht
  exact canonical_extended_gap_equation hp hc z.2 (H z) hs hRange hN hf.2 hEvent' hNoise'

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] gapPath

/-- The independent future of the bilateral sample at the actual exit
has the canonical gap certificate for the actual exit angle. -/
theorem absolute_exit_future {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν) :
    ∃ H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath,Measurable H ∧
      (∀ z u,canonBM0 u (H z)=entranceFuture bilateralNoise ((planeContinuous z.1.1).exitTime V) u z.2) ∧
      ∀ᵐ z∂J.prod ν,((planeContinuous z.1.1).X ((planeContinuous z.1.1).exitTime V),H z)
        ∈canonicalGapEvent p.q p.ρ p.μ := by
  letI := hJ.1
  let R (x : PlaneRay×PlaneField) := planeContinuous x.1
  have hR : Measurable R := measurable_planeContinuous.comp measurable_fst
  let T (x : PlaneRay×PlaneField) := (R x).exitTime V
  have hT : Measurable T := (measurable_exitTime_version V).comp measurable_fst
  let Z (x : PlaneRay×PlaneField) := (R x).X (T x)
  have hZ : Measurable Z := (measurable_planeEval hR (fun _=>planeContinuous_cont _) hT).2.1
  obtain ⟨W,hW,H,hH,hWB,hHread,hPair⟩ := random_future_cpath (P:=J) (Q:=ν)
    measurable_bilateralNoise continuous_bilateralNoise hν hT
  letI := hW
  have hProd : (J.prod ν).map (fun z=>(Z z.1,H z))=(J.map Z).prod W := by
    have hm : Measurable (Prod.map Z id : (PlaneRay×PlaneField)×CPath→ℝ×CPath) :=
      (hZ.comp measurable_fst).prodMk measurable_snd
    have h := congrArg (fun m : Measure ((PlaneRay×PlaneField)×CPath)=>m.map (Prod.map Z id)) hPair
    rw [Measure.map_map hm (measurable_fst.prodMk hH),←Measure.map_prod_map _ _ hZ measurable_id,Measure.map_id] at h
    exact h
  have hZrange : ∀ᵐ x∂J,Z x∈Icc 0 (2*π) := by
    filter_upwards [hJ.2.1] with x hx
    simp only [Z,T,R,planeContinuous,if_pos (continuous_stopped_plane hx.1 hx.2.1)]
    simpa [fullTurn] using (hx.2.1.1.2.2.2 _ le_rfl).1
  refine ⟨H,hH,hHread,?_⟩
  have hS := measurableSet_canonicalGapEvent (μ:=p.μ) hp.1 hp.2
  apply (ae_map_iff ((hZ.comp measurable_fst).prodMk hH).aemeasurable hS).1
  change ∀ᵐ z∂(J.prod ν).map (fun z=>(Z z.1,H z)),z∈canonicalGapEvent p.q p.ρ p.μ
  rw [hProd,Measure.ae_prod_mem_iff_ae_ae_mem hS]
  filter_upwards [(ae_map_iff hZ.aemeasurable measurableSet_Icc).2 hZrange] with x hx
  filter_upwards [ae_fin_eq (q:=p.q) (μ:=p.μ) hWB measurable_canonBM0 continuous_canonBM0 hp.2 hx] with w hw
  have hh := goodGap_gapPath continuous_canonBM0 hp.2 hw.1 hw.2
  exact ⟨hw.1,fun r=>hh.2.2.2 (r:ℝ).toNNReal⟩

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] canonicalExtendedGap completedAbsoluteCenter

/-- Continue the actual stopped gap using the same bilateral sample
as the completed center, preserving every genuine early-cut equation. -/
theorem exists_absolute_completed_gap {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ t,Measurable (X t)) ∧ (∀ z,Continuous (fun t=>X t z)) ∧
      (∀ᵐ z∂P,∀ t : ℝ,t≤z.1.1.exitTime V→X t z=z.1.1.X t ∧
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t) ∧
      ∀ s : ℝ,(∀ᵐ x∂J,s≤x.1.exitTime V)→
        (∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
          ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=
            cotInt (fun u=>x.1.X (s+u)) t)→
        ∀ᵐ z∂P,GoodGap p.q p.ρ p.μ (X s z)
          (fun u=>C (s+u) z-C s z) (fun u=>X (s+u) z) := by
  intro P C
  letI := hJ.1
  obtain ⟨H,hH,hNoise,hEvent⟩ := absolute_exit_future hp hJ hν
  let X (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := canonicalExtendedGap p V z.1.1 (H z) t
  have hXm (t : ℝ) : Measurable (X t) :=
    (measurable_canonicalExtendedGap p hp V t).comp (measurable_fst.fst.prodMk hH)
  have hXc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (fun t=>X t z) :=
    continuous_canonicalExtendedGap p hp V z.1.1 (H z)
  refine ⟨X,hXm,hXc,absolute_completed_gap_prefix hp hJ H,?_⟩
  intro s hs hForce
  exact absolute_completed_gap_good hp hJ H hNoise hEvent hs hForce

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

open InteractingSLE InteractingSLE.WholeField LQGMetric

/-- Use the common bilateral continuation to obtain the actual
Brownian restart of each center-gap pair at every early cut. -/
theorem absolute_completed_restart_data {Θ : Set ℂ} {p : Seed} (hp : p.good)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hForce : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-base)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    let P := J.prod ν
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    (∀ s : ℝ,s ≤ base→P.map (C s)=volume) ∧
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ t,Measurable (X t)) ∧ (∀ z,Continuous (fun t=>X t z)) ∧
      (∀ᵐ z∂P,∀ t : ℝ,t≤z.1.1.exitTime V→X t z=z.1.1.X t ∧
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t) ∧
      ∀ s : ℝ,s ≤ base→∃ H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath,Measurable H ∧
        P.map (fun z=>((C s z,X s z),H z))=(P.map (fun z=>(C s z,X s z))).prod W ∧
        ∀ᵐ z∂P,(∀ u : ℝ≥0,C (s+u) z=C s z+canonBM0 u (H z)) ∧
          GoodGap p.q p.ρ p.μ (X s z) (fun u=>canonBM0 u (H z)) (fun u=>X (s+u) z) := by
  intro P C
  letI := hJ.1
  have hCont : ∀ᵐ x∂J,x.1∈planeCont :=
    hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  have hInit (s : ℝ) (h : s≤base) : C s=ᵐ[P] fun z=>centerValue z.1.1 p s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hCont,
      Measure.quasiMeasurePreserving_fst.ae (hs s h)] with z hz hsz
    simp [C,completedAbsoluteCenter,extendedCenter,planeContinuous,hz,min_eq_left hsz]
  refine ⟨?_,?_⟩
  · intro s h
    rw [Measure.map_congr (hInit s h)]
    change (J.prod ν).map ((fun x : PlaneRay×PlaneField=>centerValue x.1 p s)∘Prod.fst)=_
    have hCM : Measurable (fun x : PlaneRay×PlaneField=>centerValue x.1 p s) :=
      (measurable_centerValue p s).comp measurable_fst
    rw [←Measure.map_map hCM measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,hCenter s h]
  obtain ⟨X,hX,hXc,hPre,hGap⟩ := exists_absolute_completed_gap hp hJ hν
  refine ⟨X,hX,hXc,hPre,?_⟩
  intro s h
  have hvar' : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s := by linarith
  let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
  let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
    ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  let H := toCPath F hFc
  obtain ⟨hHm,hLaw⟩ := completed_center_restart hJ (hs s h) (hCenter s h)
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar' hν hW hW0
  have hPair : (fun z=> (C s z,X s z))=ᵐ[P] fun z=>(centerValue z.1.1 p s,z.1.1.X s) := by
    filter_upwards [hInit s h,hPre,Measure.quasiMeasurePreserving_fst.ae (hs s h)] with z hz hp hs
    exact Prod.ext hz (hp s hs).1
  have hJoint : (fun z=>((C s z,X s z),H z))=ᵐ[P]
      fun z=>((centerValue z.1.1 p s,z.1.1.X s),H z) := hPair.prodMk EventuallyEq.rfl
  refine ⟨H,hHm,?_,?_⟩
  · rw [Measure.map_congr hJoint,Measure.map_congr hPair]
    exact hLaw
  · filter_upwards [hGap s (hs s h) (hForce s h)] with z hz
    have hRead (u : ℝ≥0) : canonBM0 u (H z)=C (s+u) z-C s z := by
      change F u z-F 0 z=C (s+u) z-C s z
      simp [F]
    refine ⟨fun u=>by rw [hRead];ring,?_⟩
    have he : (fun u=>canonBM0 u (H z))=fun u : ℝ≥0=>C (s+u) z-C s z := funext hRead
    rw [he]
    exact hz

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex

open scoped ENNReal NNReal Real

open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Every center slab satisfies the actual force equation and reciprocal
integrability through its compact exit, by localization of the
conditional Gaussian first-mode martingales. -/
theorem absolute_slab_force {Θ : Set ℂ} {p : Seed} (hp : p.good) (hu : uu p≠0)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hδ : 0≤δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0) {l r : ℝ} (hlr : l<r) :
    let P := (ENNReal.ofReal (r-l))⁻¹ • J.restrict
      ((fun x=>centerValue x.1 p s) ⁻¹' Icc l r)
    ∀ᵐ x∂P,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→
        x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t := by
  intro P
  obtain ⟨hP,hPac,hKernel⟩ := absolute_slab_kernel hJ hs hCenter hlr
  letI := hP
  have hGood : ∀ᵐ x∂P,x.1∈planeCont ∧ x.1.stoppedAt V ∧
      x.1.admissibleTo (x.1.exitTime V) ∧ s≤x.1.exitTime V :=
    hPac.ae_le (by
      filter_upwards [hJ.2.1,hs] with x hx ht
      exact ⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,hx.2.1,ht⟩)
  choose A hA hObs K hK M hM hGiven hEval hRep using hKernel
  obtain ⟨g₀,hg₀,hgEq⟩ := absolute_initial_record_read
    (hGood.mono fun x hx=>⟨hx.1,hx.2.2.2⟩) A hObs
  let φ (i : Fin 3) := planeTest (![a,f,g] i)
  have hΘt : ∀ i : Fin 3,tsupport (planeTest (![a,f,g] i))⊆Θ := by
    intro i
    fin_cases i
    · exact planeTest_sub hB hδB a has
    · exact planeTest_sub hB hδB f (fun z hz=>by rw [hfr,has z hz,zero_mul])
    · exact planeTest_sub hB hδB g (fun z hz=>by rw [hgi,has z hz,zero_mul])
  letI := hK 0
  obtain ⟨E,hE,hUnion,hBound⟩ := initial_mode_localization (P:=P) (K:=K 0) (hA 0) (hM 0) φ
  let S (n : ℕ) := A 0 ⁻¹' E n
  have hSm (n : ℕ) : MeasurableSet (S n) := hA 0 (hE n)
  have hSU : ⋃ n,S n=univ := by
    change (⋃ n,A 0 ⁻¹' E n)=univ
    rw [←preimage_iUnion,hUnion,preimage_univ]
  have hCov (i j : Fin 3) : ∀ᵐ x∂P,kernelEvalCov (K 0) (M 0) (φ i) (φ j) (A 0 x)=
      greenCov (x.1.outside s) (φ i) (φ j) := by
    filter_upwards [hGood,hEval 0 (φ i) (hΘt i),hEval 0 (φ j) (hΘt j),hEval 0 (φ i+φ j) (ts_add _ _ (hΘt i) (hΘt j))] with x hx ha hb hc
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.2.1.1 hx.2.2.2
    let W : Window := ⟨x.1.outside s,(isClosed_trace _ _ hg.1 hg.2.2.1).isOpen_compl⟩
    have hW : ZBAdmissible W := trace_zbAdmissible_to hg
    have hWne : (points W).Nonempty := by
      refine ⟨((B+1:ℝ):ℂ),?_⟩
      intro hz
      have hh := (stopped_capacity_upper hV hx.2.1 hx.2.2.1 hB hVB).2 _ hx.2.2.2 hz
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<B+1)] at hh
      linarith
    have hPos (ζ : PlaneTest) : 0≤greenCov (points W) ζ ζ := by
      rw [plane_ambient_cov_eq_inner hW]
      exact real_inner_self_nonneg
    simp only [NNReal.coe_zero,add_zero,min_eq_left hx.2.2.2] at ha hb hc
    unfold kernelEvalCov
    rw [kernelEvalVar_eq _ _ _ (hPos _) hc,kernelEvalVar_eq _ _ _ (hPos _) ha,kernelEvalVar_eq _ _ _ (hPos _) hb]
    have h := plane_cov_linear_combination hW hWne (φ i) (φ j) 1 1
    simp only [one_smul,one_pow,one_mul,mul_one] at h
    change _/2=greenCov (points W) (φ i) (φ j)
    rw [h]
    ring
  have hCovAll := ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>hCov i j
  apply ae_of_normalized_exhaustion hSm hSU
  intro n hn
  let Q := (P (S n))⁻¹ • P.restrict (S n)
  have hQ (t : ℝ≥0) : IsProbabilityMeasure Q ∧ Q≪P ∧ Given Q (A t) Prod.snd (K t) := by
    letI := hK t
    exact given_normalized_initial_record (hA 0) (hA t) measurable_snd (K t) (hGiven t)
      hg₀ (hgEq t) (hE n) hn
  letI := (hQ 0).1
  have hQac := (hQ 0).2.1
  have hBnd : ∀ᵐ x∂Q,∀ i j : Fin 3,
      |M 0 (A 0 x) (φ i)|≤(n:ℝ) ∧
      |greenCov (x.1.outside s) (φ i) (φ j)|≤(n:ℝ) := by
    filter_upwards [Measure.smul_absolutelyContinuous.ae_le (hBound n),hQac.ae_le hCovAll] with x hb hc
    intro i j
    rw [←hc i j]
    exact hb i j
  obtain ⟨E₀,hE₀,hEa,hEg,N,hNc,hNread,hMart,hBracket⟩ :=
    absolute_mode_processes (P:=Q) measurable_fst measurable_snd p hV s (hQac.ae_le hGood)
      hB hVB hδ hδB a f g ha has har hfr hgi A hA
      (fun t=>hQac.ae_le (hObs t)) K hK M hM (fun t=>(hQ t).2.2)
      (fun t ζ hζ=>hQac.ae_le (hEval t ζ hζ)) (fun t=>hQac.ae_le ((hRep t).mono fun _ h=>h.2))
      (Nat.cast_nonneg n) hBnd
  have hForce := modes_force_localization (P:=Q) measurable_fst hp hu hV s hB hVB hC
    (hQac.ae_le hGood) E₀ hE₀ hEa hEg N hNc hNread hMart hBracket
  filter_upwards [hForce,hQac.ae_le hGood] with x hx hg
  simpa only [planeContinuous,if_pos hg.1] using hx

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Real

open LQGMetric

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- The force equation on normalized center slabs is an almost-sure
equation of the full sigma-finite absolute intensity. -/
theorem absolute_force {Θ : Set ℂ} {p : Seed} (hp : p.good) (hu : uu p≠0)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hδ : 0≤δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0) :
    ∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→
        x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t := by
  let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
  let E (n : ℕ) := C ⁻¹' Icc (-(n+1:ℝ)) (n+1)
  have hCmeas : Measurable C := (measurable_centerValue p s).comp measurable_fst
  have hE (n : ℕ) : MeasurableSet (E n) := hCmeas measurableSet_Icc
  have hU : ⋃ n,E n=univ := by
    ext x
    simp only [mem_iUnion,mem_preimage,mem_Icc,mem_univ,iff_true,E]
    obtain ⟨n,hn⟩ := exists_nat_gt |C x|
    exact ⟨n,by linarith [neg_abs_le (C x)],by linarith [le_abs_self (C x)]⟩
  rw [←Measure.restrict_univ (μ:=J),←hU,ae_restrict_iUnion_iff]
  intro n
  let c := ENNReal.ofReal ((n+1:ℝ)-(-(n+1:ℝ)))
  have hn : (0:ℝ)≤(n:ℝ) := by positivity
  have hc0 : c≠0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hct : c≠∞ := ENNReal.ofReal_ne_top
  have h := absolute_slab_force hp hu hJ hs hCenter hV hB hVB hδ hδB a f g ha has har hfr hgi hC
    (show -(n+1:ℝ)<n+1 by linarith)
  have hEq : J.restrict (E n)=c • (c⁻¹ • J.restrict (E n)) := by
    rw [smul_smul,ENNReal.mul_inv_cancel hc0 hct,one_smul]
  rw [hEq]
  exact Measure.smul_absolutelyContinuous.ae_le h

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Real

open LQGMetric

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw QuantumZipper.RS RadTransfer

attribute [local irreducible] completedAbsoluteCenter

theorem absolute_ray_uniqueness_active {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J) (hJ' : AbsoluteExtLaw Θ p V J')
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hs' : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : ∀ s : ℝ,s ≤ base→J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hδ : 0<δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha0 : ∀ z,0≤a z) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0)
    (hvar : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-base)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) (hρ : p.ρ≠0) :
    J.map Prod.fst=J'.map Prod.fst ∧
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
        extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
          (p.ρ≠0→X t z=z.1.1.X t)) ∧
      ∀ s : ℝ,s ≤ base→∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
        (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
        (fun u=>X (s+u) z) := by
  letI := hJ.1
  letI := hJ'.1
  let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := completedAbsoluteCenter p V z.1.1 z.2 t
  let read (z : (PlaneRay×PlaneField)×(CPath×CPath)) : PlaneRay×(CPath×CPath) := (z.1.1,z.2)
  have hRead : Measurable read := measurable_fst.fst.prodMk measurable_snd
  have hCm (t : ℝ) : Measurable (C t) :=
    (measurable_completedAbsoluteCenter p V t).comp hRead
  have hCc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (fun t=>C t z) :=
    continuous_completedAbsoluteCenter p V z.1.1 z.2
  have hr : 0<B⁻¹ := inv_pos.2 hB
  have hu : uu p≠0 := by unfold uu;exact div_ne_zero hρ (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.2 hp.1))
  have hForce (s : ℝ) (h : s≤base) := absolute_force hp hu hJ (hs s h) (hCenter s h)
    hV hB hVB hδ.le hδB a f g ha has har hfr hgi hC
  have hForce' (s : ℝ) (h : s≤base) := absolute_force hp hu hJ' (hs' s h) (hCenter' s h)
    hV hB hVB hδ.le hδB a f g ha has har hfr hgi hC
  obtain ⟨hVol,X,hX,hXc,hPre,hCut⟩ := absolute_completed_restart_data hp hJ hs hCenter hForce
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har hvar hν hW hW0
  obtain ⟨hVol',Y,hY,hYc,hPre',hCut'⟩ := absolute_completed_restart_data hp hJ' hs' hCenter' hForce'
    hV hB hVB hr le_rfl hδ hδB a ha0 ha has har hvar hν hW hW0
  have hRest := completed_stationary_restart hp.1 hp.2 hW hW0 hCm hX hVol hCut
  have hRest' := completed_stationary_restart hp.1 hp.2 hW hW0 hCm hY hVol' hCut'
  have hLaw := absolute_completed_path_law hp.1 hp.2 (c₀:=1) hCm hX hCm hY
    (fun s h=>by simpa only [one_mul] using hRest s h) (fun s h=>by simpa only [one_mul] using hRest' s h)
  refine ⟨absolute_completed_ray_law hJ hJ' (hCenter' base le_rfl) hCm hX hCm hY hCc hXc hCc hYc
    (hPre.mono fun z hz t ht=>⟨(hz t ht).2,fun _=>(hz t ht).1⟩)
    (hPre'.mono fun z hz t ht=>⟨(hz t ht).2,fun _=>(hz t ht).1⟩) hLaw (hVol' base le_rfl),
    X,hPre.mono (fun z hz t ht=>⟨(hz t ht).2,fun _=>(hz t ht).1⟩),?_⟩
  intro s hs₀
  obtain ⟨H,hH,hPair,hGood⟩ := hCut s hs₀
  filter_upwards [hGood,hPre,Measure.quasiMeasurePreserving_fst.ae (hs s hs₀)] with z hz hp hsx hn
  have hNoise : (fun u=>canonBM0 u (H z))=fun u : ℝ≥0=>C (s+u) z-C s z := by
    funext u
    have he : C (s+u) z=C s z+canonBM0 u (H z) := hz.1 u
    rw [he]
    ring
  have h := hz.2
  rw [(hp s hsx).1,hNoise] at h
  exact h

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Real

open LQGMetric

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw QuantumZipper.RS RadTransfer

attribute [local irreducible] completedAbsoluteCenter

/-- Every absolute compact-exit prescription with the common center
intensity has the same stopped ray law. Retain one complete angle
realization for the subsequent conditional field comparison. -/
theorem absolute_ray_uniqueness {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J) (hJ' : AbsoluteExtLaw Θ p V J')
    {base : ℝ} (hs : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J,s≤x.1.exitTime V)
    (hs' : ∀ s : ℝ,s ≤ base→∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : ∀ s : ℝ,s ≤ base→J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : ∀ s : ℝ,s ≤ base→J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hδ : 0<δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha0 : ∀ z,0≤a z) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0)
    (hvar : 0≤greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-base)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) :
    J.map Prod.fst=J'.map Prod.fst ∧
    ∃ X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ,
      (∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
        extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
          (p.ρ≠0→X t z=z.1.1.X t)) ∧
      ∀ s : ℝ,s ≤ base→∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
        (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
        (fun u=>X (s+u) z) := by
  by_cases hρ:p.ρ=0
  · exact absolute_ray_uniqueness_passive hp hJ hJ' hs hs' hCenter hCenter' hV hB hVB hδ hδB a f g ha0 ha has har hfr hgi hC hvar hν hW hW0 hρ
  · exact absolute_ray_uniqueness_active hp hJ hJ' hs hs' hCenter hCenter' hV hB hVB hδ hδB a f g ha0 ha has har hfr hgi hC hvar hν hW hW0 hρ

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex

open scoped NNReal ENNReal Real Classical

open LQGMetric

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 OneRad QuantumZipper.RS RadTransfer

open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar

end IGBlueprint.Lib.N22_1.Ext

end

end
