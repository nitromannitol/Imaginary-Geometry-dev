import IGBlueprint.Lib.N22_1AbsoluteModeProcesses
import IGBlueprint.Lib.N22_1ModesForceLocalization
import IGBlueprint.Lib.N22_1InitialRecordRestriction
import IGBlueprint.Lib.N22_1InitialModeLocalization
import IGBlueprint.Lib.N22_1AbsoluteSlabKernel

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Every center slab satisfies the actual force equation and reciprocal
integrability through its compact exit, by localization of the
conditional Gaussian first-mode martingales. -/
theorem absolute_slab_force {p : Seed} (hp : p.good) (hu : uu p≠0)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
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
  letI := hK 0
  obtain ⟨E,hE,hUnion,hBound⟩ := initial_mode_localization (P:=P) (K:=K 0) (hA 0) (hM 0) φ
  let S (n : ℕ) := A 0 ⁻¹' E n
  have hSm (n : ℕ) : MeasurableSet (S n) := hA 0 (hE n)
  have hSU : ⋃ n,S n=univ := by
    change (⋃ n,A 0 ⁻¹' E n)=univ
    rw [←preimage_iUnion,hUnion,preimage_univ]
  have hCov (i j : Fin 3) : ∀ᵐ x∂P,kernelEvalCov (K 0) (M 0) (φ i) (φ j) (A 0 x)=
      greenCov (x.1.outside s) (φ i) (φ j) := by
    filter_upwards [hGood,hEval 0 (φ i),hEval 0 (φ j),hEval 0 (φ i+φ j)] with x hx ha hb hc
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
      (fun t ζ=>hQac.ae_le (hEval t ζ)) (fun t=>hQac.ae_le ((hRep t).mono fun _ h=>h.2))
      (Nat.cast_nonneg n) hBnd
  have hForce := modes_force_localization (P:=Q) measurable_fst hp hu hV s hB hVB hC
    (hQac.ae_le hGood) E₀ hE₀ hEa hEg N hNc hNread hMart hBracket
  filter_upwards [hForce,hQac.ae_le hGood] with x hx hg
  simpa only [planeContinuous,if_pos hg.1] using hx

end IGBlueprint.Lib.N22_1
