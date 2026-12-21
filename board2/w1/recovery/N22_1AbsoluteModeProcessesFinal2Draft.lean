import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N22_1StoppedModePhysical
import IGBlueprint.Lib.N22_1StoppedBracketRead
import IGBlueprint.Lib.N22_1StoppedAnglesRead
import IGBlueprint.Lib.N22_1StoppedCenterRead
import IGBlueprint.Lib.N22_1KernelCovariance
import IGBlueprint.Lib.N22_1FieldBracketMartingales
import IGBlueprint.Lib.N21_1DiskKilled

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 Semimart

/-- The three exterior modes of an arbitrary actual finite restriction
of an absolute exit law are continuous martingales with their actual
mixed stopped brackets, on bounded initial observations. -/
theorem absolute_mode_processes {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω→PlaneRay} (hR : Measurable R)
    {G : Ω→PlaneField} (hG : Measurable G) (p : Seed) {V : Window} (hV : 0∈points V) (s : ℝ)
    (hGood : ∀ᵐ x∂P,R x∈planeCont ∧ (R x).stoppedAt V ∧
        (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V)
    {B δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B) (hδ : 0≤δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (A : ℝ≥0→Ω→MarkedHistory) (hA : ∀ t,Measurable (A t))
    (hObs : ∀ t : ℝ≥0,A t=ᵐ[P] fun x=>(min (s+t) ((R x).exitTime V),
      (R x).absolute (min (s+t) ((R x).exitTime V))))
    (K : ℝ≥0→Kernel MarkedHistory PlaneField) (hK : ∀ t,IsMarkovKernel (K t))
    (M₀ : ℝ≥0→MarkedHistory→PlaneField) (hM₀ : ∀ t,Measurable (M₀ t))
    (hGiven : ∀ t,Given P (A t) G (K t))
    (hEval : ∀ (t : ℝ≥0) (φ : PlaneTest),∀ᵐ x∂P,
      ((K t) (A t x)).map (fun z=>z φ)=gaussianReal (M₀ t (A t x) φ)
        (greenCov ((R x).outside (min (s+t) ((R x).exitTime V))) φ φ).toNNReal)
    (hRep : ∀ t : ℝ≥0,∀ᵐ x∂P,Represents (M₀ t (A t x))
      ((R x).outside (min (s+t) ((R x).exitTime V))) ((R x).mean p (min (s+t) ((R x).exitTime V))))
    {D : ℝ} (hD : 0≤D)
    (hBound : ∀ᵐ x∂P,∀ i j : Fin 3,
      |M₀ 0 (A 0 x) (planeTest (![a,f,g] i))|≤D ∧
      |greenCov ((R x).outside s) (planeTest (![a,f,g] i)) (planeTest (![a,f,g] j))|≤D) :
    let F₀ := absoluteExitFiltration P R (hGood.mono fun _ hx=>hx.1)
    let F : Filtration ℝ≥0 mΩ :=
      ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
    let T (x : Ω) := ((planeContinuous (R x)).exitTime V-s).toNNReal
    let C := ∫ z,a z*‖z‖^2
    ∃ E : Set Ω,MeasurableSet[F 0] E ∧ (∀ᵐ x∂P,x∈E) ∧
      (∀ x∈E,R x∈planeCont ∧ (R x).stoppedAt V ∧ (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V) ∧
      ∃ M : Fin 3→ℝ≥0→Ω→ℝ,
        (∀ i x,Continuous (M i · x)) ∧
        (∀ x∈E,∀ t i,M i t x=stoppedPhysicalMode p C (R x) (s+min t (T x)) i) ∧
        let d (u : ℝ) (x : Ω) : Fin 3→ℝ :=
          ![1,Real.exp (s+u)*Real.cos ((planeContinuous (R x)).U (s+u))*C,
            -Real.exp (s+u)*Real.sin ((planeContinuous (R x)).U (s+u))*C]
        let density (i j : Fin 3) (u : ℝ) (x : Ω) :=
          if x∈E ∧ u∈Icc 0 (T x:ℝ) then d u x i*d u x j else 0
        (∀ i,Martingale (M i) F P) ∧
        ∀ i j,Martingale (fun t x=>M i t x*M j t x-Semimart.Ab density i j t x) F P := by
  intro F₀ F T C
  let tests : Fin 3→TestOn puncPlane := ![a,f,g]
  let φ (i : Fin 3) := planeTest (tests i)
  let u (t : ℝ≥0) (x : Ω) := s+((min t (T x):ℝ≥0):ℝ)
  have hRead (t : ℝ≥0) : F t=readSigma P (A t) := by
    have he := exit_clock_readSigma (hGood.mono fun _ hx=>⟨hx.1,hx.2.1⟩) (s+t)
    change readSigma P (fun x=>(R x).absolute (s+t))=_
    rw [←he]
    exact (N21_1Pair.disk_readSigma_congr (hObs t)).symm
  have hu (t : ℝ≥0) : ∀ᵐ x∂P,u t x=min (s+t) ((R x).exitTime V) := by
    filter_upwards [hGood] with x hx
    change s+((min t ((planeContinuous (R x)).exitTime V-s).toNNReal:ℝ≥0):ℝ)=_
    rw [planeContinuous,if_pos hx.1,NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.2 hx.2.2.2),
      add_min,add_sub_cancel]
  have hMean (t : ℝ≥0) : ∀ᵐ x∂P,∀ i,M₀ t (A t x) (φ i)=stoppedPhysicalMode p C (R x) (u t x) i := by
    filter_upwards [hGood,hu t,hRep t] with x hx ht hm
    rw [ht]
    let v := min (s+t) ((R x).exitTime V)
    have hv : v≤(R x).exitTime V := min_le_right _ _
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.2.1.1 hv
    exact stoppedPhysicalMode_eq p hB hδ hδB
      ((stopped_capacity_upper hV hx.2.1 hx.2.2.1 hB hVB).2 _ hv) hg a f g ha has har hfr hgi hm
  let Z (t : ℝ≥0) (x : Ω) := M₀ t (A t x)
  have hZm (t : ℝ≥0) (i : Fin 3) : Measurable (fun x=>Z t x (φ i)) :=
    ((measurable_distOn_apply _).comp (hM₀ t)).comp (hA t)
  have hZr (t : ℝ≥0) (i : Fin 3) : Measurable[F t] (fun x=>Z t x (φ i)) := by
    rw [hRead]
    exact measurable_readSigma P ((measurable_distOn_apply _).comp (hM₀ t)) (hZm t i) (fun _=>rfl)
  -- The countable set of rational reads gives a simultaneous continuous
  -- version on an initial conull event.
  have hRat := ae_all_iff.2 (fun q : ℚ=>hMean (q:ℝ).toNNReal)
  let Cov₀ (i j : Fin 3) (x : Ω) := kernelEvalCov (K 0) (M₀ 0) (φ i) (φ j) (A 0 x)
  have hCov₀ (i j : Fin 3) : Measurable[F 0] (Cov₀ i j) := by
    letI := hK 0
    have hm := measurable_kernelEvalCov (K 0) (hM₀ 0) (φ i) (φ j)
    rw [hRead]
    exact measurable_readSigma P hm (hm.comp (hA 0)) (fun _=>rfl)
  have hCovEq (i j : Fin 3) : ∀ᵐ x∂P,Cov₀ i j x=greenCov ((R x).outside s) (φ i) (φ j) := by
    filter_upwards [hGood,hEval 0 (φ i),hEval 0 (φ j),hEval 0 (φ i+φ j)] with x hx ha hb hc
    have hsx := hx.2.2.2
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.2.1.1 hsx
    let W : Window := ⟨(R x).outside s,(isClosed_trace _ _ hg.1 hg.2.2.1).isOpen_compl⟩
    have hW : ZBAdmissible W := trace_zbAdmissible_to hg
    have hWne : (points W).Nonempty := by
      refine ⟨((B+1:ℝ):ℂ),?_⟩
      intro hz
      have hh := (stopped_capacity_upper hV hx.2.1 hx.2.2.1 hB hVB).2 _ hsx hz
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<B+1)] at hh
      linarith
    have hPos (ζ : PlaneTest) : 0≤greenCov (points W) ζ ζ := by
      rw [plane_ambient_cov_eq_inner hW]
      exact real_inner_self_nonneg
    simp only [NNReal.coe_zero,add_zero,min_eq_left hsx] at ha hb hc
    unfold Cov₀ kernelEvalCov
    rw [kernelEvalVar_eq _ _ _ (hPos _) hc,kernelEvalVar_eq _ _ _ (hPos _) ha,kernelEvalVar_eq _ _ _ (hPos _) hb]
    have h := plane_cov_linear_combination hW hWne (φ i) (φ j) 1 1
    simp only [one_smul,one_pow,one_mul,mul_one] at h
    change _/2=greenCov (points W) (φ i) (φ j)
    rw [h]
    ring
  have hCovAll := ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>hCovEq i j
  have hAll : ∀ᵐ x∂P,(R x∈planeCont ∧ (R x).stoppedAt V ∧
      (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V) ∧
      (∀ q : ℚ,∀ i,Z (q:ℝ).toNNReal x (φ i)=stoppedPhysicalMode p C (R x) (u (q:ℝ).toNNReal x) i) ∧
      (∀ i j,Cov₀ i j x=greenCov ((R x).outside s) (φ i) (φ j)) :=
    hGood.and (hRat.and hCovAll)
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hAll)
  let E := Nᶜ
  have hEae : ∀ᵐ x∂P,x∈E := measure_eq_zero_iff_ae_notMem.1 hN0
  have hEm : MeasurableSet E := hNm.compl
  have hE : MeasurableSet[F 0] E := by
    rw [hRead]
    exact measurableSet_readSigma_of_ae P _ hEm hEae
  have hEx (x : Ω) (hx : x∈E) := by
    have hh : (R x∈planeCont ∧ (R x).stoppedAt V ∧ (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V) ∧
      (∀ q : ℚ,∀ i,Z (q:ℝ).toNNReal x (φ i)=stoppedPhysicalMode p C (R x) (u (q:ℝ).toNNReal x) i) ∧
      (∀ i j,Cov₀ i j x=greenCov ((R x).outside s) (φ i) (φ j)) := by
      by_contra hn
      exact hx (hN hn)
    exact hh
  have hEgood (x : Ω) (hx : x∈E) := (hEx x hx).1
  let M (i : Fin 3) (t : ℝ≥0) := E.indicator (fun x=>stoppedPhysicalMode p C (R x) (u t x) i)
  have hUT (x : Ω) (hx : x∈E) : (T x:ℝ)=(R x).exitTime V-s := by
    rw [show T x=((planeContinuous (R x)).exitTime V-s).toNNReal from rfl,
      planeContinuous,if_pos (hEgood x hx).1,Real.coe_toNNReal _ (sub_nonneg.2 (hEgood x hx).2.2.2)]
  have huOn (x : Ω) (hx : x∈E) : MapsTo (fun t : ℝ≥0=>u t x) univ (Icc s ((R x).exitTime V)) := by
    intro t _
    refine ⟨le_add_of_nonneg_right (min t (T x)).2,?_⟩
    have ht := NNReal.coe_le_coe.2 (min_le_right t (T x))
    rw [hUT x hx] at ht
    dsimp [u]
    linarith
  have hMc (i : Fin 3) (x : Ω) : Continuous (M i · x) := by
    by_cases hx:x∈E
    · have h := continuousOn_stoppedPhysicalMode (hEgood x hx).2.2.2 (hEgood x hx).2.2.1.1 (hEgood x hx).1 p C i
      have hc : Continuous (fun t : ℝ≥0=>u t x) := continuous_const.add (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
      have hc' := h.comp hc.continuousOn (huOn x hx)
      simpa [M,hx,Function.comp_def] using continuousOn_univ.1 hc'
    · simpa [M,hx] using (continuous_const : Continuous (fun _ : ℝ≥0=>(0:ℝ)))
  have hMad (i : Fin 3) : StronglyAdapted F (M i) := by
    intro t
    apply Measurable.stronglyMeasurable
    obtain ⟨q,_,hqt,hq⟩ := Real.exists_seq_rat_strictMono_tendsto (t:ℝ)
    let v (n : ℕ) := (q n:ℝ).toNNReal
    have hv (n : ℕ) : v n≤t := Real.toNNReal_le_iff_le_coe.2 (hqt n).le
    have hvm (n : ℕ) : Measurable[F t] (E.indicator (fun x=>Z (v n) x (φ i))) :=
      ((hZr (v n) i).mono (F.mono (hv n)) le_rfl).indicator (F.mono bot_le _ hE)
    letI := F t
    apply measurable_of_tendsto_metrizable hvm
    apply tendsto_pi_nhds.2
    intro x
    have ht : Tendsto v atTop (𝓝 t) := by
      have hh := continuous_real_toNNReal.continuousAt.tendsto.comp hq
      simpa [v,Real.toNNReal_coe,Function.comp_def] using hh
    have hc := (hMc i x).continuousAt.tendsto.comp ht
    apply hc.congr
    intro n
    by_cases hx:x∈E
    · simp [M,hx,v,(hEx x hx).2.1 (q n) i]
    · simp [M,hx]
  -- The covariance and driver bracket are read from the same stopped law.
  let W (t : ℝ≥0) (x : Ω) := if hx:x∈E then win ((R x).outside (u t x)) else dWin
  have hWpt (t : ℝ≥0) (x : Ω) (hx : x∈E) : points (W t x)=(R x).outside (u t x) := by
    have hg := N30_1PastGeometry.geometricTo_mono (hEgood x hx).2.2.1.1 (huOn x hx (mem_univ t)).2
    rw [show W t x=win ((R x).outside (u t x)) from dif_pos hx]
    exact (isClosed_trace _ _ hg.1 hg.2.2.1).isOpen_compl.interior_eq
  have hW (t : ℝ≥0) (x : Ω) : ZBAdmissible (W t x) ∧ (points (W t x)).Nonempty := by
    by_cases hx:x∈E
    · have hg := N30_1PastGeometry.geometricTo_mono (hEgood x hx).2.2.1.1 (huOn x hx (mem_univ t)).2
      have hW' := trace_zbAdmissible_to hg
      have he : W t x=⟨(R x).outside (u t x),(isClosed_trace _ _ hg.1 hg.2.2.1).isOpen_compl⟩ := TopologicalSpace.Opens.ext (hWpt t x hx)
      refine ⟨he.symm ▸ hW',?_⟩
      refine ⟨((B+1:ℝ):ℂ),?_⟩
      rw [hWpt t x hx]
      intro hz
      have hh := (stopped_capacity_upper hV (hEgood x hx).2.1 (hEgood x hx).2.2.1 hB hVB).2 _ (huOn x hx (mem_univ t)).2 hz
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<B+1)] at hh
      linarith
    · rw [show W t x=dWin from dif_neg hx]
      exact ⟨N21_1Pair.diskWin_admissible,⟨0,by rw [N21_1Pair.points_diskWin]; simp [IGBlueprint.D]⟩⟩
  let Cov (i j : Fin 3) (t : ℝ≥0) (x : Ω) := greenCov (points (W t x)) (φ i) (φ j)
  have hCinit (i j : Fin 3) : StronglyMeasurable[F 0] (Cov i j 0) := by
    have he : Cov i j 0=fun x=>if x∈E then Cov₀ i j x else greenCov (points dWin) (φ i) (φ j) := by
      funext x
      by_cases hx:x∈E
      · have ht : u 0 x=s := by simp [u]
        simp only [Cov,hWpt 0 x hx,ht,if_pos hx]
        exact ((hEx x hx).2.2 i j).symm
      · simp [Cov,W,hx]
    rw [he]
    exact (Measurable.ite hE (hCov₀ i j) measurable_const).stronglyMeasurable
  have hCinitB (i j : Fin 3) : ∀ᵐ x∂P,|Cov i j 0 x|≤D := by
    filter_upwards [hEae,hBound] with x hx hb
    have ht : u 0 x=s := by simp [u]
    simpa [Cov,hWpt 0 x hx,ht,φ,tests] using (hb i j).2
  have hCinitI (i j : Fin 3) : Integrable (Cov i j 0) P :=
    Integrable.of_bound ((hCinit i j).mono (F.le 0)).aestronglyMeasurable D
      ((hCinitB i j).mono fun _ hx=>by simpa [Real.norm_eq_abs] using hx)
  let d (u : ℝ) (x : Ω) : Fin 3→ℝ := ![1,Real.exp (s+u)*Real.cos ((planeContinuous (R x)).U (s+u))*C,
    -Real.exp (s+u)*Real.sin ((planeContinuous (R x)).U (s+u))*C]
  let density (i j : Fin 3) (u : ℝ) (x : Ω) :=
    if x∈E ∧ u∈Icc 0 (T x:ℝ) then d u x i*d u x j else 0
  have hDrop (i j : Fin 3) (t : ℝ≥0) (x : Ω) : Cov i j 0 x-Cov i j t x=Semimart.Ab density i j t x := by
    by_cases hx:x∈E
    · have h := stopped_three_mode_clock hV (hEgood x hx).2.1 (hEgood x hx).2.2.1 (hEgood x hx).2.2.2
        hB hVB hδ hδB a.continuous has har a f g ha has har hfr hgi t i j
      have hT' : T x=((R x).exitTime V-s).toNNReal := by rw [show T x=((planeContinuous (R x)).exitTime V-s).toNNReal from rfl,
        planeContinuous,if_pos (hEgood x hx).1]
      have hgeom (t : ℝ≥0) := N30_1PastGeometry.geometricTo_mono (hEgood x hx).2.2.1.1 (huOn x hx (mem_univ t)).2
      have ht : u 0 x=s := by simp [u]
      change greenCov (points (W 0 x)) (φ i) (φ j)-greenCov (points (W t x)) (φ i) (φ j)=_
      rw [hWpt 0 x hx,hWpt t x hx,←planeCross_eq_greenCov (hgeom 0),←planeCross_eq_greenCov (hgeom t)]
      change planeCross (R x) (u 0 x) (tests i) (tests j)-planeCross (R x) (u t x) (tests i) (tests j)=_
      rw [ht]
      dsimp [Semimart.Ab,u,density,d,tests,C,φ]
      rw [hT',planeContinuous,if_pos (hEgood x hx).1]
      simpa [hx,Set.indicator_apply] using h
    · simp [Cov,W,hx,Semimart.Ab,density]
  obtain ⟨hU,_,hUc,_,_⟩ := stopped_angles_read hR s (hGood.mono fun _ hx=>hx.1)
  obtain ⟨hℓ,_,_,_⟩ := stopped_center_read hR V p s (hGood.mono fun _ hx=>⟨hx.1,hx.2.1,hx.2.2.2⟩)
  have hAb : ∀ i j,StronglyAdapted F (fun t x=>Semimart.Ab density i j t x) := by
    have h := stopped_bracket_read hℓ hU hUc hE s C
    intro i j t
    convert h i j t using 2
    funext x
    unfold Semimart.Ab
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v∈Icc (0:ℝ) (t:ℝ) := (uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)) ▸ hv
    simp only [density,d,Real.coe_toNNReal _ hv'.1]
    by_cases hx : x∈E ∧ v∈Icc 0 (T x:ℝ)
    · rw [if_pos hx,if_pos (show x∈E ∧ v∈Icc 0 (((planeContinuous (R x)).exitTime V-s).toNNReal:ℝ) from hx)]
    · rw [if_neg hx,if_neg (show ¬(x∈E ∧ v∈Icc 0 (((planeContinuous (R x)).exitTime V-s).toNNReal:ℝ)) from hx)]
  have hC (i j : Fin 3) (t : ℝ≥0) : StronglyMeasurable[F t] (Cov i j t) := by
    have he : Cov i j t=fun x=>Cov i j 0 x-Semimart.Ab density i j t x := funext fun x=>by linarith [hDrop i j t x]
    rw [he]
    exact ((hCinit i j).mono (F.mono bot_le)).sub (hAb i j t)
  refine ⟨E,hE,hEae,hEgood,M,hMc,fun x hx t i=>indicator_of_mem hx _,?_⟩
  have hh := field_bracket_martingales hA hRead hG φ M W density hW hMad
    (fun i j t=>((hMad i t).mul (hMad j t)).add (hC i j t)) hCinit hCinitI
  have hKernel : ∀ t,∃ L : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel L,∃ Z : MarkedHistory→PlaneField,
      Given P (A t) G L ∧
      (∀ ψ : PlaneTest,∀ᵐ x∂P,(L (A t x)).map (fun g=>g ψ)=
        gaussianReal (Z (A t x) ψ) (greenCov (points (W t x)) ψ ψ).toNNReal) ∧
      ∀ i,∀ᵐ x∂P,Z (A t x) (φ i)=M i t x := by
    intro t
    refine ⟨K t,hK t,M₀ t,hGiven t,?_,?_⟩
    · intro ζ
      filter_upwards [hEae,hu t,hEval t ζ] with x hx hu' he
      rw [hWpt t x hx,hu']
      exact he
    · intro i
      filter_upwards [hEae,hMean t] with x hx hh
      simpa [M,hx] using hh i
  have hBound' : ∀ i,∃ D E : ℝ,0≤D ∧ 0≤E ∧ ∀ᵐ x∂P,|M i 0 x|≤D ∧ Cov i i 0 x≤E := by
    intro i
    refine ⟨D,D,hD,hD,?_⟩
    filter_upwards [hBound,hEae,hMean 0,hCinitB i i] with x hb hx hm hc
    refine ⟨?_,(le_abs_self _).trans hc⟩
    rw [show M i 0 x=M₀ 0 (A 0 x) (φ i) by simpa [M,hx] using (hm i).symm]
    exact (hb i i).1
  have hResult := hh hKernel hBound' hDrop
  refine ⟨hResult.1,?_⟩
  intro i j
  convert hResult.2 i j using 1
  funext t x
  congr 1
  unfold Semimart.Ab
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only [density,d]
  by_cases hx : x∈E ∧ v∈Icc 0 (T x:ℝ)
  · rw [if_pos hx,if_pos hx]
  · rw [if_neg hx,if_neg hx]

end IGBlueprint.Lib.N22_1
