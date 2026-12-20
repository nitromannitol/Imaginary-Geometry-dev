import IGBlueprint.Lib.N21_3JointModeLocal
import IGBlueprint.Lib.N21_3ActualCenterCross
import IGBlueprint.Lib.N21_3CenterDensityMart
import IGBlueprint.Lib.N21_3PairCrossBounds
import IGBlueprint.Lib.N21_3ModeItoLocalize

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito Semimart InteractingSLE QuantumZipper.CA.Koebe

/-- One localization of the two physical first modes and the real
center lift, with all three mixed bracket compensators. -/
theorem exists_joint_center_modes {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {δ : ℝ} (T : ℝ≥0) (hδ0 : 0 ≤ δ) (hδ : δ<koebeCovConst*Real.exp (-(T:ℝ)))
    (a ψ : LQGMetric.TestOn puncPlane) (hsupp : ∀ x,δ<‖x‖ → a x=0)
    (hrad : ∀ (c : Circle) (y : ℂ),a (c*y)=a y)
    (hψ0 : ∀ z,0 ≤ ψ z) (hψ1 : ∫ z,ψ z=1) (hψs : ∀ z,δ<‖z‖ → ψ z=0)
    (hψr : ∀ (c : Circle) (y : ℂ),ψ (c*y)=ψ y)
    (bR bI : LQGMetric.TestOn puncPlane) (hre : ∀ z,bR z=a z*z.re) (him : ∀ z,bI z=a z*z.im) :
    let c := ∫ z,a z*‖z‖^2
    ∃ L : ℝ → PlanePair p → ℝ,∃ Y : Fin 2 → ℝ → PlanePair p → ℝ,
      (∀ u,Measurable (L u)) ∧ (∀ x,Continuous fun u=>L u x) ∧
      (∀ u,0 ≤ u → ∀ᵐ x∂J,(L u x:AddCircle p.r)=centerValue x.1 p u) ∧
      IsFilteredBrownianReal (recFiltNN J p.ρ) (fun t x=>L t x-L 0 x) J ∧
      (∀ i u,Measurable (Y i u)) ∧ (∀ i u,0 ≤ u → u ≤ (T:ℝ) → Measurable[recFilt J p.ρ u] (Y i u)) ∧
      (∀ i x,Continuous fun u=>Y i u x) ∧
      (∀ u,0 ≤ u → u ≤ (T:ℝ) → Y 0 u=ᵐ[J] modeRe p a u) ∧
      (∀ u,0 ≤ u → u ≤ (T:ℝ) → Y 1 u=ᵐ[J] modeIm p a u) ∧
      ∀ K : ℝ,0 ≤ K → ∃ S : Set (PlanePair p),MeasurableSet[recFilt J p.ρ 0] S ∧
        (∀ x∈S,x.1.admissible) ∧
        (∀ᵐ x∂J,x∈S ↔ |modeRe p a 0 x| ≤ K ∧ |modeIm p a 0 x| ≤ K ∧
          modeVar p (planeTest bR) 0 x ≤ K ∧ modeVar p (planeTest bI) 0 x ≤ K ∧
          modeVar p (planeTest (halfSum bR bI)) 0 x ≤ K ∧
          |planeCross x.1 0 bR ψ| ≤ K ∧ |planeCross x.1 0 bI ψ| ≤ K ∧ |planeVar x.1 0 ψ| ≤ K) ∧
        ItoData J (recFiltNN J p.ρ) (fun t x i=>S.indicator (Y i (min (t:ℝ) T)) x)
          (fun i t=>S.indicator (Y i (min (t:ℝ) T))) (fun _ _ _=>0)
          (fun i j u=>S.indicator (fun x=>(Icc 0 (T:ℝ)).indicator (pairDens c x.1 i j) u))
          (K+firstIncr p T*|c|+(Real.exp T*|c|)^2) ∧
        ∀ i : Fin 2,Martingale (fun (t : ℝ≥0) x=>S.indicator (Y i (min (t:ℝ) T)) x*
          S.indicator (fun y=>L (min (t:ℝ) T) y-L 0 y) x-
          ∫ u in (0:ℝ)..t,S.indicator (fun y=>(Icc 0 (T:ℝ)).indicator
            (centerCrossDens (![Real.cos,Real.sin] i) c y.1) u) x) (recFiltNN J p.ρ) J := by
  intro c
  haveI := hJ.1
  obtain ⟨L,hLm,hLad,hLc,hLe,hB⟩ := exists_adapted_lift_center hJ (N21_2.seed_r_pos hp)
  have hBs := filtered_brownian_sqMart hB (fun t N hm h0=>recFilt_null (t:=(t:ℝ)) hm h0)
  obtain ⟨Y,hYm,hYeR,hYeI,hYc,hIto⟩ := itoData_modes hJ hδ0 hδ a.contDiff.continuous hsupp hrad hre him T.2
  have hYad (i : Fin 2) (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ (T:ℝ)) : Measurable[recFilt J p.ρ u] (Y i u) := by
    fin_cases i
    · exact mode_re_version_adapted hJ hδ0 hδ a.contDiff.continuous hsupp hrad bR hre huT (hYm _ _) (hYeR u hu huT)
    · exact mode_im_version_adapted hJ hδ0 hδ a.contDiff.continuous hsupp hrad bI him huT (hYm _ _) (hYeI u hu huT)
  refine ⟨L,Y,hLm,hLc,hLe,hB,hYm,hYad,hYc,hYeR,hYeI,?_⟩
  intro K hK
  obtain ⟨S₀,hS₀,hSa₀,hSe₀,hData⟩ := hIto K hK
  have hS₀r := pair_mode_localization_record hJ hrad hre him (fun i=>hYad i 0 le_rfl T.2) (hYeR 0 le_rfl T.2) (hYeI 0 le_rfl T.2) hS₀ hSe₀
  let w := 2*π/p.r
  have hw : w≠0 := by unfold w;exact div_ne_zero (by positivity) (N21_2.seed_r_pos hp).ne'
  have hwr : ∃ k : ℤ,p.r*w=2*π*(k:ℝ) := ⟨1,by unfold w;field_simp [(N21_2.seed_r_pos hp).ne'] <;> ring⟩
  have hbmR : ∫ z,bR z=0 := (mass_planeTest bR).symm.trans (mass_planeTest_re hrad bR hre)
  have hbmI : ∫ z,bI z=0 := (mass_planeTest bI).symm.trans (mass_planeTest_im hrad bI him)
  have hbsR : ∀ z,δ<‖z‖→bR z=0 := fun z hz=>by rw [hre,hsupp z hz,zero_mul]
  have hbsI : ∀ z,δ<‖z‖→bI z=0 := fun z hz=>by rw [him,hsupp z hz,zero_mul]
  obtain ⟨S,hSm,hSS,hSg,hSe⟩ := extend_mode_localization hJ T.2 hδ bR bI ψ hbmR hbmI hψ1 hbsR hbsI hψs hw hwr hS₀r hSe₀
  have hSa (x : PlanePair p) (hx : x∈S) := (hSg x hx).1
  let M (i : Fin 2) (t : ℝ≥0) := S.indicator (Y i (min (t:ℝ) T))
  let D := Real.exp (T:ℝ)*|c|
  let K' := K+firstIncr p T*|c|+D*T+T
  have hD : 0≤D := by unfold D;positivity
  have hK' : 0≤K' := by have := firstIncr_nonneg p T;unfold K';positivity
  have hb (x : PlanePair p) (hx : x∈S) := pair_mode_center_bounds (hSa x hx) T.2 hδ0 hδ hK
    a.contDiff.continuous hsupp hrad bR bI ψ hre him hψ0 hψ1 hψs hψr (hSg x hx).2
  have hBR (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) (x : PlanePair p) (hx : x∈S) :
      |modeRe p a u x|≤K' ∧ |planeVar x.1 u bR|≤K' ∧ |planeCross x.1 u bR ψ|≤K' ∧ |planeVar x.1 u ψ|≤K' :=
    (hb x hx).1 u hu
  have hBI (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) (x : PlanePair p) (hx : x∈S) :
      |modeIm p a u x|≤K' ∧ |planeVar x.1 u bI|≤K' ∧ |planeCross x.1 u bI ψ|≤K' ∧ |planeVar x.1 u ψ|≤K' :=
    (hb x hx).2 u hu
  have hRateR (x : PlanePair p) (hx : x∈S) (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) :=
    planeCross_center_sub_eq_re (hSa x hx) hu.1 hu.2 hδ0 hδ a.contDiff.continuous hsupp hrad bR ψ hre hψ1 hψs hψr
  have hRateI (x : PlanePair p) (hx : x∈S) (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) :=
    planeCross_center_sub_eq_im (hSa x hx) hu.1 hu.2 hδ0 hδ a.contDiff.continuous hsupp hrad bI ψ him hψ1 hψs hψr
  have hMR (u : ℝ) (hu : u≤(T:ℝ)) : ∀ᵐ x∂J,∀ (m : PlaneField) (n : ℤ),Represents m (x.1.outside u) (fun z=>x.1.mean p u z+n*p.r)→m (planeTest bR)=modeRe p a u x := by
    filter_upwards [hJ.2.2.1] with x he m n hm
    exact apply_fixed_re (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu) a.contDiff.continuous hsupp hrad bR hre hm
  have hMI (u : ℝ) (hu : u≤(T:ℝ)) : ∀ᵐ x∂J,∀ (m : PlaneField) (n : ℤ),Represents m (x.1.outside u) (fun z=>x.1.mean p u z+n*p.r)→m (planeTest bI)=modeIm p a u x := by
    filter_upwards [hJ.2.2.1] with x he m n hm
    exact apply_fixed_im (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu) a.contDiff.continuous hsupp hrad bI him hm
  have hMS (i : Fin 2) : IsSqMart (recFiltNN J p.ρ) J (M i)
      (fun t=>S.indicator (Semimart.Ab (fun i j u=>S₀.indicator (fun x=>(Icc 0 (T:ℝ)).indicator (pairDens c x.1 i j) u)) i i t)) := by
    have hh := isSqMart_indicator_initial (mode_isSqMart_of_ItoData hData i) hSm
    simpa only [M,indicator_indicator_of_subset hSS] using hh
  obtain ⟨CR,hCRm,hCRe,hCR⟩ := actual_center_mode_cross hJ hδ0 hδ bR ψ hbsR hbmR hψ0 hψ1 hψs hψr hMR hw hwr hLad hLe hB hBs
    (hYad 0) hYeR hSm hSa (hMS 0) hK' hD hBR
    (fun x hx s t hs hst ht=>centerCross_rate_bound (hSa x hx) T.2 Real.abs_cos_le_one Real.continuous_cos (hRateR x hx) hs hst ht)
  obtain ⟨CI,hCIm,hCIe,hCI⟩ := actual_center_mode_cross hJ hδ0 hδ bI ψ hbsI hbmI hψ0 hψ1 hψs hψr hMI hw hwr hLad hLe hB hBs
    (hYad 1) hYeI hSm hSa (hMS 1) hK' hD hBI
    (fun x hx s t hs hst ht=>centerCross_rate_bound (hSa x hx) T.2 Real.abs_sin_le_one Real.continuous_sin (hRateI x hx) hs hst ht)
  obtain ⟨NR,hNR,hNR0,hCR'⟩ := center_density_martingale hJ hSm hSa (hYm 0) hLm (fun u hu huT=>hCRm u ⟨hu,huT⟩) (b:=bR) (ψ:=ψ)
    (fun u hu huT=>hCRe u ⟨hu,huT⟩) hK (fun x hx=>(hSg x hx).2.2.2.2.2.1) Real.abs_cos_le_one Real.continuous_cos (hRateR) hCR
  obtain ⟨NI,hNI,hNI0,hCI'⟩ := center_density_martingale hJ hSm hSa (hYm 1) hLm (fun u hu huT=>hCIm u ⟨hu,huT⟩) (b:=bI) (ψ:=ψ)
    (fun u hu huT=>hCIe u ⟨hu,huT⟩) hK (fun x hx=>(hSg x hx).2.2.2.2.2.2.1) Real.abs_sin_le_one Real.continuous_sin (hRateI) hCI
  let S' := (S\NR)\NI
  have hS'm : MeasurableSet[recFilt J p.ρ 0] S' := (hSm.diff (recFilt_null hNR hNR0)).diff (recFilt_null hNI hNI0)
  have hS'S : S'⊆S := diff_subset.trans diff_subset
  have hS'R : S'⊆S\NR := diff_subset
  have hS'I : S'⊆S\NI := fun x hx=>⟨hx.1.1,hx.2⟩
  have hS'S₀ := hS'S.trans hSS
  refine ⟨S',hS'm,fun x hx=>hSa x (hS'S hx),?_,?_,?_⟩
  · filter_upwards [hSe,measure_eq_zero_iff_ae_notMem.1 hNR0,measure_eq_zero_iff_ae_notMem.1 hNI0] with x hx hr hi
    simpa [S',hr,hi] using hx
  · have h' := mode_ItoData_indicator (S:=S') hData hS'm
    have he : (fun (i : Fin 2) (t : ℝ≥0)=>S'.indicator (fun x=>S₀.indicator (Y i (min (t:ℝ) T)) x)) =
        (fun (i : Fin 2) (t : ℝ≥0)=>S'.indicator (Y i (min (t:ℝ) T))) := by
      funext i t
      exact indicator_indicator_of_subset hS'S₀ _
    change ItoData J _ (Mv (fun i t=>S'.indicator (S₀.indicator (Y i (min (t:ℝ) T))))) (fun i t=>S'.indicator (S₀.indicator (Y i (min (t:ℝ) T)))) _ _ _ at h'
    rw [he] at h'
    change ItoData J _ (Mv (fun i t=>S'.indicator (Y i (min (t:ℝ) T)))) _ _ _ _
    have ha : (fun (i j : Fin 2) (u : ℝ)=>S'.indicator (S₀.indicator (fun x : PlanePair p=>(Icc 0 (T:ℝ)).indicator (pairDens c x.1 i j) u))) =
        (fun (i j : Fin 2) (u : ℝ)=>S'.indicator (fun x : PlanePair p=>(Icc 0 (T:ℝ)).indicator (pairDens c x.1 i j) u)) := by
      funext i j u
      exact indicator_indicator_of_subset hS'S₀ _
    change ItoData J _ _ _ _ (fun i j u=>S'.indicator (S₀.indicator (fun x : PlanePair p=>(Icc 0 (T:ℝ)).indicator (pairDens c x.1 i j) u))) _ at h'
    rw [ha] at h'
    exact h'
  · intro i
    fin_cases i
    · have h' := martingale_indicator_of_zero hCR' hS'm
      convert h' using 1
      funext t x
      by_cases hx:x∈S'
      · simp [hx,hS'R hx]
        apply intervalIntegral.integral_congr
        intro u hu
        rfl
      · simp [hx]
    · have h' := martingale_indicator_of_zero hCI' hS'm
      convert h' using 1
      funext t x
      by_cases hx:x∈S'
      · simp [hx,hS'I hx]
        apply intervalIntegral.integral_congr
        intro u hu
        rfl
      · simp [hx]

end IGBlueprint.Lib.N21_3
