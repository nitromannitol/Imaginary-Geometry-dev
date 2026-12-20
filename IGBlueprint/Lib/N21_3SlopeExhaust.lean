import IGBlueprint.Lib.N21_3ActualSlope
import IGBlueprint.Lib.N21_3RestrictJoint
import IGBlueprint.Lib.N21_3CenterReal

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart InteractingSLE

def slopeProcess {p : Seed} (S : Set (PlanePair p)) (τ : PlanePair p → ℝ≥0) (L : ℝ → PlanePair p → ℝ)
    (t : ℝ≥0) (x : PlanePair p) (i : ModeIndex) : ℝ :=
    S.indicator (fun y=>i.elim (L ((min t (τ x):ℝ≥0):ℝ) y-L 0 y)
        (fun j=>chartCLM j (physicalSlope p y.1 ((min t (τ x):ℝ≥0):ℝ)))) x

/-- The actual slope and center have an exhausting sequence of bounded
localized Itô data on every deterministic finite horizon. -/
theorem exists_slope_exhaust {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) (T : ℝ≥0) :
    ∃ L : ℝ → PlanePair p → ℝ, (∀ u,Measurable (L u)) ∧ (∀ x,Continuous fun u=>L u x) ∧
      IsFilteredBrownianReal (recFiltNN J p.ρ) (fun t x=>L t x-L 0 x) J ∧
      (∀ᵐ x∂J,∀ u≥0,L u x-L 0 x=centerValue x.1 p u-centerValue x.1 p 0) ∧
      ∃ S : ℕ → Set (PlanePair p), ∃ τ : ℕ → PlanePair p → ℝ≥0,
        (∀ n,MeasurableSet[recFilt J p.ρ 0] (S n) ∧ (∀ x∈S n,x.1.admissible) ∧
          IsStoppingTime (recFiltNN J p.ρ) (fun x=>(τ n x:WithTop ℝ≥0)) ∧ (∀ x,τ n x≤T) ∧
          ∃ M K,ItoData J (recFiltNN J p.ρ) (slopeProcess (S n) (τ n) L) M
            (fun i u x=>if chartActive (S n) (τ n) u x then slopeDrift p x.1 u i else 0)
            (fun i j u x=>if chartActive (S n) (τ n) u x then slopeNoise x.1 u i*slopeNoise x.1 u j else 0) K) ∧
        ∀ᵐ x∂J,∃ n,∀ m≥n,x∈S m ∧ τ m x=T := by
  haveI := hJ.1
  obtain ⟨ψ,δ,hψ0,hψ1,hδ0,hδ,hsupp,hrad⟩ := exists_annulus_test (T:ℝ)
  let C : ℝ := ∫ z,ψ z*‖z‖^2
  have hC : 0<C := by
    obtain ⟨z0,hz0⟩ : ∃ z0,ψ z0≠0 := by
      by_contra h
      push_neg at h
      simp [h] at hψ1
    have hz0' : z0≠0 := ψ.tsupport_subset (subset_tsupport _ hz0)
    exact (ψ.contDiff.continuous.mul (continuous_norm.pow 2)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (ψ.hasCompactSupport.mul_right) (fun z=>mul_nonneg (hψ0 z) (by positivity)) (x:=z0)
      (mul_ne_zero hz0 (pow_ne_zero 2 (norm_ne_zero_iff.2 hz0')))
  let bR : LQGMetric.TestOn puncPlane := ⟨fun z=>ψ z*z.re,ψ.contDiff.mul Complex.reCLM.contDiff,
    ψ.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans ψ.tsupport_subset⟩
  let bI : LQGMetric.TestOn puncPlane := ⟨fun z=>ψ z*z.im,ψ.contDiff.mul Complex.imCLM.contDiff,
    ψ.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans ψ.tsupport_subset⟩
  obtain ⟨L,Y,hLm,hLc,hLe,hB,hYm,hYad,hYc,hYeR,hYeI,hData⟩ :=
    exists_joint_center_modes hp hJ T hδ0 hδ ψ ψ hsupp hrad hψ0 hψ1 hsupp hrad bR bI (fun _=>rfl) (fun _=>rfl)
  refine ⟨L,hLm,hLc,hB,ae_center_real_increments hp hJ hLc hLe,?_⟩
  obtain ⟨E,hEm,hEae,hEa,hKm⟩ := exists_kCoef_path_event hJ
  have hmode := ae_modes_all_times hJ hYc hYeR hYeI
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hmode)
  have hN' (x : PlanePair p) (hx : x∉N) (he : x.1.admissible) (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) :
      Y 0 u x=(actualFirst p x.1 u).im/2*C ∧ Y 1 u x=(actualFirst p x.1 u).re/2*C := by
    have hgood : ∀ u∈Icc 0 (T:ℝ),Y 0 u x=modeRe p ψ u x ∧ Y 1 u x=modeIm p ψ u x := by
      by_contra hh
      exact hx (hN hh)
    have hh := hgood u hu
    rw [modeRe_actualFirst he,modeIm_actualFirst he] at hh
    exact hh
  let R (n : ℕ) := (n:ℝ)+1+Real.exp (T:ℝ)*|C|+2*Real.exp (T:ℝ)
  have hR (n : ℕ) : 0<R n := by unfold R;positivity
  have hnon : 0≤Real.exp (T:ℝ)*|C| := by positivity
  have hRn (n : ℕ) : (n:ℝ)<R n := by unfold R;linarith [Real.exp_pos (T:ℝ)]
  have hR1 (n : ℕ) : 1≤R n := by unfold R;linarith [Real.exp_pos (T:ℝ),Nat.cast_nonneg (α:=ℝ) n]
  have hRC (n : ℕ) : Real.exp T*|C|≤R n := by unfold R;linarith [Real.exp_pos (T:ℝ),Nat.cast_nonneg (α:=ℝ) n]
  have hRT (n : ℕ) : 2*Real.exp T≤R n := by unfold R;linarith [Nat.cast_nonneg (α:=ℝ) n]
  let Init (n : ℕ) (x : PlanePair p) := |modeRe p ψ 0 x|≤(n:ℝ) ∧ |modeIm p ψ 0 x|≤(n:ℝ) ∧
    modeVar p (planeTest bR) 0 x≤(n:ℝ) ∧ modeVar p (planeTest bI) 0 x≤(n:ℝ) ∧
    modeVar p (planeTest (halfSum bR bI)) 0 x≤(n:ℝ) ∧ |planeCross x.1 0 bR ψ|≤(n:ℝ) ∧
    |planeCross x.1 0 bI ψ|≤(n:ℝ) ∧ |planeVar x.1 0 ψ|≤(n:ℝ) ∧ ‖kCoef x.1 0‖≤R n
  have hlocal (n : ℕ) : ∃ S : Set (PlanePair p),MeasurableSet[recFilt J p.ρ 0] S ∧ (∀ x∈S,x.1.admissible) ∧
      (∀ᵐ x∂J,x∈S↔Init n x) ∧
      let B (t : ℝ≥0) := S.indicator (fun x=>L (min (t:ℝ) T) x-L 0 x)
      let τ := hitTime (fun t x=>B t x/R n) T
      IsStoppingTime (recFiltNN J p.ρ) (fun x=>(τ x:WithTop ℝ≥0)) ∧ (∀ x,τ x≤T) ∧
      ∃ M K,ItoData J (recFiltNN J p.ρ) (slopeProcess S τ L) M
        (fun i u x=>if chartActive S τ u x then slopeDrift p x.1 u i else 0)
        (fun i j u x=>if chartActive S τ u x then slopeNoise x.1 u i*slopeNoise x.1 u j else 0) K := by
    obtain ⟨S,hSm,hSa,hSe,hD,hCross⟩ := hData (n:ℝ) (Nat.cast_nonneg n)
    let E₀ := (S∩E)\N
    have hE₀m : MeasurableSet[recFilt J p.ρ 0] E₀ := (hSm.inter hEm).diff (recFilt_null hNm hN0)
    have hE₀E : E₀⊆E := fun x hx=>hx.1.2
    let F := E₀∩{x|‖E₀.indicator (fun y=>kCoef y.1 0) x‖≤R n}
    have hFm : MeasurableSet[recFilt J p.ρ 0] F := by
      letI := recFilt J p.ρ 0
      exact hE₀m.inter (measurableSet_le (hKm E₀ hE₀E hE₀m 0 le_rfl).norm measurable_const)
    have hFE : F⊆E := inter_subset_left.trans hE₀E
    have hFS : F⊆S := fun x hx=>hx.1.1.1
    have hFa (x : PlanePair p) (hx : x∈F) := hSa x (hFS hx)
    have hK0 (x : PlanePair p) (hx : x∈F) : ‖kCoef x.1 0‖≤R n := by simpa [indicator_of_mem hx.1] using hx.2
    have hFYe (x : PlanePair p) (hx : x∈F) (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) := hN' x hx.1.2 (hFa x hx) u hu
    obtain ⟨hDF,hCF⟩ := restrict_joint_modes hJ hFS hFm hD hCross
    obtain ⟨hτ,M,K,hIto⟩ := actual_slope_ItoData hJ hFm hFa (hKm F hFE hFm) hLc hB hC.ne' hFYe hDF hCF (hR n) (hR1 n) (hRC n) (hRT n) hK0
    refine ⟨F,hFm,hFa,?_,hτ,fun x=>hitTime_le _ _ _,M,K,hIto⟩
    filter_upwards [hSe,hEae,measure_eq_zero_iff_ae_notMem.1 hN0] with x hs he hn
    have hE₀iff : x∈E₀↔x∈S := by simp [E₀,he,hn]
    by_cases hx:x∈S
    · change (x∈E₀ ∧ ‖E₀.indicator (fun y=>kCoef y.1 0) x‖≤R n) ↔ Init n x
      rw [indicator_of_mem (hE₀iff.2 hx),hE₀iff]
      unfold Init
      tauto
    · change (x∈E₀ ∧ ‖E₀.indicator (fun y=>kCoef y.1 0) x‖≤R n) ↔ Init n x
      rw [hE₀iff]
      unfold Init
      tauto
  choose S hSm hSa hSe hRest using hlocal
  let B (n : ℕ) (t : ℝ≥0) := (S n).indicator (fun x=>L (min (t:ℝ) T) x-L 0 x)
  let τ (n : ℕ) := hitTime (fun t x=>B n t x/R n) T
  refine ⟨S,τ,fun n=>⟨hSm n,hSa n,(hRest n).1,(hRest n).2.1,(hRest n).2.2⟩,?_⟩
  filter_upwards [ae_all_iff.2 hSe] with x hx
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ≥0) T)
    (((hLc x).comp NNReal.continuous_coe).sub continuous_const).continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (max A (max ‖kCoef x.1 0‖ (max |modeRe p ψ 0 x| (max |modeIm p ψ 0 x|
    (max (modeVar p (planeTest bR) 0 x) (max (modeVar p (planeTest bI) 0 x) (max (modeVar p (planeTest (halfSum bR bI)) 0 x)
    (max |planeCross x.1 0 bR ψ| (max |planeCross x.1 0 bI ψ| |planeVar x.1 0 ψ|)))))))))
  refine ⟨n,fun m hm=>?_⟩
  have hnm : (n:ℝ)≤(m:ℝ) := Nat.cast_le.2 hm
  have hn' := hn.trans_le hnm
  simp only [max_lt_iff] at hn'
  have hSx : x∈S m := (hx m).2 (by unfold Init; exact ⟨hn'.2.2.1.le,hn'.2.2.2.1.le,hn'.2.2.2.2.1.le,hn'.2.2.2.2.2.1.le,
    hn'.2.2.2.2.2.2.1.le,hn'.2.2.2.2.2.2.2.1.le,hn'.2.2.2.2.2.2.2.2.1.le,hn'.2.2.2.2.2.2.2.2.2.le,hn'.2.1.le.trans (hRn m).le⟩)
  refine ⟨hSx,?_⟩
  have hBc (y : PlanePair p) : Continuous fun t=>B m t y := by
    by_cases hy:y∈S m
    · have hh : Continuous fun t : ℝ≥0=>L (min (t:ℝ) T) y-L 0 y := ((hLc y).comp (NNReal.continuous_coe.min continuous_const)).sub continuous_const
      simpa [B,hy] using hh
    · simpa [B,hy] using (continuous_const : Continuous fun _ : ℝ≥0=>(0:ℝ))
  apply hitTime_eq_cap_of_bound hBc (hR m) T x
  intro t ht
  simp only [B,indicator_of_mem hSx,min_eq_left (NNReal.coe_le_coe.2 ht)]
  have h := hA t ⟨zero_le,ht⟩
  exact (by simpa [Real.norm_eq_abs] using h : |L t x-L 0 x|≤A).trans_lt (hn'.1.trans (hRn m))

end IGBlueprint.Lib.N21_3
