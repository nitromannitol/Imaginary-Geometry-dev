import IGBlueprint.Lib.N28_2ClosedClockRead
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1Clip
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N22_1 N21_2 N20_0 N24_5Ray

/-- A continuous absolute ray with the actual seed limit has a
continuous exponential-clock representative including the seed. -/
theorem exponential_seed_arc_continuous {e : PlaneRay} (hc : Continuous e.η)
    (h₀ : Tendsto e.η atBot (𝓝 0)) : Continuous (arcFun e 0) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ=>(0:ℂ)) t).congr ?_
    filter_upwards [gt_mem_nhds ht] with u hu
    simp [arcFun,hu.le]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (continuousWithinAt_const (b:=(0:ℂ))).congr (fun u hu=>?_) (by simp [arcFun])
      simp [arcFun,show u≤0 from hu]
    · rw [←continuousWithinAt_Ioi_iff_Ici]
      show Tendsto (arcFun e 0) (𝓝[>] 0) (𝓝 (arcFun e 0 0))
      rw [show arcFun e 0 0=0 from by simp [arcFun]]
      refine (h₀.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [arcFun,not_le.2 (show 0<u from hu),Function.comp_apply]
  · have heq : (fun u=>e.η (Real.log u))=ᶠ[𝓝 t] arcFun e 0 := by
      filter_upwards [lt_mem_nhds ht] with u hu
      simp [arcFun,not_le.2 hu]
    exact (hc.continuousAt.comp (Real.continuousAt_log ht.ne')).congr heq

/-- A varying open target whose boundary has a countable dense
Borel read has a measurable first exit code. The boundary test
uses the whole continuous path, including possible tangential
contacts that are missed by a rational-time membership test. -/
theorem exists_variable_exit_cut {X : Type*} [MeasurableSpace X]
    (e : X→PlaneRay) (he : Measurable e) (hc : ∀ x,e x∈planeCont)
    (Z : ℕ→X→ℂ) (hZ : ∀ n,Measurable (Z n)) :
    ∃ R : X→PlaneCode,Measurable R ∧
      ∀ x (V O : Window),0∈points V → V≤O →
        closure (range (fun n=>Z n x))=frontier (points V) →
        (e x).stoppedAt O → Tendsto (e x).η atBot (𝓝 0) →
        R x=encodePlane ((e x).exitRay V) := by
  let A (x : X) := closure (range (fun n=>Z n x))
  let cost (x : X) (t : ℝ≥0) := 1-infDist (arcFun (e x) 0 t) (A x)
  let F (d : ℚ≥0) (x : X) := 1-(⨅ n : ℕ,edist (arcFun (e x) 0 (d:ℝ)) (Z n x)).toReal
  have hEval (d : ℚ≥0) : Measurable fun x=>arcFun (e x) 0 (d:ℝ) := by
    by_cases hd : (d:ℝ)≤0
    · simp [arcFun,hd]
    · simp only [arcFun,hd,if_false,zero_add]
      exact (measurable_rayη _).comp he
  have hF (d : ℚ≥0) : Measurable (F d) := measurable_const.sub
    ((Measurable.iInf fun n=>(hEval d).edist (hZ n)).ennreal_toReal)
  have hEq (x : X) (d : ℚ≥0) : F d x=cost x d := by
    simp only [F,cost,A,infDist_closure,infDist,infEDist,iInf_range]
  obtain ⟨T,hT,hclock⟩ := exists_measurable_closedClock cost F hF
  let R := fun x=>encodePlane ((e x).absolute (Real.log (T x)))
  refine ⟨R,measurable_encodePlane.comp (measurable_absolute_cont he hc
    (Real.measurable_log.comp (measurable_subtype_coe.comp hT))),?_⟩
  intro x V O hV hVO hA hStop h₀
  let τ := (e x).exitTime V
  obtain ⟨_,hτ,hS⟩ := N22_1.stoppedAt_restrict hV hVO hStop (hc x).1.2 h₀
  have hOut : (e x).η τ∉points V := by
    have h := hS.1
    rw [hτ] at h
    simpa [PlaneRay.exitRay,PlaneRay.absolute,τ] using h
  have hBefore (t : ℝ) (ht : t<τ) : (e x).η t∈points V := by
    have h := hS.2.1 t (hτ.symm ▸ ht)
    simpa [PlaneRay.exitRay,PlaneRay.absolute,min_eq_right ht.le,τ] using h
  have hCl : (e x).η τ∈closure (points V) := by
    apply mem_closure_of_tendsto ((hc x).1.2.continuousAt.continuousWithinAt (s:=Iio τ)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hBefore t ht
  have hFront : (e x).η τ∈A x := by
    rw [show A x=frontier (points V) from hA,frontier,V.isOpen.interior_eq]
    exact ⟨hCl,hOut⟩
  have hNe : (A x).Nonempty := ⟨_,hFront⟩
  have hArc : Continuous (fun t : ℝ≥0=>arcFun (e x) 0 t) :=
    (exponential_seed_arc_continuous (hc x).1.2 h₀).comp continuous_subtype_val
  have hCost : Continuous (cost x) := continuous_const.sub ((continuous_infDist_pt _).comp hArc)
  let t₀ : ℝ≥0 := ⟨Real.exp τ,(Real.exp_pos _).le⟩
  let S := {t : ℝ≥0 | 1≤cost x t}
  have hS0 : t₀∈S := by
    change 1≤1-infDist (arcFun (e x) 0 (Real.exp τ)) (A x)
    rw [show arcFun (e x) 0 (Real.exp τ)=(e x).η τ by simp [arcFun,(Real.exp_pos _).not_le]]
    rw [infDist_zero_of_mem hFront,sub_zero]
  have hMin (t : ℝ≥0) (ht : t∈S) : t₀≤t := by
    have htDist : infDist (arcFun (e x) 0 t) (A x)=0 :=
      le_antisymm (by dsimp [S,cost] at ht;linarith) infDist_nonneg
    have htFront : arcFun (e x) 0 t∈A x :=
      (isClosed_closure.mem_iff_infDist_zero hNe).2 htDist
    rw [show A x=frontier (points V) from hA,frontier,V.isOpen.interior_eq] at htFront
    have htPos : 0<(t:ℝ) := by
      by_contra! h
      exact htFront.2 (by simpa [arcFun,h] using hV)
    have htLog : τ≤Real.log (t:ℝ) := by
      by_contra! h
      exact htFront.2 (by simpa [arcFun,htPos.not_le] using hBefore _ h)
    exact_mod_cast (show Real.exp τ≤(t:ℝ) from by rw [←Real.exp_log htPos];exact Real.exp_le_exp.2 htLog)
  have hMinEq : sInf S=t₀ := le_antisymm (csInf_le ⟨0,fun t _=>zero_le t⟩ hS0)
    (le_csInf ⟨t₀,hS0⟩ hMin)
  have hT0 : T x=t₀ := (hclock x hCost (hEq x) ⟨t₀,hS0⟩).trans hMinEq
  simp [R,hT0,t₀,τ,PlaneRay.exitRay]

end IGBlueprint.Lib.N28_2
