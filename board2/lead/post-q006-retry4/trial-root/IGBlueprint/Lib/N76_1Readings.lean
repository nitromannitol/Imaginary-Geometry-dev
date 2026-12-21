import IGBlueprint.S76Quantum
import IGBlueprint.Lib.N76_1Reflection
import IGBlueprint.Lib.N76_1CircleRead
import IGBlueprint.Lib.N76_1InwardRead
import IGBlueprint.Lib.N76_1WeightedReader
import IGBlueprint.Lib.N76_1VagueReader
import IGBlueprint.Lib.N4_6FieldRandom

/-! The full deterministic measurable-reading portion of the approved
local quantum area and length statement. Each of the three measure
readers uses the exact guarded scalar limits and dyadic approximation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N76_1Readings

open N76_1ReadBasics N76_1CircleRead N76_1Reflection N76_1InwardRead
open N76_1WeightedReader N76_1VagueReader N76_1VagueLocal

/-- The frozen guarded test is literally the circle-convolution reader. -/
theorem measurable_circleTerm (U : Window) (n : ℕ) :
    Measurable fun p : Fld U × ℂ × ℝ => circleTerm p.1 p.2.1 p.2.2 n := by
  exact measurable_guarded_circle (U:=U) (ε:=((n:ℝ)+1)⁻¹) (by positivity)

theorem measurable_quantumCircle (U : Window) :
    Measurable fun p : Fld U × ℂ × ℝ => quantumCircle p.1 p.2.1 p.2.2 :=
  measurable_scalarChoice (measurable_circleTerm U)

theorem measurable_circleConverges (U : Window) :
    MeasurableSet {p : Fld U × ℂ × ℝ | 0<p.2.2 ∧ closedBall p.2.1 p.2.2⊆points U ∧
      Tendsto (circleTerm p.1 p.2.1 p.2.2) atTop (𝓝 (quantumCircle p.1 p.2.1 p.2.2))} :=
  (measurableSet_lt measurable_const measurable_snd.snd).inter
    ((measurable_snd (measurableSet_ball_inside U.isOpen)).inter
      (measurableSet_tendsto_fun (measurable_circleTerm U) (measurable_quantumCircle U)))

private theorem areaWeight (U : Window) (γ ε : ℝ) :
    Measurable fun p : Fld U × ℂ => ε^(γ^2/2)*Real.exp (γ*quantumCircle p.1 p.2 ε) :=
  (Real.measurable_exp.comp (((measurable_quantumCircle U).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).const_mul γ)).const_mul _

private theorem lineWeight (U : Window) (γ ε : ℝ) :
    Measurable fun p : Fld U × ℝ => ε^(γ^2/4)*Real.exp (γ*quantumCircle p.1 (p.2:ℂ) ε/2) :=
  (Real.measurable_exp.comp ((((measurable_quantumCircle U).comp
    (measurable_fst.prodMk ((Complex.continuous_ofReal.measurable.comp measurable_snd).prodMk
      measurable_const))).const_mul γ).div_const 2)).const_mul _

/-- The actual chosen area measure is Borel on every distribution sample. -/
theorem measurable_areaLimit (U : Window) (γ : ℝ) : Measurable (areaLimit (U:=U) γ) := by
  change Measurable fun h : Fld U => if he : ∃ μ,LocalVague (points U)
      (fun n=>localArea γ h ((2:ℝ)^n)⁻¹) μ then he.choose else 0
  refine measurable_measure_choice U.isOpen (fun n=>?_) (fun f hf hfc hfU n=>?_)
  · exact measurable_weight (A:=Fld U) (X:=ℂ) (P:=volume.restrict {z : ℂ | closedBall z ((2:ℝ)^n)⁻¹⊆points U}) (areaWeight U γ ((2:ℝ)^n)⁻¹)
  · exact measurable_weight_integral (A:=Fld U) (X:=ℂ) (P:=volume.restrict {z : ℂ | closedBall z ((2:ℝ)^n)⁻¹⊆points U}) (f:=f)
      (areaWeight U γ ((2:ℝ)^n)⁻¹) (fun p=>mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) hf.measurable

/-- The exact chosen boundary measure is Borel, for any open real window. -/
theorem measurable_lengthLimit (U : Window) (γ : ℝ) (I : Set ℝ) (hI : IsOpen I) :
    Measurable (lengthLimit (U:=U) γ I) := by
  change Measurable fun h : Fld U => if he : ∃ μ,LocalVague I
      (fun n=>localLength γ I h ((2:ℝ)^n)⁻¹) μ then he.choose else 0
  refine measurable_measure_choice hI (fun n=>?_) (fun f hf hfc hfU n=>?_)
  · exact measurable_weight (A:=Fld U) (X:=ℝ) (P:=volume.restrict {x∈I | closedBall (x:ℂ) ((2:ℝ)^n)⁻¹⊆points U}) (lineWeight U γ ((2:ℝ)^n)⁻¹)
  · exact measurable_weight_integral (A:=Fld U) (X:=ℝ) (P:=volume.restrict {x∈I | closedBall (x:ℂ) ((2:ℝ)^n)⁻¹⊆points U}) (f:=f)
      (lineWeight U γ ((2:ℝ)^n)⁻¹) (fun p=>mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) hf.measurable

/-- The physical open strip has exactly the indicated points. -/
theorem points_strip : points quantumStrip = stripArea := by
  have ho : IsOpen stripArea := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  exact ho.interior_eq

/-- The side convention uses one actual affine conformal rotation. -/
theorem measurable_stripShore (s : Side) : Measurable fun g => stripShore g s := by
  cases s
  · let F (z : ℂ) := Real.pi*Complex.I-z
    have hd : Differentiable ℂ F := by unfold F;fun_prop
    have hi : Function.Injective F := fun x y h=>by dsimp [F] at h;linear_combination -h
    have hF : MapsTo F (points quantumStrip) (points quantumStrip) := by
      rw [points_strip]
      intro z hz
      change 0<z.im ∧ z.im<Real.pi at hz
      change 0<(F z).im ∧ (F z).im<Real.pi
      simp only [F,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,mul_one,mul_zero,zero_add,add_zero]
      constructor <;> linarith [hz.1,hz.2]
    have hB := N4_6FieldRandom.measurable_pullAdd_family (Ω:=Unit)
      (U:=quantumStrip) (V:=quantumStrip) (F:=fun _=>F) (G:=fun _=>F) (b:=fun _ _=>0)
      (fun _=>hd.differentiableOn) (fun _=>hi.injOn) (fun _=>hF) (fun _=>continuousOn_const)
      (fun _ z _=>by unfold F;ring) (fun z=>by
        classical
        by_cases hz : z∈F '' points quantumStrip <;> simp [hz])
      (fun _=>measurable_const) measurable_const
    change Measurable (fun g : Fld quantumStrip=>pullAdd quantumStrip F (fun _=>0) g)
    exact hB.comp (measurable_const.prodMk measurable_id : Measurable (fun g : Fld quantumStrip=>((),g)))
  · change Measurable (id : Fld quantumStrip → Fld quantumStrip)
    exact measurable_id

theorem measurable_inwardTerm (n j : ℕ) :
    Measurable fun p : Fld quantumStrip × ℝ × ℝ => inwardTerm p.1 p.2.1 p.2.2 n j :=
  measurable_inward_term points_strip n j

theorem measurable_inwardInner (n : ℕ) :
    Measurable fun p : Fld quantumStrip × ℝ × ℝ => inwardInner p.1 p.2.1 p.2.2 n :=
  measurable_scalarChoice (measurable_inwardTerm n)

theorem measurable_inwardAverage :
    Measurable fun p : Fld quantumStrip × ℝ × ℝ => inwardAverage p.1 p.2.1 p.2.2 :=
  measurable_scalarChoice measurable_inwardInner

theorem measurable_inwardConverges :
    MeasurableSet {p : Fld quantumStrip × ℝ × ℝ | p.2.2∈Ioo (0:ℝ) 1 ∧ InwardConverges p.1 p.2.1 p.2.2} := by
  have hInner (n : ℕ) : MeasurableSet {p : Fld quantumStrip × ℝ × ℝ |
      Tendsto (inwardTerm p.1 p.2.1 p.2.2 n) atTop (𝓝 (inwardInner p.1 p.2.1 p.2.2 n))} :=
    measurableSet_tendsto_fun (measurable_inwardTerm n) (measurable_inwardInner n)
  have he : {p : Fld quantumStrip × ℝ × ℝ | ∀ᶠ n : ℕ in atTop,
      Tendsto (inwardTerm p.1 p.2.1 p.2.2 n) atTop (𝓝 (inwardInner p.1 p.2.1 p.2.2 n))} =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N≤n), {p | Tendsto (inwardTerm p.1 p.2.1 p.2.2 n) atTop
        (𝓝 (inwardInner p.1 p.2.1 p.2.2 n))} := by
    ext p
    simp [eventually_atTop]
  have hEv : MeasurableSet {p : Fld quantumStrip × ℝ × ℝ | ∀ᶠ n : ℕ in atTop,
      Tendsto (inwardTerm p.1 p.2.1 p.2.2 n) atTop (𝓝 (inwardInner p.1 p.2.1 p.2.2 n))} := by
    rw [he]
    exact MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun n=>MeasurableSet.iInter fun _=>hInner n
  exact (measurable_snd.snd measurableSet_Ioo).inter
    (hEv.inter (measurableSet_tendsto_fun measurable_inwardInner measurable_inwardAverage))

private theorem stripWeight (γ ε : ℝ) :
    Measurable fun p : Fld quantumStrip × ℝ => ε^(γ^2/4)*Real.exp (γ*inwardAverage p.1 p.2 ε/2) :=
  (Real.measurable_exp.comp (((measurable_inwardAverage.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).const_mul γ).div_const 2)).const_mul _

/-- The exact strip choice uses zero at every invalid radius. -/
theorem measurable_stripLengthLimit (γ : ℝ) : Measurable (stripLengthLimit γ) := by
  change Measurable fun h : Fld quantumStrip => if he : ∃ μ,LocalVague univ
      (fun n=>stripLengthApprox γ h ((2:ℝ)^n)⁻¹) μ then he.choose else 0
  refine measurable_measure_choice isOpen_univ (fun n=>?_) (fun f hf hfc hfU n=>?_)
  · unfold stripLengthApprox
    split_ifs
    · exact measurable_weight (A:=Fld quantumStrip) (X:=ℝ) (P:=volume) (stripWeight γ ((2:ℝ)^n)⁻¹)
    · exact measurable_const
  · unfold stripLengthApprox
    split_ifs
    · exact measurable_weight_integral (A:=Fld quantumStrip) (X:=ℝ) (P:=volume) (stripWeight γ ((2:ℝ)^n)⁻¹)
        (fun p=>mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) hf.measurable
    · simp

/-- The entire exact measurable-reading clause of 76.1. -/
theorem quantumReadingsMeasurable (γ : ℝ) : QuantumReadingsMeasurable γ := by
  refine ⟨measurable_reflected_choice disk_conj,?_,measurable_stripShore,measurable_inwardTerm,
    measurable_inwardInner,measurable_inwardAverage,measurable_inwardConverges,measurable_stripLengthLimit γ⟩
  intro U
  exact ⟨measurable_circleTerm U,measurable_quantumCircle U,measurable_circleConverges U,
    measurable_areaLimit U γ,measurable_lengthLimit U γ⟩

end IGBlueprint.Lib.N76_1Readings

#print axioms IGBlueprint.Lib.N76_1Readings.quantumReadingsMeasurable
