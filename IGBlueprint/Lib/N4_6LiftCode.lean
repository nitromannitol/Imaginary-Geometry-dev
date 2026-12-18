import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N4_6LaunchLift

/-! The normalized continuous derivative lift of a Borel conformal chart can
be read measurably, without a Borel test of chart validity. A unique lifted
path on the unit interval is recovered from its circle path and initial
real angle by Lusin–Souslin. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex Function
open scoped Classical

namespace IGBlueprint.Lib.N4_6LiftCode

open IGBlueprint IGBlueprint.Lib.N4_6ChartCode IGBlueprint.Lib.N4_6FieldRandom
open IGBlueprint.Lib.N5_3LiftBase

/-- The code of a real path consists of its initial value and its complex
exponential path. It is injective by uniqueness of covering lifts. -/
def liftCode (a : C(unitInterval,ℝ)) : ℝ × C(unitInterval,ℂ) :=
  (a 0,⟨fun u => exp ((a u : ℂ)*I),
    continuous_exp.comp ((continuous_ofReal.comp a.continuous).mul continuous_const)⟩)

theorem measurable_liftCode : Measurable liftCode := by
  refine (ContinuousMap.measurable_eval 0).prodMk (ContinuousMap.measurable_iff_eval.2 fun u => ?_)
  exact continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
    (ContinuousMap.measurable_eval u)).mul_const I)

theorem injective_liftCode : Injective liftCode := by
  intro a b he
  have h0 : a 0 = b 0 := congrArg Prod.fst he
  have hcomp : (fun u => Circle.exp (a u)) = fun u => Circle.exp (b u) := by
    funext u
    apply Subtype.ext
    rw [Circle.coe_exp,Circle.coe_exp]
    exact congrArg (fun p : ℝ × C(unitInterval,ℂ) => p.2 u) he
  have h := Circle.isCoveringMap_exp.eq_of_comp_eq a.continuous b.continuous hcomp 0 h0
  exact ContinuousMap.ext fun u => congrFun h u

/-- A jointly Borel complex family admits jointly Borel derivative versions,
agreeing wherever the complex derivative exists. -/
theorem exists_joint_deriv {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}
    (hF : Measurable fun p : Ω × ℂ => F p.1 p.2) :
    ∃ d : Ω × ℂ → ℂ, Measurable d ∧
      ∀ ω z, DifferentiableAt ℂ (F ω) z → d (ω,z) = deriv (F ω) z := by
  let G (p : Ω × ℂ) (w : ℂ) := F p.1 (p.2+w)
  have hm (w : ℂ) : Measurable fun p => G p w :=
    hF.comp (measurable_fst.prodMk (measurable_snd.add_const w))
  obtain ⟨d,hd,hde⟩ := exists_measurable_deriv_at hm (0 : ℂ)
  refine ⟨d,hd,?_⟩
  intro ω z hz
  have h1 : HasDerivAt (F ω) (deriv (F ω) z) (z + id (0 : ℂ)) := by simpa using hz.hasDerivAt
  have h := h1.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z)
  have hd' : HasDerivAt (G (ω,z)) (deriv (F ω) z) 0 := by
    simpa [G,Function.comp_def] using h
  rw [hde (ω,z) hd'.differentiableAt,hd'.deriv]

/-- For every conformal fiber, recover its continuous lift normalized by
the principal argument at the fixed interior point I. -/
theorem exists_normalized_physical_lift_code {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}
    (hF : Measurable fun p : Ω × ℂ => F p.1 p.2) :
    ∃ θ : Ω × ℂ → ℝ, Measurable θ ∧
      ∀ ω, DifferentiableOn ℂ (F ω) QuantumZipper.H → InjOn (F ω) QuantumZipper.H →
        Lift QuantumZipper.H (F ω) (fun z => θ (ω,z)) ∧
          θ (ω,I) = Complex.arg (deriv (F ω) I) := by
  obtain ⟨d,hd,hde⟩ := exists_joint_deriv hF
  let line (z : ℂ) (u : unitInterval) := (1-(u : ℝ)) • I + (u : ℝ) • z
  let Z (p : Ω × ℂ) (u : unitInterval) := d (p.1,line p.2 u)
  let Q (p : Ω × ℂ) (u : unitInterval) := Z p u / (‖Z p u‖ : ℂ)
  have hZm (u : unitInterval) : Measurable fun p => Z p u := by
    apply hd.comp (measurable_fst.prodMk _)
    exact measurable_const.add (measurable_snd.const_smul (u : ℝ))
  have hQm (u : unitInterval) : Measurable fun p => Q p u :=
    (hZm u).div (Complex.continuous_ofReal.measurable.comp (hZm u).norm)
  obtain ⟨P,hPm,hPe⟩ := exists_continuous_code hQm
  let E := measurable_liftCode.measurableEmbedding injective_liftCode
  let A (p : Ω × ℂ) := E.invFun (arg (d (p.1,I)),P p)
  have hAm : Measurable A := E.measurable_invFun.comp
    ((Complex.measurable_arg.comp (hd.comp (measurable_fst.prodMk measurable_const))).prodMk hPm)
  let θ (p : Ω × ℂ) := A p 1
  refine ⟨θ,(ContinuousMap.measurable_eval 1).comp hAm,?_⟩
  intro ω hdiff hinj
  have hO : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hconv : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
  have hI : I ∈ QuantumZipper.H := by change 0 < I.im; simp
  have hne : ∀ z ∈ QuantumZipper.H, deriv (F ω) z ≠ 0 :=
    fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hO hdiff hinj hz
  obtain ⟨a,ha,ha0,haArg⟩ := exists_arg_lift_convex hconv
    (hdiff.analyticOnNhd hO).deriv.continuousOn hne hI
    (show ArgOf (arg (deriv (F ω) I)) (deriv (F ω) I) from
      ⟨hne I hI,(norm_mul_exp_arg_mul_I _).symm⟩)
  have hEq : EqOn (fun z => θ (ω,z)) a QuantumZipper.H := by
    intro z hz
    have hline (u : unitInterval) : line z u ∈ QuantumZipper.H :=
      hconv hI hz (sub_nonneg.2 u.2.2) u.2.1 (by ring)
    have hc : Continuous (line z) := by unfold line; fun_prop
    let b : C(unitInterval,ℝ) := ⟨a ∘ line z,ha.comp_continuous hc hline⟩
    have hQ (u : unitInterval) : Q (ω,z) u = exp ((b u : ℂ)*I) := by
      have hder := hde ω (line z u) (hdiff.differentiableAt (hO.mem_nhds (hline u)))
      change d (ω,line z u) / (‖d (ω,line z u)‖ : ℂ) = _
      rw [hder]
      have hh := haArg (line z u) (hline u)
      have hn : (‖deriv (F ω) (line z u)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hh.1
      apply (div_eq_iff hn).2
      change deriv (F ω) (line z u) = exp ((a (line z u) : ℂ)*I) * _
      rw [mul_comm]
      exact hh.2
    have hQc : Continuous (Q (ω,z)) := (continuous_exp.comp
      ((continuous_ofReal.comp b.continuous).mul continuous_const)).congr fun u => (hQ u).symm
    have hP : P (ω,z) = (liftCode b).2 := ContinuousMap.ext fun u => (hPe (ω,z) hQc u).trans (hQ u)
    have hb0 : b 0 = arg (d (ω,I)) := by
      have h0 := hde ω I (hdiff.differentiableAt (hO.mem_nhds hI))
      change a (line z 0) = _
      rw [h0,← ha0]
      simp [line]
    have hB : A (ω,z) = b := by
      change E.invFun (arg (d (ω,I)),P (ω,z)) = b
      rw [← hb0,hP]
      exact E.leftInverse_invFun b
    change A (ω,z) 1 = a z
    rw [hB]
    change a (line z 1) = _
    simp [line]
  refine ⟨⟨ha.congr hEq,fun z hz => ?_⟩,(hEq hI).trans ha0⟩
  rw [hEq hz]
  exact haArg z hz

/-- For every conformal fiber, recover its continuous lift normalized by
the principal argument at the fixed interior point I. -/
theorem exists_physical_lift_code {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}
    (hF : Measurable fun p : Ω × ℂ => F p.1 p.2) :
    ∃ θ : Ω × ℂ → ℝ, Measurable θ ∧
      ∀ ω, DifferentiableOn ℂ (F ω) QuantumZipper.H → InjOn (F ω) QuantumZipper.H →
        Lift QuantumZipper.H (F ω) (fun z => θ (ω,z)) := by
  obtain ⟨θ,hθ,h⟩ := exists_normalized_physical_lift_code hF
  exact ⟨θ,hθ,fun ω hd hi => (h ω hd hi).1⟩

end IGBlueprint.Lib.N4_6LiftCode
