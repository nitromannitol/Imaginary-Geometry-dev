import IGBlueprint.Lib.N21_3ExpLinear
import IGBlueprint.Lib.N21_3RankGen
import IGBlueprint.Lib.N21_3JointRank
import IGBlueprint.Lib.N21_3ModePath
import IGBlueprint.Lib.N21_3KFlow

set_option autoImplicit false
noncomputable section
open Set Complex MeasureTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

abbrev ModeIndex := Option (Fin 2)
abbrev ChartIndex := ModeIndex ⊕ ModeIndex

def coord (i : ChartIndex) : (ChartIndex → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

def clockCLM := coord (.inr none)

def slopeLinear (p : Seed) (C : ℝ) (i : Fin 2) : (ChartIndex → ℝ) →L[ℝ] ℝ :=
  ![(C⁻¹) • coord (.inl (some 1)) - (p.A/2) • coord (.inr (some 0)) + (p.b/2) • coord (.inr (some 1)),
    (C⁻¹) • coord (.inl (some 0)) - (p.A/2) • coord (.inr (some 1)) - (p.b/2) • coord (.inr (some 0))] i

def slopeMap (p : Seed) (C : ℝ) (i : Fin 2) (x : ChartIndex → ℝ) : ℝ := Real.exp (-(clockCLM x))*slopeLinear p C i x

def transformed (p : Seed) (C : ℝ) (i : ModeIndex) (x : ChartIndex → ℝ) : ℝ := i.elim (coord (.inl none) x) (fun j=>slopeMap p C j x)

theorem contDiff_transformed (p : Seed) (C : ℝ) (i : ModeIndex) : ContDiff ℝ 3 (transformed p C i) := by
  cases i with
  | none=>exact (coord (.inl none)).contDiff
  | some i=>change ContDiff ℝ 3 (slopeMap p C i);unfold slopeMap;fun_prop

theorem fderiv_transformed_noise (p : Seed) (C : ℝ) (i : ModeIndex) (x v : ChartIndex → ℝ)
    (hv : clockCLM v=0) :
    fderiv ℝ (transformed p C i) x v=i.elim (v (.inl none)) (fun j=>Real.exp (-(clockCLM x))*slopeLinear p C j v) := by
  cases i
  · change fderiv ℝ (coord (.inl none)) x v=v (.inl none)
    rw [(coord (.inl none)).hasFDerivAt.fderiv]
    rfl
  · rename_i j
    change fderiv ℝ (fun x=>Real.exp (-(clockCLM x))*slopeLinear p C j x) x v=_
    rw [fderiv_exp_linear,hv,zero_mul,sub_zero]
    rfl

theorem fderiv2_transformed_noise (p : Seed) (C : ℝ) (i : ModeIndex) (x v : ChartIndex → ℝ)
    (hv : clockCLM v=0) : fderiv ℝ (fderiv ℝ (transformed p C i)) x v v=0 := by
  cases i
  · change fderiv ℝ (fderiv ℝ (coord (.inl none))) x v v=0
    have he : fderiv ℝ (coord (.inl none))=fun _=>coord (.inl none) := funext fun z=>(coord (.inl none)).hasFDerivAt.fderiv
    rw [he]
    rw [(hasFDerivAt_const (coord (.inl none)) x).fderiv]
    rfl
  · exact fderiv2_exp_linear_clock_zero _ _ x v hv

theorem fderiv_transformed_drift (p : Seed) (C : ℝ) (i : ModeIndex) (x b : ChartIndex → ℝ)
    (hb : b (.inl none)=0) :
    fderiv ℝ (transformed p C i) x b=i.elim 0 (fun j=>Real.exp (-(clockCLM x))*(slopeLinear p C j b-clockCLM b*slopeLinear p C j x)) := by
  cases i
  · change fderiv ℝ (coord (.inl none)) x b=0
    simpa [coord] using hb
  · exact fderiv_exp_linear _ _ _ _

end IGBlueprint.Lib.N21_3
