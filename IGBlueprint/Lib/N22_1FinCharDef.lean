import IGBlueprint.Lib.N22_1FinPathDef
import IGBlueprint.Lib.N22_1FinFlat

/-!
# Node 22.1, uniqueness: vocabulary for couplings of a stopped ray with the flat plane field

`recP V t s`: the record of the coded ray `s` at the time `t` stopped at the exit from `V`.
`PlaneChar p V Q Mh`: under the (infinite) measure `Q` on pairs (coded ray, plane field), the field
is the flat field, the ray is admissible and stopped at the exit from `V`, and given the record at
the stopped time the field is Gaussian with mean `Mh t` and the Green covariance off the trace. Off
the trace the mean is the mean of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

/-- the stopped record of a coded ray -/
def recP (V : Window) (t : ℝ) (s : RayPath) : ℝ × PlaneRay := capRec V t (rayDecode s)

theorem measurable_cap_good (V : Window) (t : ℝ) : Measurable fun e : Good => cap V t e.1 :=
  measurable_const.min (measurable_exitTime V)

open scoped Classical in
theorem measurable_capRec_good (V : Window) (t : ℝ) : Measurable fun e : Good => capRec V t e.1 := by
  refine (measurable_cap_good V t).prodMk ?_
  have hT : ∀ u, Measurable fun e : Good => min (cap V t e.1) u := fun u =>
    (measurable_cap_good V t).min measurable_const
  refine measurable_planeRay_of (fun u => ?_) (fun u => ?_) (fun u => ?_) ?_ ?_
  · exact measurable_at_time (u := fun e => e.U) (fun e => e.2.1) measurable_rayU (hT u)
  · exact measurable_at_time (u := fun e => e.X) (fun e => e.2.2.2) measurable_rayX (hT u)
  · exact measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) measurable_rayη (hT u)
  · have : (fun e : Good => decide (Continuous (e.1.absolute (cap V t e.1)).U ∧
        Continuous (e.1.absolute (cap V t e.1)).η)) = fun _ => true :=
      funext fun e => decide_eq_true ⟨(good_absolute e.2 _).1, (good_absolute e.2 _).2.1⟩
    rw [this]; exact measurable_const
  · have : (fun e : Good => decide (Continuous (e.1.absolute (cap V t e.1)).X)) =
        fun _ => true := funext fun e => decide_eq_true (good_absolute e.2 _).2.2
    rw [this]; exact measurable_const

theorem measurable_recP (V : Window) (t : ℝ) : Measurable (recP V t) := by
  have h : Measurable fun s : RayPath => (⟨rayDecode s, rayDecode_good s⟩ : Good) :=
    Measurable.subtype_mk measurable_rayDecode
  have h1 := (measurable_capRec_good V t).comp h
  have e : recP V t = (fun e : Good => capRec V t e.1) ∘
      fun s : RayPath => (⟨rayDecode s, rayDecode_good s⟩ : Good) := by
    funext s
    rfl
  rw [e]
  exact h1

/-- the complement of the trace at the stopped time -/
def outP (V : Window) (t : ℝ) (s : RayPath) : Set ℂ :=
  (rayDecode s).outside (cap V t (rayDecode s))

/-- integrals of characters against weights of the record -/
def CharAt (V : Window) (Q : Measure (RayPath × Fld ⊤)) (t : ℝ) (M : ℝ × PlaneRay → ℝ)
    (φ : TestC) : Prop :=
  ∀ w : ℝ × PlaneRay → ℂ, Measurable w → (∃ C, ∀ y, ‖w y‖ ≤ C) →
    Integrable (fun y => w (recP V t y.1)) Q →
      ∫ y, w (recP V t y.1) * cis (y.2 φ) ∂Q =
        ∫ y, w (recP V t y.1) *
          charGaussian (M (recP V t y.1)) (greenCov (outP V t y.1) φ φ) ∂Q

/-- off the trace the mean is the mean of the ray -/
def OffAt (p : Seed) (V : Window) (Q : Measure (RayPath × Fld ⊤)) (t : ℝ) (M : ℝ × PlaneRay → ℝ)
    (φ : TestC) : Prop :=
  ∀ᵐ y ∂Q, tsupport φ ⊆ outP V t y.1 →
    M (recP V t y.1) = ∫ z, (rayDecode y.1).mean p (cap V t (rayDecode y.1)) z * φ z

/-- the mean is linear in the test -/
def LinAt (V : Window) (Q : Measure (RayPath × Fld ⊤)) (t : ℝ) (M : TestC → ℝ × PlaneRay → ℝ) :
    Prop :=
  ∀ (a b : ℝ) (φ χ : TestC), ∀ᵐ y ∂Q, M (a • φ + b • χ) (recP V t y.1) =
    a * M φ (recP V t y.1) + b * M χ (recP V t y.1)

/-- a positive function of the record of finite integral -/
def FinAt (V : Window) (Q : Measure (RayPath × Fld ⊤)) (S : ℝ) : Prop :=
  ∃ w : ℝ × PlaneRay → ℝ≥0∞, Measurable w ∧ (∀ y, 0 < w y ∧ w y ≤ 1) ∧
    ∫⁻ y, w (recP V S y.1) ∂Q < ⊤

/-- **A coupling of a stopped ray with the flat field, seen through characters.** -/
structure PlaneChar (p : Seed) (V : Window) (Q : Measure (RayPath × Fld ⊤))
    (Mh : ℝ → TestC → ℝ × PlaneRay → ℝ) : Prop where
  snd : Q.map Prod.snd = flat
  adm : ∀ᵐ y ∂Q, Adm p V (rayDecode y.1)
  fin : ∀ S, FinAt V Q S
  meas : ∀ t φ, Measurable (Mh t φ)
  lin : ∀ t, LinAt V Q t (Mh t)
  off : ∀ t φ, OffAt p V Q t (Mh t φ) φ
  char : ∀ t φ, CharAt V Q t (Mh t φ) φ

end IGBlueprint.Lib.N22_1Fin
