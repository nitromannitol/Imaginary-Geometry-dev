import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1RefNear
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N25_2FieldMeas
import InteractingSLE.GFF.PushforwardMeas
import IGBlueprint.Lib.N27_1_PushRead
import IGBlueprint.Lib.N27_1_PullOnObs

/-! 27.1: the guarded affine pull of the field is jointly measurable from the near field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)

def guardedPull {Rc : Type} (x y : Rc → ℝ) (hp : ∀ r, 0 < y r) (A : Set Rc)
    (p : Rc × Fld hWin) : Fld hWin :=
  if p.1 ∈ A then pullField (isConformal_affChart (x p.1) (hp p.1)) p.2 else 0

theorem JointNear {Rc : Type} [mR : MeasurableSpace Rc] {x y : Rc → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hp : ∀ r, 0 < y r)
    {Ob : Window} {R : Set ℂ} (ho : Ob ≤ hWin) (hs : points Ob ⊆ R) {D : Set ℂ} {A : Set Rc} (ha : MeasurableSet A)
    (hfit : ∀ r ∈ A, ∀ z ∈ closure ((affChart (x r) (y r)).2.1 '' D),
      z ∈ (hWin : Set ℂ) → z ∈ points Ob) :
    Measurable[mR.prod (nearFld R), nearFld D] (guardedPull x y hp A) := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap (guardedPull x y hp A)
    (⨆ (ψ : Test hWin) (_ : ∀ z, z ∉ D → ψ z = 0),
      MeasurableSpace.comap (fun T : Fld hWin => T ψ) inferInstance) ≤ _
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun ψ hψ => ?_
  rw [← measurable_iff_comap_le]
  set F : Rc → Test hWin := fun r => pushTest (isConformal_affChart (x r) (hp r)) ψ with hF
  have hFm : ∀ z, Measurable fun r => F r z := fun z => PushRead hx hy hp ψ z
  have hFs : ∀ r ∈ A, tsupport (F r) ⊆ Ob := by
    intro r hr
    refine RefNear.tsupport_subset_of_vanish (R := (affChart (x r) (y r)).2.1 '' D) (hfit r hr)
      fun w hw => ?_
    have hc := isConformal_affChart (x r) (hp r)
    by_cases hwd : w ∈ (affChart (x r) (y r)).dom
    · show pushTest hc ψ w = 0
      rw [InteractingSLE.Chart.pushTest_apply_of_mem hc ψ hwd,
        hψ ((affChart (x r) (y r)).1 w) fun h1 => hw ⟨_, h1, hc.inv_fwd hwd⟩, mul_zero]
    · exact InteractingSLE.Chart.pushTest_apply_of_notMem hc ψ hwd
  have h := PullOnObs ho hs (F := F) hFm ha hFs
  have e : (fun T : Fld hWin => T ψ) ∘ guardedPull x y hp A
      = fun p : Rc × Fld hWin => if p.1 ∈ A then p.2 (F p.1) else (0 : ℝ) := by
    funext p
    show guardedPull x y hp A p ψ = _
    unfold guardedPull
    by_cases hA : p.1 ∈ A
    · rw [if_pos hA, if_pos hA]
      rfl
    · rw [if_neg hA, if_neg hA]
      rfl
  rw [e]
  exact h

end IGBlueprint.Lib.N27_1
