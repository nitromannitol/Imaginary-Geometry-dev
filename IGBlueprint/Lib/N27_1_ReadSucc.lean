import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1RefNear
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N25_2FieldMeas
import InteractingSLE.GFF.PushforwardMeas
import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1_JointNear
import IGBlueprint.Lib.N27_1_CapFits

/-! 27.1: the reference success probability is read measurably from the near field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)
open CollarRoute CollarLaw CollarScaled RefSucc

theorem ReadSucc {Rc : Type} [mR : MeasurableSpace Rc] {xs ys : Rc → ℕ → ℝ} (hx : ∀ n, Measurable fun r => xs r n)
    (hy : ∀ n, Measurable fun r => ys r n) (hp : ∀ r n, 0 < ys r n)
    (hx0 : ∀ r, Tendsto (xs r) atTop (𝓝 0)) (hy0 : ∀ r, Tendsto (ys r) atTop (𝓝 0))
    {Ob : Window} {R : Set ℂ} (ho : Ob ≤ hWin) (hs : points Ob ⊆ R)
    {ρ : ℝ} (hr : 0 < ρ)
    (hi : ∀ z ∈ ball (0 : ℂ) ρ, z ∈ (hWin : Set ℂ) → z ∈ points Ob)
    {D₁ : Set ℂ} (hd : D₁ ⊆ ball (0 : ℂ) 3)
    (h22 : H22) {k : ℝ} (hk : flowing k) (e' : Side) (δ : ℝ) :
    ∃ ps : ℕ → Rc × Fld hWin → ℝ≥0∞,
      (∀ n, Measurable[mR.prod (nearFld R)] (ps n)) ∧
      ∀ r, ∀ᶠ n in atTop, ∀ T : Fld hWin, ps n (r,T) = refSucc k e' (wallSet k e' (Ioo (-δ) δ)) D₁
          (pullField (isConformal_affChart (xs r n) (hp r n)) T) := by
  have hAm : ∀ n, MeasurableSet {r | |xs r n| + 3 * ys r n < ρ} := fun n =>
    measurableSet_lt ((continuous_abs.measurable.comp (hx n)).add ((hy n).const_mul 3))
      measurable_const
  have hJ := fun n => JointNear (hx n) (hy n) (fun r => hp r n) ho hs (D := D₁) (hAm n)
    (fun r hr' => CapFits hr hi hd (hp r n) hr')
  have hS := (refSucc_spec h22 hk e' (wallSet k e' (Ioo (-δ) δ)) D₁).1
  refine ⟨fun n p => refSucc k e' (wallSet k e' (Ioo (-δ) δ)) D₁
    (guardedPull (fun r => xs r n) (fun r => ys r n) (fun r => hp r n)
      {r | |xs r n| + 3 * ys r n < ρ} p), fun n => hS.comp (hJ n), fun r => ?_⟩
  have ht : Tendsto (fun n => |xs r n| + 3 * ys r n) atTop (𝓝 0) := by
    simpa using (hx0 r).abs.add ((hy0 r).const_mul 3)
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn T
  have hmem : r ∈ {r | |xs r n| + 3 * ys r n < ρ} := hn
  unfold guardedPull
  rw [if_pos hmem]

end IGBlueprint.Lib.N27_1
