import IGBlueprint.Lib.N27_1_NearTransfer

/-! 27.1: the identity transfers along the eventually fitting charts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)
open CollarRoute CollarLaw CollarScaled RefSucc

theorem TailTransfer {Rc : Type} [mR : MeasurableSpace Rc] {xs ys : Rc → ℕ → ℝ} (hx : ∀ n, Measurable fun r => xs r n)
    (hy : ∀ n, Measurable fun r => ys r n) (hp : ∀ r n, 0 < ys r n)
    (hx0 : ∀ r, Tendsto (xs r) atTop (𝓝 0)) (hy0 : ∀ r, Tendsto (ys r) atTop (𝓝 0))
    {Ob : Window} {R : Set ℂ} (ho : Ob ≤ hWin) (hs : points Ob ⊆ R)
    {ρ : ℝ} (hr : 0 < ρ)
    (hi : ∀ z ∈ ball (0 : ℂ) ρ, z ∈ (hWin : Set ℂ) → z ∈ points Ob)
    {D₁ : Set ℂ} (hd : D₁ ⊆ ball (0 : ℂ) 3)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {rc : Ω → Rc} {col : Ω → Fld hWin} {mb : ℝ}
    (hn : ∀ B : Set (Rc × Fld hWin), MeasurableSet[mR.prod (nearFld R)] B →
      (∀ r, gffLaw hWin (fun _ => mb) {T | (r,T) ∈ B} = 0) →
      P (E ∩ {x | (rc x, col x) ∈ B}) = 0)
    {u v : Fld hWin → ℝ≥0∞} (hu : Measurable[nearFld D₁] u)
    (hv : Measurable[nearFld D₁] v) (he : u =ᵐ[gffLaw hWin (fun _ => mb)] v) :
    ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop,
      u (pullField (isConformal_affChart (xs (rc ω) n) (hp (rc ω) n)) (col ω)) =
      v (pullField (isConformal_affChart (xs (rc ω) n) (hp (rc ω) n)) (col ω)) := by

  let A : ℕ → Set Rc := fun n => {r | |xs r n| + 3 * ys r n < ρ}
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_lt ((measurable_norm.comp (hx n)).add ((hy n).const_mul 3)) measurable_const
  have hg : ∀ n, Measurable[mR.prod (nearFld R), nearFld D₁]
      (guardedPull (fun r => xs r n) (fun r => ys r n) (fun r => hp r n) (A n)) := fun n =>
    JointNear (hx n) (hy n) (fun r => hp r n) ho hs (hA n)
      (fun r hr' => CapFits hr hi hd (hp r n) hr')
  have ht : ∀ n, ∀ᵐ ω ∂P, ω ∈ E → rc ω ∈ A n →
      u (pullField (isConformal_affChart (xs (rc ω) n) (hp (rc ω) n)) (col ω)) =
      v (pullField (isConformal_affChart (xs (rc ω) n) (hp (rc ω) n)) (col ω)) := fun n =>
    NearTransfer hn (fun r => hp r n) (hA n) (hg n) hu hv he
  filter_upwards [ae_all_iff.2 ht] with ω h hE
  have hlim : Tendsto (fun n => |xs (rc ω) n| + 3 * ys (rc ω) n) atTop (𝓝 (|(0:ℝ)| + 3 * 0)) :=
    (hx0 _).abs.add ((hy0 _).const_mul 3)
  filter_upwards [hlim.eventually (eventually_lt_nhds (show |(0:ℝ)| + 3 * 0 < ρ by simpa using hr))]
    with n hn'
  exact h n hE hn'

end IGBlueprint.Lib.N27_1
