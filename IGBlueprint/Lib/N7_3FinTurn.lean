import IGBlueprint.Lib.N7_3FinOut
import IGBlueprint.Lib.N8_1FinWall
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N5_3FinField

/-!
# Node 7.3: the turned field

`turn_law`: the turn of a field with the law of the pass along `v` has the law of the pass along the
flipped wall on the other side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open LQGMetric (IsZBGFFProcess)
open InteractingSLE (IsGFFWithBoundaryData IsBoundedHarmonicExtension)
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_1F (J J_mem cJ cJ_conformal cJ_dom injOn_J ne_zero_of_mem deriv_J_ne tendsto_J)

/-- The turned field, for a height function `g`. -/
def trn (g : ℂ → ℝ) (f : HField) : HField := pullAdd hWin (fun z => -z⁻¹) g f

theorem trn_eq (g : ℂ → ℝ) (f : HField) : trn g f = pullAdd hWin J (fun z => -(-1 : ℝ) * g z) f := by
  unfold trn J
  congr 1
  funext z
  ring

theorem measurable_trn {g : ℂ → ℝ} (hg : ContinuousOn g QuantumZipper.H) : Measurable (trn g) := by
  have hex : ∀ h : HField, ∃ k : HField, PullAdd J (fun z => -(-1 : ℝ) * g z) h k := fun h =>
    ⟨_, N4_5J.pullAdd_pchart (N4_5J.isConformal_pchart N7_1F.differentiableOn_J N7_1F.mapsTo_J injOn_J)
      injOn_J hg (-1) h⟩
  have h1 := N9_5.measurable_pullAdd (V := hWin) (U := hWin)
    (fun z hz => deriv_J_ne (ne_zero_of_mem hz)) hex
  rw [show trn g = _ from funext (trn_eq g)]
  exact h1

/-- The boundary values of a mean read through the turn. -/
theorem trn_gff {k : ℝ} {w : Word} {g : ℂ → ℝ} (hg : ContinuousOn g QuantumZipper.H) {B : ℝ → ℝ}
    {S : Set ℝ} (hS : S.Finite) (hB : IsBoundedHarmonicExtension B S fun z => w.mean k (J z) + g z) :
    IsGFFWithBoundaryData (w.field k) (trn g) B S := by
  refine ⟨measurable_trn hg, fun u₀ hu₀ => ?_⟩
  have he : EqOn u₀ (fun z => w.mean k (J z) + g z) QuantumZipper.H :=
    InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hS hB hu₀
  let c := N4_5J.pchart J g
  have hc : c.IsConformal :=
    N4_5J.isConformal_pchart N7_1F.differentiableOn_J N7_1F.mapsTo_J injOn_J
  have hdom : (c.dom : Set ℂ) = QuantumZipper.H := by
    rw [hc.coe_dom]
    exact N7_1F.image_J
  have hdU : c.dom ≤ hWin := hc.dom_le
  have hsplit : IsOpen ((hWin : Set ℂ) \ c.dom) := by
    rw [hdom]
    show IsOpen (QuantumZipper.H \ QuantumZipper.H)
    rw [Set.sdiff_self]
    exact isOpen_empty
  have hG : IsZBGFFProcess hWin (N4_5J.offProc hWin (w.mean k)) (w.field k) := by
    have e : N4_5J.offProc hWin (w.mean k) = fun φ (f : HField) => f φ - ∫ z, w.mean k z * φ z := by
      funext φ f
      rw [N4_5J.offProc, N7_1F.testIncl_self]
    rw [e]
    exact N7_1F.zb_word k w
  have hP := N4_5J.zbgff_pull hc hdU hsplit hG
  have e : (fun φ (f : HField) => trn g f φ - ∫ z, u₀ z * φ z) =
      fun φ f => N4_5J.offProc hWin (w.mean k) (N4_5J.ztest hc hWin φ) f := by
    funext φ f
    rw [trn_eq, N4_5J.pull_apply hc injOn_J hg hdU le_rfl (-1) (w.mean k) f φ,
      N7_1F.integral_congr_H he φ, N4_5J.pmean]
    have hm : ContinuousOn (fun z => w.mean k (J z)) QuantumZipper.H := by
      have h1 : ContinuousOn (w.mean k) QuantumZipper.H := fun z hz =>
        ((N7_1F.mean_spec k w).1 z hz).1.continuousAt.continuousWithinAt
      exact h1.comp N7_1F.differentiableOn_J.continuousOn N7_1F.mapsTo_J
    have e3 : ∫ z, (w.mean k (J z) + g z) * φ z = (∫ z, w.mean k (J z) * φ z) + ∫ z, g z * φ z := by
      rw [← integral_add (N4_5J.integrable_mul_test hm φ) (N4_5J.integrable_mul_test hg φ)]
      simp only [add_mul]
    rw [e3]
    ring
  rw [e]
  exact hP

end IGBlueprint.Lib.N7_3Fin
