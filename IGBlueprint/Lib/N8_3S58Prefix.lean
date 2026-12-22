import IGBlueprint.Lib.N8_3S58Defs
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N5_4Transfer
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Spec.ZhanGT4.RealTip
import QuantumZipper.Proofs.RS.KoebeLoewnerTime

/-!
# Node 8.3, S58: a generating stage up to a live time is a Loewner chain with a global trace
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint InteractingSLE
open QuantumZipper (fwdMapInv)

theorem stage_prefix {c : Stage} (hc : c ∈ IGBlueprint.Lib.N4_6Gen.Gen) {q : ℝ≥0}
    (hq : (q : ℝ≥0∞) < c.life) :
    ∃ (r : ℝ) (V : ℝ → ℝ) (γ : ℝ → ℂ), (q : ℝ) < r ∧ Continuous V ∧ V 0 = 0 ∧
      IsLoewnerTrace V γ ∧ EqOn V c.toDrive.realDriver (Icc 0 r) ∧
      EqOn γ (fun s => c.η s.toNNReal) (Icc 0 r) ∧ c.unzip q = fwdMapInv V q := by
  obtain ⟨r, V, γ, hr, hV, hV0, hg, heq, hγ⟩ := IGBlueprint.Lib.N4_6Zip.exists_global_prefix
    (IGBlueprint.Lib.N4_6Gen.generated_of_mem hc) hc.1.1.1 hc.1.2.1 hq
  refine ⟨r, V, γ, hr, hV, hV0, hg, heq, hγ, ?_⟩
  show fwdMapInv c.toDrive.realDriver q = fwdMapInv V q
  exact (InteractingSLE.fwdMapInv_eq_of_eqOn q.coe_nonneg hr fun u hu => heq hu).symm

end IGBlueprint.Lib.N8_3
