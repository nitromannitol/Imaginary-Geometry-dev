import IGBlueprint.Lib.N27_1_WallRays
import IGBlueprint.Lib.N27_1_FrameNull

/-! Node 27.1, piece 14c: the reference bound along the frames of a record. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items
namespace Bound
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {p : d.Plan}
  {k : ℝ} {j n : ℕ} {e : Side} {r : Rc} {c : Frame d.b}
  {W : HField → Measure Ray} {S : Set WallSample} {B : Set Ray}

/-- At every late stage the reference success probability at the scaled field is at most the
conditional probability of one fixed set of winning rays. -/
theorem refLower (hk : flowing k) (hv : d.valid k) (hp : d.prepared k j p)
    (hc : d.goodFrame k p r c) (hw : refConditional k d.e W)
    (hS : MeasurableSet S) (hs : S ⊆ wallSet k d.e (Ioo (-1) 1)) :
    ∃ B : Set Ray, MeasurableSet B ∧ (∀ w ∈ B, Transfer.won k d.e w) ∧
      ∀ᵐ x ∂p.R r, ∀ᶠ n in atTop, refSucc k d.e S trialDisk (c.scaled n x.1) ≤
        W (c.scaled n x.1) B := by
  obtain ⟨B, hB, hwon, hr⟩ := wallRays (e := d.e) hk hS hs
  obtain ⟨A, hA, h0, hle⟩ := wallBound hk hw hS hB hr
  refine ⟨B, hB, hwon, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Transfer.frameNull hk hv hp hc)
  have h : ∀ᵐ x ∂p.R r, ∀ n, N ≤ n → c.scaled n x.1 ∉ A := ae_all_iff.2 fun n => by
    by_cases hn : N ≤ n
    · exact (hN n hn A hA h0).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h => absurd h hn
  filter_upwards [h] with x hx
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hle _ (hx n hn)

end Bound
end Items
end IGBlueprint.Lib.N27_1.Q025
