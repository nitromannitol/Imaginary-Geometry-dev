import IGBlueprint.Lib.N27_1_RefLower
import IGBlueprint.Lib.N27_1_CodeLe
import IGBlueprint.Lib.N27_1_TrialTailBound

/-! Node 27.1, piece 14h: the reference success is at most the actual trial probability. -/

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

/-- At every late stage the reference success probability is at most the actual probability. -/
theorem compareAt (hk : flowing k) (hv : d.valid k) (hp : d.prepared k j p)
    (hc : d.goodFrame k p r c) (hw : refConditional k d.e W)
    (hS : MeasurableSet S) (hs : S ⊆ wallSet k d.e (Ioo (-1) 1))
    (hA : ∀ᵐ x ∂p.R r, ∀ n,
      MeasurableSet (sectionAt d p x n) ∧
      measureAt d p r x n (sectionAt d p x n) = d.prob p x n ∧
      ∀ᵐ v ∂measureAt d p r x n, Transfer.regular d.b.U (d.z (r.2.2.2 n)) v ∧
        (v ∈ sectionAt d p x n ↔ d.realTrial k j r n x.2 v))
    (hC : ∀ᶠ n in atTop, ∀ᵐ x ∂p.R r,
      commonCode d.b k d.θ d.e (d.z (r.2.2.2 n)) (c.cap n) (c.mark n)
        (measureAt d p r x n) (W (c.scaled n x.1))) :
    ∀ᵐ x ∂p.R r, ∀ᶠ n in atTop,
      refSucc k d.e S trialDisk (c.scaled n x.1) ≤ d.prob p x n := by
  obtain ⟨B, hB, hwon, hle⟩ := refLower hk hv hp hc hw hS hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  have hcode : ∀ᵐ x ∂p.R r, ∀ n, N ≤ n →
      commonCode d.b k d.θ d.e (d.z (r.2.2.2 n)) (c.cap n) (c.mark n)
        (measureAt d p r x n) (W (c.scaled n x.1)) := ae_all_iff.2 fun n => by
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h => absurd h hn
  filter_upwards [hA, hle, hcode, trialTail hk hv hp hc] with x hxA hxle hxc hxt
  filter_upwards [hxle, hxt, eventually_ge_atTop N] with n h1 h2 hn
  obtain ⟨hD, hprob, hae⟩ := hxA n
  refine h1.trans ((codeLe hD hB hwon (hxc n hn) ?_).trans_eq hprob)
  filter_upwards [hae] with v hv' hsucc
  exact hv'.2.2 (h2 v hv'.1 hsucc)

end Bound
end Items
end IGBlueprint.Lib.N27_1.Q025
