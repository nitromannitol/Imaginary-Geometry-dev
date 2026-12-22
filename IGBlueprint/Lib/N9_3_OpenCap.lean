import IGBlueprint.Updates
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N10_1Tail

/-! Card 9.3/01: a cap missed by the chord lies in the incident pocket. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem OpenCap {c : Curve} {s : Side} (hc : halfChord c) (hs : c.Simple) (hd : Disjoint c.trace s.physicalRay) {x h : ℝ} (hx : x ∈ s.ray) (hh : h ∈ Ioo (0 : ℝ) 1) (hclear : c ∉ N9_2.approaches x h) :
    QuantumZipper.H ∩ Metric.ball (x : ℂ) (h * |x|) ⊆ points (incident c s.sign).dom := by
  obtain ⟨hq, -, hqbase⟩ := N7_2Pocket.full_ray_pocket hs hc hd
  set q := incident c s.sign with hqdef
  have hofc : q.ofChord c := hq.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Side.ray] at hx
  have hr : 0 < h * |x| := mul_pos hh.1 (abs_pos.2 hx0)
  have hxbase : realPt x ∈ q.base := by
    rw [hqbase]; exact ⟨x, hx, rfl⟩
  have hcl : realPt x ∈ closure (onSphere q.dom) := N6_6Region.base_closure hofc hxbase
  obtain ⟨z₀, -, hcomp⟩ := hofc.2.2.2.1
  have hsub : points q.dom ⊆ QuantumZipper.H \ c.finiteTrace := by
    rw [hcomp]; exact connectedComponentIn_subset _ _
  have hopen : IsOpen (pt '' Metric.ball (x : ℂ) (h * |x|)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hmem : realPt x ∈ pt '' Metric.ball (x : ℂ) (h * |x|) :=
    ⟨(x : ℂ), Metric.mem_ball_self hr, rfl⟩
  obtain ⟨y, ⟨w, hwb, hwy⟩, ⟨w', hw', hwy'⟩⟩ := mem_closure_iff.1 hcl _ hopen hmem
  have hww : w' = w := OnePoint.coe_injective (hwy'.trans hwy.symm)
  rw [hww] at hw'
  have hcap : QuantumZipper.H ∩ Metric.ball (x : ℂ) (h * |x|) ⊆ QuantumZipper.H \ c.finiteTrace :=
    fun v hv => ⟨hv.1, fun hvc => hclear ⟨v, hvc, hv.2⟩⟩
  have hconv : IsPreconnected (QuantumZipper.H ∩ Metric.ball (x : ℂ) (h * |x|)) := by
    have hH : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
    exact (hH.inter (convex_ball _ _)).isPreconnected
  have hwcap : w ∈ QuantumZipper.H ∩ Metric.ball (x : ℂ) (h * |x|) := ⟨(hsub hw').1, hwb⟩
  have h1 := hconv.subset_connectedComponentIn hwcap hcap
  have h2 : connectedComponentIn (H \ c.finiteTrace) z₀ = connectedComponentIn (H \ c.finiteTrace) w :=
    connectedComponentIn_eq (by rw [← hcomp]; exact hw')
  rw [hcomp, h2]
  exact h1

end IGBlueprint.Lib.N9_3
