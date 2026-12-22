import IGBlueprint.Lib.N27_1_MarkedTrial
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N27_1_CapSmall

/-! Node 27.1, piece 14f: late marked successes at the frames are real trials. -/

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

/-- For almost every input, every late marked success of a regular receiver ray is a real
trial. -/
theorem trialTail (hk : flowing k) (hv : d.valid k) (hp : d.prepared k j p)
    (hc : d.goodFrame k p r c) :
    ∀ᵐ x ∂p.R r, ∀ᶠ n in atTop, ∀ v : Ray,
      Transfer.regular d.b.U (d.z (r.2.2.2 n)) v →
      markedSuccess (Passage.ray d.b.U (d.z (r.2.2.2 n)) v k d.θ)
        k d.e (c.cap n) (c.mark n) → d.realTrial k j r n x.2 v := by
  obtain ⟨hρ, hFc, -, -, -, -, -, hxs, hys, -, -, heven, hae⟩ := hc.1
  have h0 : (0 : ℂ) ∈ closure (halfDisk (2 * c.ρ)) := by
    refine isClosed_closure.mem_of_tendsto
      ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hxs) (heven.mono fun n hn => ?_)
    have h := hn.1 ((N27_1.TrialDisk.2.2.2.2 0).2 ⟨by norm_num, by norm_num⟩)
    simpa [Frame.aff] using h
  have hF : Tendsto c.F (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (c.F 0)) := by
    have h : 𝓝[halfDisk (2 * c.ρ)] (0 : ℂ) = 𝓝[IGBlueprint.H] 0 :=
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (ball_mem_nhds 0 (by positivity)))
    rw [← h]
    exact (hFc 0 h0).mono_left (nhdsWithin_mono _ subset_closure)
  have hr : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  filter_upwards [hae] with x hx
  obtain ⟨hT, hF0, hev⟩ := hx
  filter_upwards [hev, Transfer.fromFrame hk hv hp hc, CapSmall hxs hys c.pos hF hr]
    with n h1 h2 h3 v hreg hs
  have himg : c.cap n '' trialDisk = capImage c.F (c.xs n) (c.ys n) :=
    image_comp c.F (c.aff n) trialDisk
  have hoff : (Passage.ray d.b.U (d.z 0) x.2 k d.θ).offset = -d.θ * (Seed.flow k 0 0).σ := by
    simp [Passage.ray, Passage.fromRay, Passage.project, Passage.logLine]
  show (Passage.ray d.b.U (d.z 0) x.2 k d.θ).trial
    (Passage.ray d.b.U (d.z (r.2.2.2 n)) v k d.θ) k d.e r.1.1
    (ball ((Passage.ray d.b.U (d.z 0) x.2 k d.θ).pos r.2.2.1) (1 / ((j : ℝ) + 1)))
  refine markedTrial hk h2.1 hreg hT hoff h1.1 h1.2 ?_ hs
  rw [himg, ← hF0]
  exact h3

end Bound
end Items
end IGBlueprint.Lib.N27_1.Q025
