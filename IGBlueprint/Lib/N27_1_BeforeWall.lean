import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N22_1Exhaust
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N25_6Clock
import IGBlueprint.Lib.N27_1_LiveLift

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025
namespace Items

variable {s t x' : ℝ} {b : PlaneRay} {γ : Ray} {c : Curve} {f : ℂ → ℂ}

/-- IG 27.1 piece 2.01: the old history along the wall ray. -/
theorem beforeWall (k : ℝ) (ho : orderedPrefixes s b f γ c t x') :
    Before s b (wallLog k γ) := by
  obtain ⟨hC, hAd, hreg, hs, hb, -⟩ := ho
  obtain ⟨hJo, hJn, hJd, hvc, hvi, hvt, hve⟩ := hreg
  have hpts : points WallU = {w : ℂ | -1 < w.im} := by
    ext w; exact IGBlueprint.Lib.N27_1.mem_aroundI
  have hEx : Exhausts WallU (exhauster WallU) := by
    refine Classical.epsilon_spec (N22_1.exists_exhausts ?_ ?_)
    · rw [hpts]; exact (convex_halfSpace_im_gt (-1)).isConnected ⟨0, by norm_num⟩
    · rw [hpts]; norm_num
  have hv : deck 0 ∘ Ray.logPath WallU γ = Ray.logPath WallU γ := by
    funext u; simp [deck]
  show Before s b ⟨{u | Ray.live WallU γ u}, deck 0 ∘ Ray.logPath WallU γ,
    logSecants {u | Ray.live WallU γ u} (deck 0 ∘ Ray.logPath WallU γ), _⟩
  rw [hv]
  obtain ⟨hls, hla⟩ := LiveLift hJo hJn hJd hvc hvi hvt
  obtain ⟨n, hn⟩ : ∃ n, n = sInf {n | s ≤ Ray.endTime WallU γ n} := ⟨_, rfl⟩
  have hsn : s ≤ Ray.endTime WallU γ n := by
    rw [hn]; exact Nat.sInf_mem (s := {n | s ≤ Ray.endTime WallU γ n}) hs
  have hbn : (γ n).absolute s = b := by rw [hn]; exact hb
  have htip : b.atTip s := by
    have h1 := ((hAd n).1.2.2.2 s hsn).2.1
    rw [← hbn]
    unfold PlaneRay.atTip at h1 ⊢
    have h2 : ((γ n).absolute s).trace s = (γ n).trace s := by
      rw [N22_1.trace_absolute, min_self]
    have h3 : ((γ n).absolute s).inv s = (γ n).inv s := by
      unfold PlaneRay.inv; rw [h2]
    have h4 : ((γ n).absolute s).w s = (γ n).w s := by
      simp [PlaneRay.w, PlaneRay.absolute]
    have h5 : ((γ n).absolute s).η s = (γ n).η s := by simp [PlaneRay.absolute]
    rw [h2, h3, h4, h5]
    exact h1
  have hexps : Complex.exp (Ray.logPath WallU γ s) = b.η s := by
    rw [hve s hs]
    show (Ray.atClock WallU γ s).η s = b.η s
    rw [hb]
  refine ⟨hs, hJd, hls, hla, hvc, hvt, ?_, htip, ?_, ?_⟩
  · show (Ray.atClock WallU γ s).tipLog s = b.tipLog s
    rw [hb]
  · rw [← hexps]; exact Complex.exp_ne_zero _
  · intro u hu
    have huJ : Ray.live WallU γ u := hJd s hs hu
    show Complex.exp (Ray.logPath WallU γ u) = b.η u
    rw [hve u huJ]
    obtain ⟨m, hm⟩ : ∃ m, m = sInf {n | u ≤ Ray.endTime WallU γ n} := ⟨_, rfl⟩
    have hum : u ≤ Ray.endTime WallU γ m := by
      rw [hm]; exact Nat.sInf_mem (s := {n | u ≤ Ray.endTime WallU γ n}) huJ
    have hmn : m ≤ n := by
      rw [hm]; exact Nat.sInf_le (show u ≤ Ray.endTime WallU γ n from le_trans hu hsn)
    have h1 := (ordered_absolute_record hEx hC hAd hmn).2 u hum
    have h2 : Ray.atClock WallU γ u = (γ m).absolute u := by rw [hm]; rfl
    rw [h2, h1, ← hbn]
    simp [PlaneRay.absolute, min_eq_right (show u ≤ s from hu)]

end Items
end IGBlueprint.Lib.N27_1.Q025
