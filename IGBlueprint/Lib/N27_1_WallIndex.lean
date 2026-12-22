import IGBlueprint.Lib.N27_1_WallLimit
import IGBlueprint.Lib.N27_1LiveSecants

/-! Node 27.1, piece 5g: the integer of the landing tested by an iterated limit. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N29_1

namespace Items
namespace WallReadout
variable {k d : ℝ} {e : Side} {R : Reader} {A : Ang} {x : WallSample}

-- 5g
theorem wallIndex (hk : flowing k) (ht : typical k e d x)
    (hr : correct WallU R) (ha : angles WallU A) (he : ends R x.1) (j : ℤ) :
    indexTest R A x.1 j ↔
      (Passage.ray hWin Complex.I x.1 k 0).terminalIndex (xR R x.1) j := by
  obtain ⟨hu, hH, hTl⟩ := wallClock hk ht
  have hT : R.T x.1 = Ray.endTime WallU x.1 := (hr.2.2 x.1 hu).1
  have hmono : StrictMono (Ray.endTime WallU x.1) :=
    strictMono_nat_of_lt_succ fun m => (hu.2.2.1 m).1
  have hlim := ((wallLimit hk ht hr).1 he).1
  have hv : deck 0 ∘ Ray.logPath WallU x.1 = Ray.logPath WallU x.1 := by
    funext t
    simp [deck]
  have harg : ∀ s t, (Passage.ray hWin Complex.I x.1 k 0).arg s t =
      logSecants {r | Ray.live WallU x.1 r} (Ray.logPath WallU x.1) s t +
        expTurn (Ray.logPath WallU x.1 s) (Ray.logPath WallU x.1 t) := by
    intro s t
    show logSecants {r | Ray.live WallU x.1 r} (deck 0 ∘ Ray.logPath WallU x.1) s t +
      expTurn ((deck 0 ∘ Ray.logPath WallU x.1) s) ((deck 0 ∘ Ray.logPath WallU x.1) t) = _
    rw [hv]
  have hAeq : ∀ m, (fun l => A (x.1, R.T x.1 m, R.T x.1 l)) =ᶠ[atTop] fun l =>
      (Passage.ray hWin Complex.I x.1 k 0).arg (Ray.endTime WallU x.1 m)
        (Ray.endTime WallU x.1 l) := by
    intro m
    filter_upwards [eventually_gt_atTop m] with l hl
    rw [hT, harg]
    exact ha.2 x.1 hu _ _ (hmono hl) ⟨l, le_rfl⟩
  have hpR : ∀ m, pointR R x.1 (R.T x.1 m) =
      (Passage.ray hWin Complex.I x.1 k 0).pos (Ray.endTime WallU x.1 m) := by
    intro m
    rw [hT, pointR_live hr hu ⟨m, le_rfl⟩, ray_pos x.1]
  have hI : (Passage.ray hWin Complex.I x.1 k 0).I = {t | Ray.live WallU x.1 t} := rfl
  have fwd : ∀ i : ℤ, (Passage.ray hWin Complex.I x.1 k 0).terminalIndex (xR R x.1) i →
      indexTest R A x.1 i := by
    intro i hi
    have h1 := (hI ▸ hTl : Tendsto (Ray.endTime WallU x.1) atTop
      (late (Passage.ray hWin Complex.I x.1 k 0).I)).eventually hi.2
    filter_upwards [h1] with m hm
    rw [hpR m]
    exact (hm.2.comp (hI ▸ hTl)).congr' (hAeq m).symm
  refine ⟨fun h => ?_, fwd j⟩
  obtain ⟨j', hj'⟩ : ∃ i : ℤ,
      (Passage.ray hWin Complex.I x.1 k 0).terminalIndex (xR R x.1) i := by
    have hreg := hu.1
    obtain ⟨hJo, hJne, hJd, hc, hinj, hlo, -⟩ := hreg
    refine LiveSecants.exists_terminalIndex_project
      (b := Passage.logLine WallU x.1 (Seed.flow k 0 0) 0 0) (z := Complex.I) hJo hJne hJd
      ?_ ?_ ?_ rfl ?_ ?_ hlim
    · show ContinuousOn (deck 0 ∘ Ray.logPath WallU x.1) _
      rw [hv]
      exact hc
    · show InjOn (deck 0 ∘ Ray.logPath WallU x.1) _
      rw [hv]
      exact hinj
    · show Tendsto (Complex.re ∘ (deck 0 ∘ Ray.logPath WallU x.1)) atBot atBot
      rw [hv]
      exact hlo
    · obtain ⟨s, hs⟩ := hJne
      refine (TermIndex.mem_late_iff ⟨s, hs⟩).2 ⟨s, hs, fun t ht' => ?_⟩
      have h1 := hH t ht'.1
      obtain ⟨-, -, -, -, -, -, hexp⟩ := hu.1
      have h2 : Complex.exp (Ray.logPath WallU x.1 t) = (Ray.atClock WallU x.1 t).η t :=
        hexp t ht'.1
      show (Passage.ray hWin Complex.I x.1 k 0).pos t ∈ IGBlueprint.H
      rw [ray_pos x.1]
      show Complex.exp (Ray.logPath WallU x.1 t) + Complex.I ∈ IGBlueprint.H
      rw [h2]
      exact h1
    · intro h0
      have := congrArg Complex.im h0
      simp at this
  obtain ⟨m, h1, h2⟩ := (h.and (fwd j' hj')).exists
  have h3 := add_left_cancel (tendsto_nhds_unique h1 h2)
  have h4 : fullTurn ≠ 0 := by
    unfold fullTurn
    positivity
  have h5 : j = j' := by exact_mod_cast mul_right_cancel₀ h4 h3
  rwa [h5]

end WallReadout
end Items
end IGBlueprint.Lib.N27_1.Q025
