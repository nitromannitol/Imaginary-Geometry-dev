import IGBlueprint.Lib.N79_1FedMrgCon
import IGBlueprint.Lib.N63_3FinRay

/-!
# `MergeStep` of node 79.1 from one part

`MissCorner`: a line from the side `e` which meets the last arc of the landing ray has not been at the landing point before.
`merge_off`: the statement of `MergeStep` for a line with this property, with no hypothesis. `mergeStep_of`: `MergeStep` from `MissCorner`.
In `N79_1FedMrgRch` the assembly of `HitStep` uses `merge_off` only, so there `MissCorner` is not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedMrg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Lands FirstMeet MergeStep ReachStep CornerStep)
open IGBlueprint.Lib.N28_2Fin (Co LocArc)

variable {k : ℝ} {b : Steps} {z : ℂ}

/-- The half disc with its real points, on the sphere. -/
def halfBase (c ε : ℝ) : Set Sph := pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε}

/-- **From the common arc to the piece of the stopped line.** -/
theorem subarc_of {G : HField} {L : Curve} {S : ℝ → ℝ → ℝ} {y u t τ r c ε : ℝ} {v : ℝ → ℂ} (hL : Turns k G L y S) (hτ : τ ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo u t)
    (hv : ContinuousOn v (Icc u t)) (hi : InjOn v (Icc u t)) (hC : Co v (fun s => value (L.run s)) r τ)
    (hin : ∀ σ ∈ Icc 0 τ, ∃ ζ : ℂ, L.run σ = pt ζ ∧ 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε) :
    ∃ a' b' : ℝ, u < a' ∧ a' < b' ∧ b' < t ∧ (Curve.ofFun fun s => pt (v (a' + (b' - a') * s))).subarc (L.through (halfBase c ε)ᶜ) := by
  -- the exit is later
  set T := L.firstTime (halfBase c ε)ᶜ with hT
  have hTT : τ < T := by
    have h1 := (hL.cont τ ⟨hτ.1.le, hτ.2⟩).continuousAt (Ico_mem_nhds hτ.1 hτ.2)
    obtain ⟨ζ, e1, e2, e3⟩ := hin τ ⟨hτ.1.le, le_rfl⟩
    have h2 : ∀ᶠ s in 𝓝 τ, ‖value (L.run s) + c‖ < ε := by
      refine ((h1.add continuousAt_const).norm).eventually_lt continuousAt_const ?_
      show ‖value (L.run τ) + (c:ℂ)‖ < ε
      rw [e1, N79_1Cross.value_pt]; exact e3
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine lt_of_lt_of_le (show τ < min (τ + δ) 1 from lt_min (by linarith) hτ.2) (le_csInf (insert_nonempty _ _) ?_)
    rintro s (rfl | ⟨hs, hs'⟩)
    · exact min_le_right _ _
    · by_contra hlt
      obtain ⟨l1, l2⟩ := lt_min_iff.1 (not_le.1 hlt)
      refine hs' ?_
      rcases le_or_gt s τ with h4 | h4
      · obtain ⟨ζ, a1, a2, a3⟩ := hin s ⟨hs.1, h4⟩
        exact ⟨ζ, ⟨a2, a3⟩, a1.symm⟩
      · exact ⟨_, ⟨hL.upper s ⟨hs.1, l2⟩, h3 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)⟩, N79_1Cross.pt_value (hL.finite s ⟨hs.1, l2⟩)⟩
  have hT1 : T ≤ 1 := (N37_3.firstTime_mem L _).2
  have la : LocArc v r := by
    obtain ⟨d, hd, h1⟩ := Metric.isOpen_iff.1 isOpen_Ioo r hr
    rw [Real.ball_eq_Ioo] at h1
    have h2 : Icc (r - d / 2) (r + d / 2) ⊆ Icc u t := fun s hs => Ioo_subset_Icc_self (h1 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact ⟨d / 2, by linarith, hv.mono h2, hi.mono h2⟩
  have lb : LocArc (fun s => value (L.run s)) τ := by
    obtain ⟨d, hd, h1⟩ := Metric.isOpen_iff.1 isOpen_Ioo τ hτ
    rw [Real.ball_eq_Ioo] at h1
    have h2 : Icc (τ - d / 2) (τ + d / 2) ⊆ Ico (0:ℝ) 1 := fun s hs => Ioo_subset_Ico_self (h1 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    refine ⟨d / 2, by linarith, hL.cont.mono h2, fun s hs s' hs' e => ?_⟩
    have e' : L.run s = L.run s' := by
      rw [← N79_1Cross.pt_value (hL.finite s (h2 hs)), ← N79_1Cross.pt_value (hL.finite s' (h2 hs'))]; exact congrArg pt e
    exact hL.simple (Ico_subset_Icc_self (h2 hs)) (Ico_subset_Icc_self (h2 hs')) e'
  obtain ⟨b', hb', τ', hτ', l1, l2, he⟩ := hC.arcs la lb (Iio_mem_nhds hr.2) (Iio_mem_nhds hTT)
  refine ⟨r, b', hr.1, l1, hb', ?_⟩
  have h1 : (Curve.ofFun fun s => pt (v (r + (b' - r) * s))) = L.part τ τ' := by
    refine he.trans (N1_2.ofFun_congr fun s hs => ?_)
    refine N79_1Cross.pt_value (hL.finite _ ⟨?_, ?_⟩)
    · nlinarith [hτ.1, mul_nonneg (sub_pos.2 l2).le hs.1]
    · have h3 : τ' < 1 := lt_of_lt_of_le hτ' hT1
      nlinarith [mul_le_mul_of_nonneg_left hs.2 (sub_pos.2 l2).le]
  rw [h1]
  exact N63_3Fin.part_sub L hτ.1.le l2.le (le_of_lt hτ') (hτ.1.trans hTT)

/-- **`MergeStep` for a line which has not been at the landing point.** -/
theorem merge_off (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ G ∂b.law,
    ∀ (v : Passage) (u t x₀ w : ℝ) (e : Side), Lands k b G z v u t x₀ w e → ∀ (y : ℚ) (τ r c ε : ℝ), (y : ℝ) - x₀ ∈ e.ray → (b.word k y 0).ready →
      FirstMeet (b.line k y 0 G) v u t τ r → (∀ σ ∈ Ico 0 τ, (b.line k y 0 G).run σ ≠ pt x₀) →
      (∀ σ ∈ Icc 0 τ, ∃ ζ : ℂ, (b.line k y 0 G).run σ = pt ζ ∧ 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε) →
        ∃ a' b' : ℝ, u < a' ∧ a' < b' ∧ b' < t ∧
          (Curve.ofFun fun s => pt (v.pos (a' + (b' - a') * s))).subarc ((b.line k y 0 G).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ) := by
  obtain ⟨d, hd⟩ := N43_1Fin.exists_dense hWin ⟨z, hz⟩
  have h1 : ∀ᵐ G ∂b.law, ∀ y : ℚ, (b.word k y 0).ready → (∃ S, Turns k G (b.line k y 0 G) y S) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, (b.line k y 0 G).run t ∈ half → ∃ j τ, N62_6Fin.Ride (fun s => value ((b.line k y 0 G).run s))
        (N43_2Fin.Xr k 0 b (d j) G) (N43_2Fin.Lv k 0 b (d j) G) t τ :=
    ae_all_iff.2 fun y => by
      by_cases hr : (b.word k y 0).ready
      · filter_upwards [ae_turns hk hb hr, ae_rides hk hb hr hd] with G g1 g2 _ using ⟨g1, g2⟩
      · exact Eventually.of_forall fun G h => absurd h hr
  filter_upwards [ae_env hk hb hz hd, h1] with G E hG v u t x₀ w e hv y τ r c ε hside hr hf hoff hin
  obtain ⟨⟨S, hS⟩, hR⟩ := hG y hr
  exact subarc_of hS hf.1 hf.2.1 hv.cont (inj_of hv.lift) (common_arc hk E hv hS hR hside hf hoff) hin

/-- **Part: the line has not been at the landing point.** -/
def MissCorner : Prop := ∀ k : ℝ, flowing k → ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ᵐ G ∂b.law,
  ∀ (v : Passage) (u t x₀ w : ℝ) (e : Side), Lands k b G z v u t x₀ w e → ∀ (y : ℚ) (τ r : ℝ), (y : ℝ) - x₀ ∈ e.ray → (b.word k y 0).ready →
    FirstMeet (b.line k y 0 G) v u t τ r → ∀ σ ∈ Ico 0 τ, (b.line k y 0 G).run σ ≠ pt x₀

/-- **`MergeStep` from this part.** -/
theorem mergeStep_of (h : MissCorner) : MergeStep := by
  intro k hk b hb z hz
  filter_upwards [merge_off hk hb hz, h k hk b hb z hz] with G g1 g2 v u t x₀ w e hv y τ r c ε h1 h2 h3 h4
  exact g1 v u t x₀ w e hv y τ r c ε h1 h2 h3 (g2 v u t x₀ w e hv y τ r h1 h2 h3) h4

end IGBlueprint.Lib.N79_1FedMrg
