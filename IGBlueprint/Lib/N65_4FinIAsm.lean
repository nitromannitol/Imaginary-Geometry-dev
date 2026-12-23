import IGBlueprint.Lib.N65_4FinIStp
import IGBlueprint.Lib.N49_2FinEnd

/-!
# Node 65.4, `RideStep`: the assembly

`data_ae`: the facts about one field hold almost surely. `bad_null`: for the root words there is almost surely no time which is not ridden. With `P x` the larger of the two
probabilities of a bad time with last visit before `x`, one has `P x ≤ p * P x` with `p < 1` as soon as `P (x - δ) = 0`. `rideStep_of`: `RideStep` from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_2Fin (LocArc)

/-- The steps of the proof. -/
structure RideSteps : Prop where
  split : SplitStep
  push : PushStep
  meet : MeetStep
  joint : JointStep
  old : OldStep
  leave : LeaveStep
  path : PathStep
  drop : DropStep
  low : LowStep

theorem I_up : Complex.I ∈ H := by show 0 < Complex.I.im; simp

/-- **The facts about one field.** -/
theorem data_ae (h : RideSteps) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {z : ℕ → ℂ} (hz : denseList hWin z) :
    ∀ᵐ g ∂w.field K, StepData z (fusedAt K w g u) := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have hrays : ∀ᵐ g ∂w.field K, ∀ i, ∀ s : Side, N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) ∧
      ∀ L ⊆ H, IsCompact L → ∃ a ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
        ∀ t ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g), a < t → Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) t ∉ L := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => ?_
    refine ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable (f := centeredOut (dual K))
      (p := fun h => N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) h) ∧
        ∀ L ⊆ H, IsCompact L → ∃ a ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) h, ∀ t ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) h, a < t →
          Xr (dual K) s.θ (w.outerSteps K) (z i) h t ∉ L) ?_
    rw [N56_9Fin.out_law]
    exact (N43_2Fin.ae_fine_half (θ := s.θ) hk hb (hzH i)).and (N43_2Fin.ae_escape (θ := s.θ) N31_2Fin.n31_2 hk hb (hzH i))
  have hleave := h.low K w u hK hw hu (fun s' g => ∀ (s : Side) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
    ∃ T ∈ Ioo a b, (parentArm (fusedAt K (s'.rootWord K) g Complex.I) s).run T ∈ half) (h.leave K hK)
  have hpath := h.low K w u hK hw hu (fun s' g => OnPath (fusedAt K (s'.rootWord K) g Complex.I))
    fun s' => h.path K _ _ hK (N49_2Fin.word_ok hK).1 I_up
  filter_upwards [rayStep K w hK hw z hz, hrays, h.split K w u hK hw hu, h.push K w u hK hw hu z hz, h.meet K w u hK hw hu z hz, h.joint K w u hK hw hu z hz,
    h.old K w u hK hw hu z hz, hleave, h.path K w u hK hw hu, hpath] with g h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, fun i s => (N43_2Fin.path_of_fine (h2 i s).1).op, fun i s => N43_2Fin.locArc_of_fine (h2 i s).1, fun i s => (h2 i s).2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem BadAt.mono {z : ℕ → ℂ} {d : Fusion} {x y : ℝ≥0} (h : BadAt z d x) (hxy : x ≤ y) : BadAt z d y := by
  obtain ⟨s, T, h1, h2, h3, h4⟩ := h
  exact ⟨s, T, h1, h2, h3, fun t ht => h4 t (hxy.trans ht)⟩

/-- **At the root words there is no bad time.** -/
theorem bad_null (h : RideSteps) {K : ℝ} (hK : narrow K) {z : ℕ → ℂ} (hz : denseList hWin z) (s : Side) :
    ∀ᵐ g ∂(s.rootWord K).field K, ∀ x, ¬ BadAt z (fusedAt K (s.rootWord K) g Complex.I) x := by
  obtain ⟨δ, hδ, p, hp, hdrop⟩ := h.drop K hK
  have hw : ∀ s : Side, (s.rootWord K).branching K := fun s => (N49_2Fin.word_ok hK).1
  have hdat := fun s => data_ae h hK (hw s) I_up hz
  let B : ℝ≥0 → Side → Set HField := fun x s => {g | BadAt z (fusedAt K (s.rootWord K) g Complex.I) x}
  have key : ∀ n : ℕ, ∀ s : Side, (s.rootWord K).field K (B (n * δ) s) = 0 := by
    intro n
    induction n with
    | zero =>
      intro s
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hdat s] with g hg hb
      obtain ⟨s', T, hT, -, -, h4⟩ := hb
      obtain ⟨t, ht⟩ := hg.path.vis s' T hT
      exact h4 t (by simp) ht
    | succ n ih =>
      set M := max ((Side.left.rootWord K).field K (B ((n + 1 : ℕ) * δ) .left)) ((Side.right.rootWord K).field K (B ((n + 1 : ℕ) * δ) .right)) with hM
      have h1 : ∀ s : Side, (s.rootWord K).field K (B ((n + 1 : ℕ) * δ) s) ≤ p * M := fun s => by
        refine le_trans (measure_mono_ae ?_) (hdrop s (B ((n + 1 : ℕ) * δ)))
        have hlow := h.low K (s.rootWord K) Complex.I hK (hw s) I_up (fun s' g => g ∉ B (n * δ) s') fun s' => measure_eq_zero_iff_ae_notMem.1 (ih s')
        filter_upwards [hdat s, hlow] with g hg hl hb
        obtain ⟨h2, h3⟩ := hg.drop hb
        refine ⟨?_, h3.mono tsub_le_self⟩
        by_contra h4
        refine hl (h3.mono ?_)
        rw [tsub_le_iff_right]
        calc ((n + 1 : ℕ) : ℝ≥0) * δ = n * δ + δ := by push_cast; ring
          _ ≤ _ := by gcongr; exact (not_le.1 h4).le
      have hprob : ∀ s : Side, IsProbabilityMeasure ((s.rootWord K).field K) := fun s => N7_1F.isProb_word K _
      have h2 : M ≤ 1 := by
        have hl := hprob .left
        have hr := hprob .right
        exact max_le prob_le_one prob_le_one
      have h3 : M = 0 := by
        by_contra h4
        have h5 : M ≤ p * M := max_le (h1 .left) (h1 .right)
        have h6 := ENNReal.mul_lt_mul_left h4 (h2.trans_lt ENNReal.one_lt_top).ne hp
        rw [one_mul] at h6
        exact absurd h5 (not_le.2 h6)
      intro s
      exact le_antisymm ((h1 s).trans (by rw [h3, mul_zero])) zero_le
  filter_upwards [ae_all_iff.2 fun n : ℕ => measure_eq_zero_iff_ae_notMem.1 (key n s)] with g hg x hx
  obtain ⟨n, hn⟩ := exists_nat_ge (x / δ)
  exact hg n (hx.mono ((div_le_iff₀ hδ).1 hn))

/-- **`RideStep` from the steps.** -/
theorem rideStep_of (h : RideSteps) : RideStep := by
  intro K w u hK hw hu z hz
  have hlow := h.low K w u hK hw hu (fun s' g => ∀ x, ¬ BadAt z (fusedAt K (s'.rootWord K) g Complex.I) x) fun s' => bad_null h hK hz s'
  filter_upwards [data_ae h hK hw hu hz, hlow] with g hg hl s T hT hin
  by_contra hb
  -- the path does not visit the point after some time
  have h1 : ∃ x : ℝ≥0, ∀ t ≥ x, tipOut (fusedAt K w g u) t ≠ (parentArm (fusedAt K w g u) s).run T :=
    eventually_atTop.1 (hg.path.lim.eventually_ne (hg.path.ne s T hT).symm)
  obtain ⟨x, hx⟩ := h1
  exact hl _ (hg.drop ⟨s, T, hT, hin, hb, hx⟩).2

end IGBlueprint.Lib.N65_4Fin
