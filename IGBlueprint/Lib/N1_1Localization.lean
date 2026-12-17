import IGBlueprint.Lib.N1_1Stopped
import IGBlueprint.Lib.N1_1SIto

/-! Simultaneous localization of the gap martingale and its square by continuous exits. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {Y M : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem local_of_exit (ha : StronglyAdapted 𝓕 Y) (hc : ∀ ω, Continuous (Y · ω))
    (h0 : ∀ ω, M 0 ω = 0) (hm : ∀ ω, Continuous (M · ω))
    (hs : ∀ k : ℕ, Martingale (fun t ω => M (min t (exitT Y k ω)) ω) 𝓕 P) :
    IsLocalMartingale M 𝓕 P := by
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun k ω => ↑(exitT Y k ω)
  refine ⟨τ,⟨⟨fun k => isStoppingTime_exitT (fun t => (ha t).measurable) hc _,
    ae_of_all _ fun ω => WithTop.tendsto_coe_atTop.comp (tendsto_exitT hc ω)⟩,
    ae_of_all _ fun ω k l hkl => WithTop.coe_le_coe.mpr
      (exitT_mono Y ω (by exact_mod_cast hkl))⟩,fun k => ?_⟩
  have he : stoppedProcess (fun t => {ω | ⊥ < τ k ω}.indicator (M t)) (τ k) =
      fun t ω => M (min t (exitT Y k ω)) ω := by
    funext t ω
    unfold τ
    rw [stoppedProcess_coe,indicator_apply]
    split
    · rfl
    · next h =>
      have hz : exitT Y k ω = 0 := nonpos_iff_eq_zero.mp
        (WithTop.coe_le_coe.mp (not_lt.mp h))
      simp [hz,h0]
  rw [he]
  exact ⟨hs k,fun ω => ((hm ω).comp (continuous_id.min continuous_const)).isCadlag⟩

theorem adapted_min {R : Ω → ℝ≥0}
    (hR : IsStoppingTime 𝓕 (fun ω => (R ω : WithTop ℝ≥0)))
    (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous (M · ω)) :
    StronglyAdapted 𝓕 (fun t ω => M (min t (R ω)) ω) := by
  have h := (ha.isStronglyProgressive_of_rightContinuous
    fun ω => (hc ω).isRightContinuous).stronglyAdapted_stoppedProcess hR
  simpa only [show stoppedProcess M (fun ω => (R ω : WithTop ℝ≥0)) =
    fun t ω => M (min t (R ω)) ω from funext fun t => funext fun ω =>
      stoppedProcess_coe M R t ω] using h

def control (X : Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  |X ω t - X ω 0| + |∫ s in (0 : ℝ)..t, (X ω s)⁻¹|

def cap (X : Ω → ℝ → ℝ) (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min t (exitT (control X) k ω)

theorem local_pair (b σ x : ℝ) (hx : 0 ≤ x) (X : Ω → ℝ → ℝ)
    (hg : ∀ᵐ ω ∂P, Continuous (X ω) ∧ (∀ s, 0 ≤ X ω s) ∧
      (∀ᵐ s ∂volume, 0 ≤ s → 0 < X ω s) ∧ X ω 0 = x ∧
      ∀ t : ℝ≥0, IntervalIntegrable (fun s => (X ω s)⁻¹) volume 0 t)
    (ha : StronglyAdapted 𝓕 (control X)) (hc : ∀ ω, Continuous (control X · ω))
    (hA : StronglyAdapted 𝓕 (fun (t : ℝ≥0) ω => corrected b (X ω) t))
    (hC : ∀ ω, Continuous fun t : ℝ≥0 => corrected b (X ω) t)
    (hm : ∀ k n, Martingale (fun t ω => correctedTest b σ n (X ω) (cap X k t ω)) 𝓕 P)
    (hq : ∀ k n, Martingale (fun t ω => correctedTest b σ n (X ω) (cap X k t ω) ^ 2 -
      testClock σ n (X ω) (cap X k t ω)) 𝓕 P) :
    IsLocalMartingale (fun (t : ℝ≥0) ω => corrected b (X ω) t) 𝓕 P ∧
    IsLocalMartingale (fun (t : ℝ≥0) ω => corrected b (X ω) t ^ 2 - σ^2 * (t : ℝ)) 𝓕 P := by
  have pair (k : ℕ) :
      Martingale (fun (t : ℝ≥0) ω => corrected b (X ω) (cap X k t ω)) 𝓕 P ∧
      Martingale (fun (t : ℝ≥0) ω => corrected b (X ω) (cap X k t ω)^2 - σ^2 * cap X k t ω) 𝓕 P := by
    have hs := isStoppingTime_exitT (fun t => (ha t).measurable) hc (k : ℝ≥0)
    refine stopped_limits b σ ((k : ℝ) + x) X (cap X k) ?_
      (adapted_min hs hA hC) (adapted_min hs (M := fun t _ => (t : ℝ))
        (fun _ => stronglyMeasurable_const) (fun _ => NNReal.continuous_coe)) (hm k) (hq k)
    filter_upwards [hg] with ω h
    obtain ⟨hc',hn,hp,hx0,hi⟩ := h
    refine ⟨hc',hn,hp,by rw [hx0]; simp,fun t => ?_⟩
    let u := min t (exitT (control X) k ω)
    have ht : u ≤ k := (min_le_right _ _).trans (exitT_le _ _ _)
    have h0 : |control X 0 ω| ≤ ((k : ℝ≥0) : ℝ) := by simp [control]
    have hb := abs_le_of_le_exitT hc h0 (show u ≤ exitT (control X) k ω from min_le_right _ _)
    have hle := (le_abs_self _).trans hb
    simp only [control,NNReal.coe_natCast] at hle
    have h1 := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hle)
    have h2 := (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hle)
    change 0 ≤ (u : ℝ) ∧ (u : ℝ) ≤ _ ∧ X ω u ≤ _ ∧ _ ∧ _
    refine ⟨u.2, ?_,by linarith,hi u,h2.trans (le_add_of_nonneg_right hx)⟩
    exact (show (u : ℝ) ≤ k by exact_mod_cast ht).trans (le_add_of_nonneg_right hx)
  exact ⟨local_of_exit ha hc (fun _ => by simp [corrected]) hC (fun k => (pair k).1),
    local_of_exit ha hc (fun _ => by simp [corrected])
      (fun ω => ((hC ω).pow 2).sub (continuous_const.mul NNReal.continuous_coe))
      (fun k => (pair k).2)⟩

end IGBlueprint.Lib.N1_1.GapCutoff
