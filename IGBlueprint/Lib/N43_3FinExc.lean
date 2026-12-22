import IGBlueprint.Lib.N43_3FinExcLim
import IGBlueprint.Lib.N43_3FinSym

/-!
# Node 43.3: the ray in the exchanged field

`exchangeStep`: the step `ExchangeStep`. The codes are moved by `J z = -1/z` (`ae_image`, from 24.3). The field of the image is
`inv k c h`; the exchanged field with the angle `θ ± π` differs from it by a multiple of the period (`code_add`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_1Fin (codeO Reads)
open IGBlueprint.Lib.N28_4Fin (sd good)

variable {k θ θ' : ℝ} {b b' : Steps} {z : ℂ}

/-- The code only sees the added height up to the period. -/
theorem code_add {W O : Window} (hO : O ≤ hWin) (z : ℂ) {c c' : ℝ} {a a' : ℂ → ℝ} (ha : ContinuousOn a H) (ha' : ContinuousOn a' H)
    (j : ℤ) (e : ∀ v ∈ H, a' v + c' = a v + c + j * (sd k).r) (h : HField) :
    codeO (sd k) z c' W O (restrictField O (pullAdd hWin J a' h)) = codeO (sd k) z c W O (restrictField O (pullAdd hWin J a h)) := by
  have m1 : ∀ u ∈ points (around O z), u + z ∈ H := fun u hu => hO (N25_1Fin.mem_around.1 hu)
  have h1 : ∀ (f : ℂ → ℝ) (d : ℝ), ContinuousOn f H → moveField (around O z) z d (restrictField O (pullAdd hWin J f h)) =
      pullAdd (around O z) (fun u => J (u + z)) (fun u => f (u + z) + d) h := fun f d hf => by
    unfold moveField
    rw [restrict_shift hO, pull_shift (fun u hu => by rw [add_zero]; exact hO hu) (fun u hu => N25_1Fin.mem_around.1 hu)]
    have h2 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := around O z) (f := J) (g := fun u => u + (z + 0))
      (a := f) (b := fun _ => 0 + d) J_diff J_inj.injOn J_maps hf
      (differentiableOn_id.add_const _) (fun _ _ _ _ h => add_right_cancel h) (fun u hu => by rw [add_zero]; exact m1 u hu)
      continuousOn_const h
    rw [h2]
    simp only [add_zero, zero_add]
    rfl
  have mt : ContinuousOn (fun u : ℂ => u + z) (points (around O z)) := (continuous_id.add continuous_const).continuousOn
  have h3 : pullAdd (around O z) (fun u => J (u + z)) (fun u => a' (u + z) + c') h =
      shift (pullAdd (around O z) (fun u => J (u + z)) (fun u => a (u + z) + c) h) (j * (sd k).r) := by
    have h4 := PlaneTurn.pullAdd_shift (V := around O z) (U := hWin) (f := fun u => J (u + z)) (g := fun u => a (u + z) + c)
      (g' := fun u => a' (u + z) + c') (J_diff.comp (differentiableOn_id.add_const _) m1)
      (fun _ _ _ _ h => add_right_cancel (J_inj h)) (fun u hu => J_maps (m1 u hu)) ((ha.comp mt m1).add continuousOn_const)
      0 (-(j * (sd k).r)) (fun u hu => by show a' (u + z) + c' = a (u + z) + c - _; rw [e _ (m1 u hu)]; ring) h
    rwa [N25_2Pin.shift_zero, zero_sub, neg_neg] at h4
  unfold codeO
  rw [h1 a' c' ha', h1 a c ha, h3]
  congr 2
  exact (Quot.sound ⟨j, rfl⟩).symm

/-- Levels from the seed on. -/
theorem exists_levels (hz : z ∈ H) : ∃ j : ℕ, Levels (fun n => lev (n + j)) z ∧ (∀ u ∈ H, u ∈ ⋃ n, points (lev (n + j))) ∧
    Levels (fun n => lvJ (n + j)) (J z) ∧ ∀ u ∈ H, u ∈ ⋃ n, points (lvJ (n + j)) := by
  obtain ⟨j, hj⟩ := exists_lev isCompact_singleton (singleton_subset_iff.2 hz)
  have hjn : ∀ n, z ∈ points (lev (n + j)) := fun n => lev_mono (Nat.le_add_left j n) (hj rfl)
  have hcov : ∀ u ∈ H, u ∈ ⋃ n, points (lev (n + j)) := fun u hu => by
    obtain ⟨n, hn⟩ := exists_lev isCompact_singleton (singleton_subset_iff.2 hu)
    exact mem_iUnion.2 ⟨n, lev_mono (Nat.le_add_right n j) (hn rfl)⟩
  refine ⟨j, ⟨hjn, fun n => lev_conn _, fun n => ?_, fun n => lev_in _⟩, hcov,
    ⟨fun n => by rw [points_lvJ]; exact mem_image_of_mem J (hjn n), fun n => lvJ_conn _, fun n => ?_, fun n => lvJ_in _⟩, fun u hu => ?_⟩
  · have := lev_step (n + j)
    rwa [show n + j + 1 = n + 1 + j by ring] at this
  · have := lvJ_step (n + j)
    rwa [show n + j + 1 = n + 1 + j by ring] at this
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov (J u) (J_maps hu))
    exact mem_iUnion.2 ⟨n, by rw [points_lvJ]; exact ⟨J u, hn, J_J u⟩⟩

/-- **The ray in the exchanged field.** -/
theorem exchangeStep : ExchangeStep := by
  intro k θ θ' b b' z hk hb hb' hz hθ _ h0' hc hv
  have hz' : J z ∈ H := J_maps hz
  have hT : AEMeasurable (exchangeField k) b.law := (meas_exch k).aemeasurable
  have hlaw := law_exch k hb hb' h0' hc hv
  have pull : ∀ {p : HField → Prop}, (∀ᵐ g ∂b'.law, p g) → ∀ᵐ h ∂b.law, p (exchangeField k h) := fun hp => by
    rw [← hlaw] at hp
    exact ae_of_ae_map hT hp
  obtain ⟨j, hD, hcov, hD', hcov'⟩ := exists_levels hz
  have hr : (sd k).r = 2 * π * chi k := N25_6Fin.flow_r hk.1
  have hσ : (sd k).σ = chi k := rfl
  obtain ⟨i, hi⟩ : ∃ i : ℤ, θ' = θ - π + i * (2 * π) := by
    rcases hθ with h | h
    · exact ⟨1, by rw [h]; push_cast; ring⟩
    · exact ⟨0, by rw [h]; push_cast; ring⟩
  filter_upwards [ae_reads (θ := θ) hk hb hz lev_conn lev_step lev_in, ae_image hk hb (θ * (sd k).σ) z,
    ae_fine_half (θ := θ) hk hb hz, land k θ b z hk hb hz,
    pull (ae_reads (θ := θ') hk hb' hz' lvJ_conn lvJ_step lvJ_in), pull (ae_fine_half (θ := θ') hk hb' hz'),
    pull (land k θ' b' (J z) hk hb' hz')] with h a1 a2 a3 ⟨q, hq, a4⟩ b1 b3 ⟨q', hq', b4⟩
  refine limit_map N6_3.iso_exchange hz hz' a3 b3 hq hq' a4 b4 hD hD' hcov hcov' (fun n => a1 (n + j) (hD.mem n))
    (fun n => b1 (n + j) (hD'.mem n)) fun n => ?_
  have e1 := a2 (n + j) (hD.mem n)
  have hO : lvJ (n + j + 1) ≤ hWin := fun u hu => (lvJ_in _).2 (subset_closure hu)
  have e2 := code_add (k := k) (W := lvJ (n + j)) hO (J z) (c := 0 * (sd k).σ) (c' := θ' * (sd k).σ)
    (a := fun v => chi k * JA (J v) + θ * (sd k).σ) (a' := lift k) (inv_cont k _) (lift_cont k) i (fun v hv => by
      rw [JA_J hv, hr, hσ, hi]
      unfold lift period
      ring) h
  have hs : (codeO (sd k) z (θ * (sd k).σ) (lev (n + j)) (lev (n + j + 1)) (restrictField (lev (n + j + 1)) h)).trace ⊆ pt '' H := by
    obtain ⟨T, t1, -, -, t4, t5⟩ := a1 (n + j) (hD.mem n)
    rw [t5, N43_1Fin.Trk.trace_crv]
    refine image_mono (insert_subset hz ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact (path_of_fine a3).maps (N28_2Fin.low_alive t1 ht)
  refine Eq.trans ?_ (e1.trans e2.symm)
  refine N17_2Chart.map_congr hs ?_
  rintro _ ⟨u, hu, rfl⟩
  exact N6_3.exchange_pt (ne_zero_of_H hu)

end IGBlueprint.Lib.N43_3Fin
