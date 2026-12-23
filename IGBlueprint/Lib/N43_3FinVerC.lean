import IGBlueprint.Lib.N43_3FinVerB
import IGBlueprint.Lib.N31_2FinG
import IGBlueprint.Lib.N43_2Fin

/-!
# Node 43.3, first landing: not at a break and not at the pole

`not_pole`: the exchange of ends carries the ray to a ray of the complementary word, and the pole to `0`; the proof is that of
`N43_2Fin.poleStep`. `vertexStep`: the step `VertexStep`, from the repaired 25.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N43_1Fin (codeO Reads)

variable {k θ : ℝ} {b b' : Steps} {z : ℂ}

theorem exch_inv (k : ℝ) (h : HField) : exchangeField k h = inv k (period k / 2) h := by
  refine N4_6FieldRead.pullAdd_congr_on h (fun _ _ => rfl) fun v hv => ?_
  show 2 * chi k * v.arg - period k / 2 = chi k * JA (J v) + period k / 2
  rw [JA_J (show v ∈ IGBlueprint.H from hv)]
  unfold period
  ring

/-- The code of the ray of angle `θ - π` in the exchanged field. -/
theorem code_exch {W O : Window} (hO : O ≤ hWin) (z : ℂ) (θ : ℝ) (h : HField) :
    codeO (sd k) z ((θ - π) * (sd k).σ) W O (restrictField O (exchangeField k h)) =
      codeO (sd k) z (0 * (sd k).σ) W O (restrictField O (inv k (θ * (sd k).σ) h)) := by
  have h1 : ∀ a c' : ℝ, moveField (around O z) z c' (restrictField O (inv k a h)) =
      pullAdd (around O z) (fun u => J (u + z)) (fun u => chi k * JA (J (u + z)) + (a + c')) h := fun a c' => by
    have m1 : ∀ u ∈ points (around O z), u + z ∈ H := fun u hu => hO (N25_1Fin.mem_around.1 hu)
    unfold moveField inv
    rw [restrict_shift hO, pull_shift (fun u hu => by rw [add_zero]; exact hO hu) (fun u hu => N25_1Fin.mem_around.1 hu)]
    have h2 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := around O z) (f := J) (g := fun u => u + (z + 0))
      (a := fun v => chi k * JA (J v) + a) (b := fun _ => 0 + c') J_diff J_inj.injOn J_maps (inv_cont k a)
      (differentiableOn_id.add_const _) (fun _ _ _ _ h => add_right_cancel h) (fun u hu => by rw [add_zero]; exact m1 u hu)
      continuousOn_const h
    rw [h2]
    simp only [add_zero, zero_add, add_assoc]
    rfl
  have e : period k / 2 + (θ - π) * (sd k).σ = θ * (sd k).σ + 0 * (sd k).σ := by
    show period k / 2 + (θ - π) * chi k = θ * chi k + 0 * chi k
    unfold period; ring
  unfold codeO
  rw [exch_inv, h1, h1, e]

/-- **A landing at the pole is a landing at `0` of the exchanged ray.** -/
theorem pole_to_zero (hE : Frozen31_2) (hk : flowing k) (hb : b.valid) (hb' : b'.valid) (hz : z ∈ H)
    (hl : b.law.map (exchangeField k) = b'.law) :
    ∀ᵐ h ∂b.law, Lands k θ b z h pole → Lands k (θ - π) b' (J z) (exchangeField k h) (realPt 0) := by
  have hz' : J z ∈ H := J_maps hz
  have pull : ∀ {p : HField → Prop}, (∀ᵐ g ∂b'.law, p g) → ∀ᵐ h ∂b.law, p (exchangeField k h) := fun hp => by
    rw [← hl] at hp
    exact ae_of_ae_map (meas_exch k).aemeasurable hp
  obtain ⟨j, hj⟩ := exists_lev isCompact_singleton (singleton_subset_iff.2 hz)
  have hjn : ∀ n, z ∈ points (lev (n + j)) := fun n => lev_mono (Nat.le_add_left j n) (hj rfl)
  have hjn' : ∀ n, J z ∈ points (lvJ (n + j)) := fun n => by rw [points_lvJ]; exact mem_image_of_mem J (hjn n)
  have hD : Levels (fun n => lev (n + j)) z := ⟨hjn, fun n => lev_conn _, fun n => by
    have := lev_step (n + j)
    rwa [show n + j + 1 = n + 1 + j by ring] at this, fun n => lev_in _⟩
  have hD' : Levels (fun n => lvJ (n + j)) (J z) := ⟨hjn', fun n => lvJ_conn _, fun n => by
    have := lvJ_step (n + j)
    rwa [show n + j + 1 = n + 1 + j by ring] at this, fun n => lvJ_in _⟩
  have hcov : ∀ u ∈ H, u ∈ ⋃ n, points (lev (n + j)) := fun u hu => by
    obtain ⟨n, hn⟩ := exists_lev isCompact_singleton (singleton_subset_iff.2 hu)
    exact mem_iUnion.2 ⟨n, lev_mono (Nat.le_add_right n j) (hn rfl)⟩
  have hcov' : ∀ u ∈ H, u ∈ ⋃ n, points (lvJ (n + j)) := fun u hu => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov (J u) (J_maps hu))
    exact mem_iUnion.2 ⟨n, by rw [points_lvJ]; exact ⟨J u, hn, J_J u⟩⟩
  filter_upwards [ae_reads (θ := θ) hk hb hz lev_conn lev_step lev_in, ae_image hk hb (θ * (sd k).σ) z, ae_fine_half (θ := θ) hk hb hz,
    pull (ae_reads (θ := θ - π) hk hb' hz' lvJ_conn lvJ_step lvJ_in), pull (ae_fine_half (θ := θ - π) hk hb' hz'),
    pull (landStep hE k (θ - π) b' (J z) hk hb' hz')] with h a1 a2 a3 a4 a5 ⟨q, hq, a6⟩ hl
  have hP := path_of_fine a3
  have hP' := path_of_fine a5
  obtain ⟨T, t1, t2⟩ := exits_of_reads (D := fun n => lev (n + j)) fun n => a1 (n + j) (hjn n)
  obtain ⟨T', s1, s2⟩ := exits_of_reads (D := fun n => lvJ (n + j)) fun n => a4 (n + j) (hjn' n)
  have l1 := (lands_iff.1 hl).comp (exits_late hD hP t1 fun t ht _ => hcov _ (hP.maps ht))
  have l2 := (lands_iff.1 a6).comp (exits_late hD' hP' s1 fun t ht _ => hcov' _ (hP'.maps ht))
  have key : ∀ n, pt (J (N43_1Fin.pos hWin z (halfRay k θ b z h) (T n))) =
      pt (N43_1Fin.pos hWin (J z) (halfRay k (θ - π) b' (J z) (exchangeField k h)) (T' n)) := fun n => by
    rw [← (s2 n).1, code_exch (fun u hu => (lvJ_in (n + j + 1)).2 (subset_closure hu)), ← a2 (n + j) (hjn n),
      finish_J ((t2 n).2.trans (image_mono (insert_subset hz hP.maps.image_subset))), (t2 n).1]
    rfl
  have l3 := (tendsto_J l1).congr key
  have hq0 : q = realPt 0 := tendsto_nhds_unique l2 l3
  exact hq0 ▸ a6

theorem frozen31_2 : Frozen31_2 := N31_2Fin.n31_2

/-- **Node 43.2 from the repaired 25.6 only.** -/
theorem frozen43_2 (R : R25.Repaired25_6) : Frozen43_2 := n43_2_of frozen31_2 R

variable {K : ℝ} {w : Word}

/-- **No landing at the pole.** -/
theorem not_pole (R : R25.Repaired25_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H)
    (hθ : ∃ m : ℤ, θ = π / 2 + 2 * m * π ∨ θ = -(π / 2) + 2 * m * π) :
    ∀ᵐ h ∂(w.unsigned K).law, ¬ Lands (dual K) θ (w.unsigned K) z h pole := by
  have hk := dual_flowing hK
  have hl := law_compl (K_pos hK) hw.1.1
  have h1 := not_break (θ := θ - π) R hK (compl_twoEnded hw) (J_maps hz) (by
    obtain ⟨m, h | h⟩ := hθ
    · exact ⟨m, Or.inr (by rw [h]; ring)⟩
    · exact ⟨m - 1, Or.inl (by rw [h]; push_cast; ring)⟩)
  rw [← hl] at h1
  filter_upwards [ae_of_ae_map (meas_exch (dual K)).aemeasurable h1,
    pole_to_zero (θ := θ) frozen31_2 hk.1 (steps_valid K w) (steps_valid K _) hz hl] with h h2 h3 h4
  exact h2 0 (zero_mem_breaks _) (h3 h4)

/-- **The first landing is not at a break and not at the pole**, from the repaired 25.6. -/
theorem vertexStep (R : R25.Repaired25_6) : VertexStep := by
  intro K w z hK hw hz s
  have hk := dual_flowing hK
  have hθ : ∃ m : ℤ, s.θ = π / 2 + 2 * m * π ∨ s.θ = -(π / 2) + 2 * m * π := ⟨0, by
    cases s
    · exact Or.inl (by unfold Side.θ Side.sign; push_cast; ring)
    · exact Or.inr (by unfold Side.θ Side.sign; push_cast; ring)⟩
  filter_upwards [(frozen43_2 R (dual K) s.θ (w.unsigned K) z hk.1 (steps_valid K w) hz).2.1, not_break R hK hw hz hθ,
    not_pole R hK hw hz hθ] with h h1 h2 h3
  have h4 : Lands (dual K) s.θ (w.unsigned K) z h ((inp K w z h).initial s).finish := h1.2.1
  rintro (h5 | ⟨x, hx, h5⟩)
  · exact h3 (h5 ▸ h4)
  · exact h2 x hx (h5 ▸ h4)

end IGBlueprint.Lib.N43_3Fin
