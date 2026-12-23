import IGBlueprint.Lib.N43_2FinInv
import IGBlueprint.Lib.N43_2FinCst
import IGBlueprint.Lib.N43_2FinCls

/-!
# Node 43.2: the ray misses the pole for a constant height

`poleStep`: the step `PoleStep` from the repaired 25.6 and the frozen 31.2. The inversion carries the ray to a ray in the field of the
steps `stp`, which has a jump `-(4 - k) λ` at `0`. If the first ray lands at the pole, the second one lands at `0`, and by 25.6 the
jump is at most `-2 λ`, so `k ≤ 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N43_1Fin (codeO Reads imW Pair half_fits half_greenian code_sample code_loc)
open IGBlueprint.Lib.N25_6Fin (Alive data)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- The image windows. -/
def lvJ (n : ℕ) : Window := imW J (lev n)

theorem points_lvJ (n : ℕ) : points (lvJ n) = J '' points (lev n) := conf_JJ.homeo.points_imW (lev_sub n)

theorem lvJ_closure (n : ℕ) : closure (points (lvJ n)) = J '' closure (points (lev n)) := by
  rw [points_lvJ]; exact conf_JJ.homeo.closure_image (lev_compact n) (lev_in n).2

theorem lvJ_compact (n : ℕ) : IsCompact (closure (points (lvJ n))) := by
  rw [lvJ_closure]; exact (lev_compact n).image_of_continuousOn (J_diff.continuousOn.mono (lev_in n).2)

theorem lvJ_step (n : ℕ) : insideCompactly (lvJ n) (lvJ (n + 1)) :=
  ⟨lvJ_compact n, by rw [lvJ_closure, points_lvJ]; exact image_mono (lev_step n).2⟩

theorem lvJ_in (n : ℕ) : insideCompactly (lvJ n) hWin :=
  ⟨lvJ_compact n, by rw [lvJ_closure]; exact (image_mono (lev_in n).2).trans J_maps.image_subset⟩

theorem lvJ_conn (n : ℕ) : IsConnected (points (lvJ n)) := by
  rw [points_lvJ]; exact (lev_conn n).image _ (J_diff.continuousOn.mono (lev_sub n))

/-- The ray read from the field, along windows. -/
theorem ae_reads (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {D : ℕ → Window} (hc : ∀ n, IsConnected (points (D n)))
    (hs : ∀ n, insideCompactly (D n) (D (n + 1))) (hi : ∀ n, insideCompactly (D n) hWin) :
    ∀ᵐ h ∂b.law, ∀ n, z ∈ points (D n) → Reads hWin z (halfRay k θ b z h) (D n)
      (codeO (sd k) z (θ * (sd k).σ) (D n) (D (n + 1)) (restrictField (D (n + 1)) h)) := by
  refine ae_all_iff.2 fun n => ?_
  by_cases hn : z ∈ points (D n)
  · exact (code_sample (h := id) (good hk) (N43_1Fin.version_of frozen28_3 hk) (half_fits hb) (version (θ := θ) hk hb hz).2 hn (hc n)
      (hc (n + 1)) (hs n) (hi (n + 1))).mono fun h h1 _ => h1
  · exact ae_of_all _ fun h h1 => absurd h1 hn

/-- The code of angle `0` in the image field with a height. -/
theorem code_angle {W O : Window} (hO : O ≤ hWin) (z : ℂ) (c : ℝ) (h : HField) :
    codeO (sd k) z c W O (restrictField O (inv k 0 h)) = codeO (sd k) z (0 * (sd k).σ) W O (restrictField O (inv k c h)) := by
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
  unfold codeO
  rw [h1, h1]
  simp only [zero_mul, add_zero, zero_add]

/-- The image of the codes. -/
theorem ae_image (hk : flowing k) (hb : b.valid) (c : ℝ) (z : ℂ) :
    ∀ᵐ h ∂b.law, ∀ n, z ∈ points (lev n) → (codeO (sd k) z c (lev n) (lev (n + 1)) (restrictField (lev (n + 1)) h)).map (atInfinity J) =
      codeO (sd k) (J z) (0 * (sd k).σ) (lvJ n) (lvJ (n + 1)) (restrictField (lvJ (n + 1)) (inv k c h)) := by
  refine ae_all_iff.2 fun n => ?_
  by_cases hn : z ∈ points (lev n)
  swap
  · exact ae_of_all _ fun h h1 => absurd h1 hn
  have hp : Pair (points hWin) (lev n, lev (n + 1)) :=
    ⟨lev_conn n, lev_conn (n + 1), lev_step n, lev_compact (n + 1), (lev_in (n + 1)).2⟩
  have h1 := code_loc hk (N43_1Fin.version_of frozen28_3 hk) conf_JJ half_greenian.1 le_rfl (N25_6Fin.mean_spec hb).1 c hp hn
  filter_upwards [h1] with h h2 _
  refine (h2 hWin (inv k 0 h) le_rfl ?_).trans (code_angle (fun u hu => (lvJ_in (n + 1)).2 (subset_closure hu)) _ _ _)
  unfold inv
  have hO : MapsTo J (points (lev (n + 1))) (points hWin) := J_maps.mono_left (lev_sub _)
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := lev (n + 1)) (b := fun v => -chi k * JA v) J_diff J_inj.injOn J_maps (inv_cont k 0)
    (J_diff.mono (lev_sub _)) J_inj.injOn hO (continuousOn_const.mul (JA_cont.mono (lev_sub _))), ← N27_3Fin.pullAdd_self (lev_sub (n + 1))]
  congr 1
  · funext u; exact (J_J u).symm
  · funext u
    rw [J_J]; ring

/-- The exits and the ends of the codes. -/
theorem exits_of_reads {D : ℕ → Window} {γ : Ray} {c : ℕ → Curve} (h : ∀ n, Reads hWin z γ (D n) (c n)) :
    ∃ T : ℕ → ℝ, Exits D (N43_1Fin.pos hWin z γ) (Alive (around hWin z) γ) (fun n => N43_1Fin.pos hWin z γ (T n)) T ∧
      ∀ n, (c n).finish = pt (N43_1Fin.pos hWin z γ (T n)) ∧
        (c n).trace ⊆ pt '' insert z (N43_1Fin.pos hWin z γ '' Alive (around hWin z) γ) := by
  choose T h1 h2 h3 h4 h5 using h
  refine ⟨T, ⟨h1, h2, h3, fun _ => rfl⟩, fun n => ⟨by rw [h5 n]; exact crv_finish _, ?_⟩⟩
  rw [h5 n, N43_1Fin.Trk.trace_crv]
  exact image_mono (insert_subset_insert (image_mono (N28_2Fin.low_alive (h1 n))))

theorem finish_J {c : Curve} (hc : c.trace ⊆ pt '' H) : (c.map (atInfinity J)).finish = atInfinity J c.finish := by
  have h1 : IsCompact c.trace := (N9_8.isClosed_trace c).isCompact
  have h2 : ContinuousOn (atInfinity J) c.trace :=
    (N43_1Fin.contOn_atInfinity QuantumZipper.isOpen_H J_diff.continuousOn).mono hc
  rw [N17_2Chart.map_eq h1 subset_rfl h2, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
  exact congrArg (atInfinity J) (N17_2Chart.run_coe c 1).symm

theorem tendsto_J {x : ℕ → ℂ} (h : Tendsto (fun n => pt (x n)) atTop (𝓝 pole)) :
    Tendsto (fun n => pt (J (x n))) atTop (𝓝 (realPt 0)) := by
  have h1 : Tendsto x atTop (Bornology.cobounded ℂ) := by
    have h2 := tendsto_comap_iff.2 h
    change Tendsto x atTop (comap ((↑) : ℂ → OnePoint ℂ) (𝓝 OnePoint.infty)) at h2
    rwa [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h2
  have h3 : Tendsto (fun n => J (x n)) atTop (𝓝 (((0 : ℝ) : ℂ))) := by
    have h4 := (tendsto_inv₀_cobounded.comp h1).neg
    rwa [neg_zero, ← Complex.ofReal_zero] at h4
  exact (OnePoint.continuous_coe.tendsto _).comp h3

/-- **The ray misses the pole**, for a constant height. -/
theorem poleStep (hE : Frozen31_2) (R : R25.Repaired25_6) : PoleStep := by
  intro k θ b z hk hb hz h2 ⟨m, hm⟩
  set c := θ * (sd k).σ
  set M := m + c - period k
  set d := stp k M with hd
  have hdv : d.valid := stp_valid k M
  have hz' : J z ∈ H := J_maps hz
  have hinv : AEMeasurable (inv k c) b.law := (measurable_inv k c).aemeasurable
  have pull : ∀ {p : HField → Prop}, (∀ᵐ g ∂d.law, p g) → ∀ᵐ h ∂b.law, p (inv k c h) := fun hp => by
    rw [hd, ← map_inv hk.1 hb hm c] at hp
    exact ae_of_ae_map hinv hp
  -- 25.6
  have h25 : ∀ᵐ g ∂d.law, Lands k 0 d (J z) g (realPt 0) → (limUnder (𝓝[>] 0) d.value - limUnder (𝓝[<] 0) d.value) / lam k ≤ -2 := by
    have h3 := (R k hk).2.2 d hdv (J z) hz' 0
    have h4 := N43_1Fin.sample_proper (h := id) half_greenian.2.1 (version (θ := 0) hk hdv hz').2
    simp only [zero_mul, add_zero] at h4
    dsimp only at h3
    rw [← h4.2] at h3
    filter_upwards [ae_of_ae_map h4.1 h3] with g h5 h6 using (h5 h6).1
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
  filter_upwards [ae_reads (θ := θ) hk hb hz lev_conn lev_step lev_in, ae_image hk hb c z, ae_fine_half (θ := θ) hk hb hz,
    pull (ae_reads (θ := 0) hk hdv hz' lvJ_conn lvJ_step lvJ_in), pull (ae_fine_half (θ := 0) hk hdv hz'),
    pull (landStep hE k 0 d (J z) hk hdv hz'), pull h25] with h a1 a2 a3 a4 a5 ⟨q, hq, a6⟩ a7 hl
  have hP := path_of_fine a3
  have hP' := path_of_fine a5
  obtain ⟨T, t1, t2⟩ := exits_of_reads (D := fun n => lev (n + j)) fun n => a1 (n + j) (hjn n)
  obtain ⟨T', s1, s2⟩ := exits_of_reads (D := fun n => lvJ (n + j)) fun n => a4 (n + j) (hjn' n)
  have l1 := (lands_iff.1 hl).comp (exits_late hD hP t1 fun t ht _ => hcov _ (hP.maps ht))
  have l2 := (lands_iff.1 a6).comp (exits_late hD' hP' s1 fun t ht _ => hcov' _ (hP'.maps ht))
  have key : ∀ n, pt (J (N43_1Fin.pos hWin z (halfRay k θ b z h) (T n))) =
      pt (N43_1Fin.pos hWin (J z) (halfRay k 0 d (J z) (inv k c h)) (T' n)) := fun n => by
    rw [← (s2 n).1, ← a2 (n + j) (hjn n), finish_J ((t2 n).2.trans (image_mono (insert_subset hz hP.maps.image_subset))), (t2 n).1]
    rfl
  have l3 := (tendsto_J l1).congr key
  have hq0 : q = realPt 0 := tendsto_nhds_unique l2 l3
  have h8 := a7 (hq0 ▸ a6)
  have e1 : limUnder (𝓝[>] 0) d.value = M := N5_2Fin.limR_eq (by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    show (if y < 0 then period k else 0) + M = M
    rw [ite_eq_right (not_lt.2 hy.le), zero_add])
  have e2 : limUnder (𝓝[<] 0) d.value = period k + M := N5_2Fin.limL_eq (by
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    show (if y < 0 then period k else 0) + M = _
    rw [ite_eq_left hy])
  have hlam := N4_3.lam_pos hk.1
  rw [e1, e2, N25_6Fin.period_eq hk.1, div_le_iff₀ hlam] at h8
  nlinarith

end IGBlueprint.Lib.N43_2Fin
