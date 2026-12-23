import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N31_2FinCopy

/-!
# Node 43.2: the rays of the half-plane are plane rays up to each level

`lev n`: an exhaustion of the half-plane by convex windows. `copy_plane`: for each level there is a plane field, in a given set
of full measure, which agrees with the field of the half-plane in the next level up to the period, and whose rays from a
countable set of seeds agree with the rays of the half-plane up to the exit from the level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N43_1Fin (gr gr_exit gr_ent restrict_move inside_around zero_around exit_around half_greenian half_fits)
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N28_2Fin (Fine)

/-! ### The levels -/

/-- The level `n`. -/
def lev (n : ℕ) : Window :=
  ⟨{w | 1 / ((n : ℝ) + 2) < w.im} ∩ ball 0 ((n : ℝ) + 2), (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball⟩

theorem mem_lev {n : ℕ} {w : ℂ} : w ∈ points (lev n) ↔ 1 / ((n : ℝ) + 2) < w.im ∧ ‖w‖ < n + 2 := by
  show w ∈ {w : ℂ | 1 / ((n : ℝ) + 2) < w.im} ∩ ball 0 ((n : ℝ) + 2) ↔ _
  rw [mem_inter_iff, mem_ball_zero_iff]; rfl

theorem closure_lev (n : ℕ) : closure (points (lev n)) ⊆ {w | 1 / ((n : ℝ) + 2) ≤ w.im} ∩ closedBall 0 ((n : ℝ) + 2) :=
  closure_minimal (fun w hw => ⟨(mem_lev.1 hw).1.le, by simpa using (mem_lev.1 hw).2.le⟩)
    ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)

theorem lev_compact (n : ℕ) : IsCompact (closure (points (lev n))) :=
  (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 2)).of_isClosed_subset isClosed_closure ((closure_lev n).trans inter_subset_right)

theorem lev_step (n : ℕ) : insideCompactly (lev n) (lev (n + 1)) := by
  refine ⟨lev_compact n, fun w hw => mem_lev.2 ?_⟩
  obtain ⟨h1, h2⟩ := closure_lev n hw
  have h3 : 1 / (((n + 1 : ℕ) : ℝ) + 2) < 1 / ((n : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  rw [mem_closedBall, dist_zero_right] at h2
  exact ⟨h3.trans_le h1, by push_cast; linarith⟩

theorem lev_sub (n : ℕ) : points (lev n) ⊆ H := fun w hw =>
  show 0 < w.im from (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)).trans (mem_lev.1 hw).1

theorem lev_in (n : ℕ) : insideCompactly (lev n) hWin :=
  ⟨lev_compact n, (lev_step n).2.trans (lev_sub (n + 1))⟩

theorem lev_conn (n : ℕ) : IsConnected (points (lev n)) := by
  refine ⟨⟨Complex.I, mem_lev.2 ⟨?_, ?_⟩⟩, ?_⟩
  · rw [Complex.I_im, div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  · rw [Complex.norm_I]; linarith [n.cast_nonneg (α := ℝ)]
  · exact ((convex_halfSpace_im_gt _).inter (convex_ball _ _)).isPreconnected

theorem lev_mono : Monotone fun n => points (lev n) :=
  monotone_nat_of_le_succ fun n => subset_closure.trans (lev_step n).2

/-- A compact set of the half-plane is in a level. -/
theorem exists_lev {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) : ∃ n, K ⊆ points (lev n) := by
  refine hK.elim_directed_cover (fun n => points (lev n)) (fun n => (lev n).isOpen) (fun w hw => ?_)
    (directed_of_isDirected_le lev_mono)
  have h0 : 0 < w.im := hKH hw
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / w.im) ‖w‖)
  refine mem_iUnion.2 ⟨n, mem_lev.2 ⟨?_, by linarith [le_max_right (1 / w.im) ‖w‖]⟩⟩
  rw [div_lt_comm₀ (by positivity) h0]
  linarith [le_max_left (1 / w.im) ‖w‖]

/-! ### The two readings -/

variable {k θ : ℝ} {b : Steps} {z : ℂ} {F : WPField (sd k).r → PlaneRay} {W O : Window}

/-- The ray stopped at its exit from `W`, read from the field on `O`. -/
def rd (k θ : ℝ) (z : ℂ) (W O : Window) (g : Fld O) : Curve :=
  gr (sd k) (around W z) (around O z) (reduceField (sd k).r (moveField (around O z) z (θ * (sd k).σ) g))

theorem ae_rg_half (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, Rg (sd k) (around hWin z) (halfRay k θ b z h) :=
  N43_1Fin.ae_rg_one (h := id) (good hk) (half_fits hb) (version (θ := θ) hk hb hz).2

theorem half_code (hk : flowing k) (hF : ∃ F, PlaneVersion (sd k) F) (hb : b.valid) (hz : z ∈ points W)
    (hWc : IsConnected (points W)) (hOc : IsConnected (points O)) (hWO : insideCompactly W O) (hO : insideCompactly O hWin) :
    ∀ᵐ h ∂b.law, rd k θ z W O (restrictField O h) =
      (Ray.stop (around hWin z) (around W z) (halfRay k θ b z h)).exitPath (around W z) := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hWU : insideCompactly W hWin := ⟨hWO.1, hWO.2.trans (subset_closure.trans hO.2)⟩
  have hzU : z ∈ H := hWU.2 (subset_closure hz)
  have hs := N43_1Fin.sample_proper (h := id) hHt (version (θ := θ) hk hb hzU).2
  have hV := N30_2Around.properData_around (θ * (sd k).σ) hHG hHt hHc (N25_6Fin.mean_spec hb).1 hzU
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hV
  have hWe : exitWindow (around W z) (around hWin z) := exit_around hz hWc hWU
  have hOe : exitWindow (around O z) (around hWin z) := exit_around (hWO.2 (subset_closure hz)) hOc hO
  have hl := N25_1Fin.law_stop hE hs hWe
  have h4 := gr_exit (good hk) hF hV hWe hOe (inside_around hWO) (hE.pres _ hWe)
  rw [← hl.2] at h4
  filter_upwards [ae_of_ae_map hl.1 h4] with h hx
  unfold rd
  rw [← restrict_move (fun w hw => hO.2 (subset_closure hw))]
  exact hx

theorem plane_code (hk : flowing k) (hF : PlaneVersion (sd k) F) (hz : z ∈ points W) (hWO : insideCompactly W O) :
    ∀ᵐ g ∂plaw (sd k), rd k θ z W O (restrictField O g) = (ray F θ z g).exitPath (around W z) := by
  have h1 := ae_read (good hk) hF z (θ * (sd k).σ)
    (Q := fun x => gr (sd k) (around W z) (around O z) (x.2.part (around O z)) = x.1.exitPath (around W z))
    ((gr_ent (good hk) ⟨F, hF⟩ (zero_around hz) (inside_around hWO)).mono fun x hx => hx.1)
  filter_upwards [h1] with g hg
  rw [part_nf (N21_2.seed_r_pos (good hk))] at hg
  have h6 := restrict_move (U := ⊤) (O := O) le_top z (θ * (sd k).σ) g
  rw [N25_1Fin.around_top rfl] at h6
  unfold rd
  rw [← h6]
  exact hg

/-- Equal stopped paths are equal at each time. -/
theorem same_path {U : Window} {γ : Ray} {e : PlaneRay} (hr : Rg (sd k) (around U z) γ) (he : Nice e) (hz : z ∈ points W)
    (hW : insideCompactly W U) (h : (Ray.stop (around U z) (around W z) γ).exitPath (around W z) = e.exitPath (around W z)) :
    ∃ T ∈ Alive (around U z) γ, (∀ t < T, N43_1Fin.pos U z γ t ∈ points W) ∧ N43_1Fin.pos U z γ T ∉ points W ∧
      ∀ t ≤ T, N43_1Fin.pos U z γ t = pos e z t := by
  have h0 := zero_around hz
  have hWi := inside_around (z := z) hW
  obtain ⟨n, hn⟩ := N25_1Fin.exists_level hr.ex hWi
  have hn' := subset_closure.trans hn
  have ha := hr.adm n
  have hw := N28_2Fin.walks_of_rg hr
  rw [hr.stop_eq h0 hWi hn'] at h
  set T := (γ n).exitTime (around W z) with hTd
  have hT : T ≤ Ray.endTime (around U z) γ n := ha.le_exit h0 hn'
  have hl := ha.leaves_sub h0 hn'
  have e1 : ((γ n).exitRay (around W z)).exitTime (around W z) = T := ha.exitTime_restrict h0 hn'
  have e2 : ((γ n).exitRay (around W z)).exitPath (around W z) = (γ n).prefixTo T :=
    N22_1Fin.exitPath_congr (V := around W z) (a := (γ n).exitRay (around W z)) (b := γ n) (e1.trans rfl)
      (fun t ht => ((N22_1Fin.SamePast.absolute (γ n) T).η (mem_Iic.2 (e1 ▸ ht))).symm)
  rw [e2] at h
  have h3 := N31_2Fin.eq_of_exitPath (V := around W z) (ha.geometricTo_le hT) (he.full.can.2 _).1 h
  refine ⟨T, ⟨n, hT⟩, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · show posAt _ _ _ + z ∈ _
    rw [(hw.read (ht.le.trans hT)).2]; exact N25_1Fin.mem_around.1 (hl.2 t ht)
  · show posAt _ _ _ + z ∉ _
    rw [(hw.read hT).2]; exact fun h => hl.1 (N25_1Fin.mem_around.2 h)
  · show posAt _ _ _ + z = e.η t + z
    rw [(hw.read (ht.trans hT)).2, h3.2 t ht]

/-! ### The copy -/

/-- **The rays are plane rays up to each level.** -/
theorem copy_plane {ι : Type} [Countable ι] (hk : flowing k) (hF : PlaneVersion (sd k) F) (hb : b.valid) (z : ι → ℂ)
    (θ : ι → ℝ) (hz : ∀ i, z i ∈ H) {Q : Set PlaneField} (hQ : ∀ᵐ g ∂plaw (sd k), g ∈ Q) :
    ∀ᵐ h ∂b.law, ∀ n, ∃ g ∈ Q, (Gauge.turns (sd k).r).localize (lev (n + 1)) g = (Gauge.turns (sd k).r).localize (lev (n + 1)) h ∧
      ∀ i, z i ∈ points (lev n) → ∃ T ∈ Lv k (θ i) b (z i) h, (∀ t < T, Xr k (θ i) b (z i) h t ∈ points (lev n)) ∧
        Xr k (θ i) b (z i) h T ∉ points (lev n) ∧ ∀ t ≤ T, Xr k (θ i) b (z i) h t = ln F (θ i) (z i) g t := by
  refine ae_all_iff.2 fun n => ?_
  have hr := N21_2.seed_r_pos (good hk)
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  let G : Gauge := .turns (sd k).r
  have hGp : G.plane := hr
  set O := lev (n + 1)
  have hOn : (points O).Nonempty := (lev_conn (n + 1)).1
  let S : Set PlaneField := {g | g ∈ Q ∧ ∀ i, z i ∈ points (lev n) → Nice (ray F (θ i) (z i) g) ∧
    rd k (θ i) (z i) (lev n) O (restrictField O g) = (ray F (θ i) (z i) g).exitPath (around (lev n) (z i))}
  have hS : ∀ᵐ g ∂plaw (sd k), g ∈ S := by
    refine hQ.and (ae_all_iff.2 fun i => ?_)
    by_cases hi : z i ∈ points (lev n)
    · filter_upwards [ae_ray hk hF (θ i) (z i), plane_code (θ := θ i) hk hF hi (lev_step n)] with g a1 a2 _
      exact ⟨a1, a2⟩
    · exact ae_of_all _ fun _ h => absurd h hi
  have := isProb_plaw (good hk)
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have i2 : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have hlift : ∀ᵐ h ∂b.law, ∃ g ∈ S, G.localize O g = G.localize O h := by
    have hpin : Measurable (G.pin : Fld O → Fld O) := N25_2Pin.measurable_pin hOn hGp
    have hLp : Measurable (G.localize O : PlaneField → Fld O) := hpin.comp (N2_3R.measurable_restrictField le_top)
    have hLu : Measurable (G.localize O : HField → Fld O) :=
      hpin.comp (N2_3R.measurable_restrictField (subset_closure.trans (lev_in (n + 1)).2))
    have h5 : b.law.map (G.localize O) ≪ (plaw (sd k)).map (G.localize O) := by
      have h6 := (N25_2.clause_one hGp hHG (N25_6Fin.mean_spec hb).1 (lev_in (n + 1))).1
      have h7 : (plaw (sd k)).map (G.localize O) = G.planeLaw O := by
        unfold plaw
        rw [N28_3.plane_background_law (good hk), Measure.map_map hLp (N21_2.measurable_rep hr)]
        rfl
      rw [h7]; exact h6
    exact ae_of_ae_map hLu.aemeasurable (h5.ae_le (N31_1Fin.exists_loc_lift hLp hS))
  have hread : ∀ᵐ h ∂b.law, ∀ i, z i ∈ points (lev n) → Rg (sd k) (around hWin (z i)) (halfRay k (θ i) b (z i) h) ∧
      rd k (θ i) (z i) (lev n) O (restrictField O h) =
        (Ray.stop (around hWin (z i)) (around (lev n) (z i)) (halfRay k (θ i) b (z i) h)).exitPath (around (lev n) (z i)) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : z i ∈ points (lev n)
    · filter_upwards [ae_rg_half (θ := θ i) hk hb (hz i), half_code (θ := θ i) hk ⟨F, hF⟩ hb hi (lev_conn n) (lev_conn (n + 1))
        (lev_step n) (lev_in (n + 1))] with h a1 a2 _
      exact ⟨a1, a2⟩
    · exact ae_of_all _ fun _ h => absurd h hi
  filter_upwards [hlift, hread] with h ⟨g, ⟨hgQ, hg⟩, hgh⟩ h2
  refine ⟨g, hgQ, hgh, fun i hi => ?_⟩
  obtain ⟨a1, a2⟩ := hg i hi
  obtain ⟨a3, a4⟩ := h2 i hi
  refine same_path a3 a1 hi (lev_in n) ?_
  rw [← a4, ← a2]
  unfold rd
  congr 1
  have hv : ∀ w ∈ points (around O (z i)), w + z i ∈ points O := fun w hw => N25_1Fin.mem_around.1 hw
  change G.pin (restrictField O g) = G.pin (restrictField O h) at hgh
  rw [← N31_1Fin.reduce_pin hOn hr hv, ← N31_1Fin.reduce_pin hOn hr hv (T := restrictField O g), hgh]

end IGBlueprint.Lib.N43_2Fin
