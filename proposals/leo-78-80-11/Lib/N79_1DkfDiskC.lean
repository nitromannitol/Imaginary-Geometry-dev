import IGBlueprint.Lib.N79_1DkfDiskB

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1DiskFollowed.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged (lines 1287 to 1937). -/

set_option autoImplicit false


section File_StaysMerged
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

namespace Piece

open IGBlueprint.Lib.N28_2Fin (Co Fol neg Fine LocArc)

/-- Almost surely every ray of an ordinary family in a window is fine: it walks consistently through the
exhausting windows of its window. -/
theorem ae_fine {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {k : ℝ} {z : ℕ → ℂ}
    {h : Ω → Fld U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily (.proper U 0) k P z (fun _ => 0) h γ) :
    ∀ᵐ x ∂P, ∀ i, Fine (around U (z i)) (γ x i) :=
  ae_all_iff.2 fun i => IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of
    IGBlueprint.Lib.N23_1Fin.n23_1 (IGBlueprint.Lib.N28_4Fin.good hf.1)
    (show (Seed.flow k 0 0).q < 4 from hf.1.2) hf.2.1 (hf.2.2.2.2.1 i)

/-- The data of a proper background which fits a seed: the window is Greenian, not the whole plane and
connected, and the mean is harmonic. -/
theorem proper_data {U : Window} {m : ℂ → ℝ} {p : Seed} (h : (Background.proper U m).fits p) :
    Greenian U ∧ U ≠ ⊤ ∧ Harmonic (points U) m ∧ IsConnected (points U) := by
  obtain ⟨hv, hc, -⟩ := h
  obtain ⟨h1, h2, h3, -⟩ := hv.resolve_right fun h => h.2.2
  exact ⟨h1, h2, h3, hc⟩

/-- Two paths which agree near a time have the same germ there. -/
theorem germ_eq {x x' : ℝ → ℂ} {s : ℝ} (h : ∀ᶠ r in 𝓝 s, x r = x' r) :
    IGBlueprint.Lib.N28_4Fin.Germ x x' s s := by
  obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨ε, hε, id, rfl, continuousOn_id, strictMono_id.strictMonoOn _, fun r hr => ?_⟩
  exact (h1 (by rwa [Real.closedBall_eq_Icc])).symm

/-- The level `n` of the disc of centre `c` and radius `r`: the concentric open disc of radius
`r - r/(n+2)`. -/
def lv (c : ℂ) (r : ℝ) (n : ℕ) : Window := win (Metric.ball c (r - r / ((n : ℝ) + 2)))

theorem points_lv (c : ℂ) (r : ℝ) (n : ℕ) :
    points (lv c r n) = Metric.ball c (r - r / ((n : ℝ) + 2)) :=
  Metric.isOpen_ball.interior_eq

/-- The radii of the levels are positive, smaller than the radius of the disc, and increasing. -/
theorem lv_rad {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < r - r / ((n : ℝ) + 2) ∧ r - r / ((n : ℝ) + 2) < r ∧
    r - r / ((n : ℝ) + 2) < r - r / (((n + 1 : ℕ) : ℝ) + 2) := by
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h3 : r / ((n : ℝ) + 2) < r := div_lt_self hr (by linarith [n.cast_nonneg (α := ℝ)])
  have h4 : 0 < r / ((n : ℝ) + 2) := div_pos hr h2
  have h5 : r / (((n + 1 : ℕ) : ℝ) + 2) < r / ((n : ℝ) + 2) :=
    div_lt_div_of_pos_left hr h2 (by push_cast; linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem lv_closure {r : ℝ} (c : ℂ) (n : ℕ) :
    closure (points (lv c r n)) ⊆ Metric.closedBall c (r - r / ((n : ℝ) + 2)) := by
  rw [points_lv]; exact Metric.closure_ball_subset_closedBall

/-- Each level lies compactly inside the next one. -/
theorem lv_step {r : ℝ} (hr : 0 < r) (c : ℂ) (n : ℕ) : insideCompactly (lv c r n) (lv c r (n + 1)) := by
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (lv_closure c n), ?_⟩
  rw [points_lv c r (n + 1)]
  exact (lv_closure c n).trans (Metric.closedBall_subset_ball (lv_rad hr n).2.2)

/-- Each level lies compactly inside the disc. -/
theorem lv_in {r : ℝ} (hr : 0 < r) (c : ℂ) (n : ℕ) : insideCompactly (lv c r n) (win (Metric.ball c r)) := by
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (lv_closure c n), ?_⟩
  show _ ⊆ interior (Metric.ball c r)
  rw [Metric.isOpen_ball.interior_eq]
  exact (lv_closure c n).trans (Metric.closedBall_subset_ball (lv_rad hr n).2.1)

/-- Each level is connected. -/
theorem lv_conn {r : ℝ} (hr : 0 < r) (c : ℂ) (n : ℕ) : IsConnected (points (lv c r n)) := by
  rw [points_lv]
  exact ⟨⟨c, Metric.mem_ball_self (lv_rad hr n).1⟩, (convex_ball _ _).isPreconnected⟩

/-- A compact subset of the disc lies in some level. -/
theorem lv_cover {r : ℝ} (hr : 0 < r) (c : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ points (win (Metric.ball c r))) : ∃ n, K ⊆ points (lv c r n) := by
  have hmono : Monotone fun n => points (lv c r n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (lv_step hr c n).2
  refine hK.elim_directed_cover (fun n => points (lv c r n)) (fun n => (lv c r n).isOpen) (fun w hw => ?_)
    (directed_of_isDirected_le hmono)
  have h1 : dist w c < r := by
    have := hKU hw
    change w ∈ interior (Metric.ball c r) at this
    rwa [Metric.isOpen_ball.interior_eq, Metric.mem_ball] at this
  have h2 : 0 < r - dist w c := sub_pos.2 h1
  obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist w c))
  refine mem_iUnion.2 ⟨n, ?_⟩
  show w ∈ points (lv c r n)
  rw [points_lv, Metric.mem_ball]
  have h3 : r / ((n : ℝ) + 2) < r - dist w c := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ h2] at hn
    nlinarith
  linarith

/-- A live time of a fine ray comes before every exit of the ray from all high enough levels of an
exhaustion of its window. -/
theorem before_exit' {U : Window} {L : ℕ → Window} (hLm : Monotone fun n => points (L n))
    (hLx : ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∃ n, K ⊆ points (L n))
    {γ : Ray} {z : ℂ} (hz : z ∈ points U) (hf : Fine (around U z) γ) {s : ℝ}
    (hs : s ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z) γ) : ∃ n₀, ∀ n ≥ n₀, z ∈ points (L n) ∧
      ∀ T, IGBlueprint.Lib.N43_1Fin.pos U z γ T ∉ points (L n) → s < T := by
  obtain ⟨n, hn⟩ := hs
  have h1 : IsCompact ((γ n).trace s) :=
    IGBlueprint.Lib.N25_1Fin.isCompact_trace' (hf.walks.continuous_η n) (hf.walks.geo n).1 s
  have h2 : (fun w => w + z) '' (γ n).trace s ⊆ points U := by
    rintro _ ⟨w, rfl | ⟨r, hr, rfl⟩, rfl⟩
    · simpa using hz
    · have hr' : r ≤ Ray.endTime (around U z) γ n := le_trans hr hn
      have h3 := (IGBlueprint.Lib.N28_2Fin.points_around' U z).1
        (hf.walks.pos_mem (show r ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z) γ from ⟨n, hr'⟩))
      rw [(hf.walks.read hr').2] at h3
      exact h3
  obtain ⟨n₀, h3⟩ := hLx _ (h1.image (continuous_id.add continuous_const)) h2
  refine ⟨n₀, fun m hm => ⟨hLm hm (h3 ⟨0, mem_insert _ _, zero_add z⟩), fun T hT => ?_⟩⟩
  by_contra hcon
  have hle : T ≤ s := not_lt.1 hcon
  refine hT (hLm hm (h3 ⟨(γ n).η T, mem_insert_of_mem _ ⟨T, hle, rfl⟩, ?_⟩))
  show (γ n).η T + z = IGBlueprint.Lib.N25_6Fin.posAt _ _ _ + z
  rw [(hf.walks.read (hle.trans hn)).2]

/-- For a ray of an ordinary family in a proper window, the plane reading of the field near a level
gives the ray stopped at its exit from the level. -/
theorem code_fam {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U W O : Window} {m : ℂ → ℝ} {k : ℝ}
    {z : ℕ → ℂ} {h : Ω → Fld U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily (.proper U m) k P z (fun _ => 0) h γ)
    (hF : ∃ F, PlaneVersion (IGBlueprint.Lib.N28_4Fin.sd k) F) (i : ℕ) (hz : z i ∈ points W)
    (hWc : IsConnected (points W)) (hOc : IsConnected (points O)) (hWO : insideCompactly W O)
    (hO : insideCompactly O U) :
    ∀ᵐ x ∂P, IGBlueprint.Lib.N43_2Fin.rd k 0 (z i) W O (restrictField O (h x)) =
      (Ray.stop (around U (z i)) (around W (z i)) (γ x i)).exitPath (around W (z i)) := by
  obtain ⟨hHG, hHt, hm, hHc⟩ := proper_data hf.2.1
  have hWU : insideCompactly W U := ⟨hWO.1, hWO.2.trans (subset_closure.trans hO.2)⟩
  have hzU : z i ∈ points U := hWU.2 (subset_closure hz)
  have hs := IGBlueprint.Lib.N43_1Fin.sample_proper (φ := 0) hHt (hf.2.2.2.2.1 i)
  have hV := IGBlueprint.Lib.N30_2Around.properData_around (0 * (IGBlueprint.Lib.N28_4Fin.sd k).σ)
    hHG hHt hHc hm hzU
  have hE := IGBlueprint.Lib.N25_1Fin.exitLaws_of IGBlueprint.Lib.N22_1Fin.n22_1_of
    (IGBlueprint.Lib.N28_4Fin.good hf.1) hV
  have hWe : exitWindow (around W (z i)) (around U (z i)) :=
    IGBlueprint.Lib.N43_1Fin.exit_around hz hWc hWU
  have hOe : exitWindow (around O (z i)) (around U (z i)) :=
    IGBlueprint.Lib.N43_1Fin.exit_around (hWO.2 (subset_closure hz)) hOc hO
  have hl := IGBlueprint.Lib.N25_1Fin.law_stop hE hs hWe
  have h4 := IGBlueprint.Lib.N43_1Fin.gr_exit (IGBlueprint.Lib.N28_4Fin.good hf.1) hF hV hWe hOe
    (IGBlueprint.Lib.N43_1Fin.inside_around hWO) (hE.pres _ hWe)
  rw [← hl.2] at h4
  filter_upwards [ae_of_ae_map hl.1 h4] with x hx
  unfold IGBlueprint.Lib.N43_2Fin.rd
  rw [← IGBlueprint.Lib.N43_1Fin.restrict_move (fun w hw => hO.2 (subset_closure hw))]
  exact hx

/-- **The rays of an ordinary family in a proper window are plane rays up to each level.** For each level
of an exhaustion there is a plane field with a given almost sure property whose rays from the seeds agree
with the rays of the family up to their exit from the level. -/
theorem copy_fam {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ} {k : ℝ}
    {z : ℕ → ℂ} {h : Ω → Fld U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily (.proper U m) k P z (fun _ => 0) h γ)
    {F : WPField (IGBlueprint.Lib.N28_4Fin.sd k).r → PlaneRay}
    (hF : PlaneVersion (IGBlueprint.Lib.N28_4Fin.sd k) F)
    {L : ℕ → Window} (hLs : ∀ n, insideCompactly (L n) (L (n + 1))) (hLi : ∀ n, insideCompactly (L n) U)
    (hLc : ∀ n, IsConnected (points (L n))) {Q : PlaneField → Prop}
    (hQ : ∀ᵐ g ∂IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k), Q g) :
    ∀ᵐ x ∂P, ∀ n, ∃ g, Q g ∧ ∀ i, z i ∈ points (L n) →
      ∃ T ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U (z i)) (γ x i),
        (∀ t < T, IGBlueprint.Lib.N43_1Fin.pos U (z i) (γ x i) t ∈ points (L n)) ∧
        IGBlueprint.Lib.N43_1Fin.pos U (z i) (γ x i) T ∉ points (L n) ∧
        ∀ t ≤ T, IGBlueprint.Lib.N43_1Fin.pos U (z i) (γ x i) t = IGBlueprint.Lib.N28_4Fin.ln F 0 (z i) g t := by
  obtain ⟨hHG, hHt, hm, -⟩ := proper_data hf.2.1
  have hk := hf.1
  have hlaw0 : (Background.proper U m).law = gffLaw U m := ite_eq_right hHt
  have hlaw := hf.2.2.2.1
  rw [hlaw0] at hlaw
  refine ae_all_iff.2 fun n => ?_
  have hr := IGBlueprint.Lib.N21_2.seed_r_pos (IGBlueprint.Lib.N28_4Fin.good hk)
  let G : Gauge := .turns (IGBlueprint.Lib.N28_4Fin.sd k).r
  have hGp : G.plane := hr
  set O := L (n + 1)
  have hOn : (points O).Nonempty := (hLc (n + 1)).1
  have hOU : insideCompactly O U := hLi (n + 1)
  let S : Set PlaneField := {g | Q g ∧ ∀ i, z i ∈ points (L n) →
    IGBlueprint.Lib.N28_4Fin.Nice (IGBlueprint.Lib.N28_4Fin.ray F 0 (z i) g) ∧
    IGBlueprint.Lib.N43_2Fin.rd k 0 (z i) (L n) O (restrictField O g) =
      (IGBlueprint.Lib.N28_4Fin.ray F 0 (z i) g).exitPath (around (L n) (z i))}
  have hS : ∀ᵐ g ∂IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k), g ∈ S := by
    refine hQ.and (ae_all_iff.2 fun i => ?_)
    by_cases hi : z i ∈ points (L n)
    · filter_upwards [IGBlueprint.Lib.N28_4Fin.ae_ray hk hF 0 (z i),
        IGBlueprint.Lib.N43_2Fin.plane_code (θ := 0) hk hF hi (hLs n)] with g a1 a2 _
      exact ⟨a1, a2⟩
    · exact ae_of_all _ fun _ h => absurd h hi
  have := IGBlueprint.Lib.N28_4Fin.isProb_plaw (IGBlueprint.Lib.N28_4Fin.good hk)
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have i2 : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have hlift : ∀ᵐ x ∂P, ∃ g ∈ S, G.localize O g = G.localize O (h x) := by
    have hpin : Measurable (G.pin : Fld O → Fld O) := IGBlueprint.Lib.N25_2Pin.measurable_pin hOn hGp
    have hLp : Measurable (G.localize O : PlaneField → Fld O) :=
      hpin.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField le_top)
    have hLu : Measurable (G.localize O : Fld U → Fld O) :=
      hpin.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField (subset_closure.trans hOU.2))
    have h5 : (gffLaw U m).map (G.localize O) ≪
        (IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k)).map (G.localize O) := by
      have h6 := (IGBlueprint.Lib.N25_2.clause_one hGp hHG hm hOU).1
      have h7 : (IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k)).map (G.localize O) =
          G.planeLaw O := by
        unfold IGBlueprint.Lib.N28_4Fin.plaw
        rw [IGBlueprint.Lib.N28_3.plane_background_law (IGBlueprint.Lib.N28_4Fin.good hk),
          Measure.map_map hLp (IGBlueprint.Lib.N21_2.measurable_rep hr)]
        rfl
      rw [h7]; exact h6
    have h8 : ∀ᵐ f ∂(P.map h), ∃ g ∈ S, G.localize O g = G.localize O f := by
      have e : P.map h = gffLaw U m := hlaw.2
      rw [e]
      exact ae_of_ae_map hLu.aemeasurable (h5.ae_le (IGBlueprint.Lib.N31_1Fin.exists_loc_lift hLp hS))
    exact ae_of_ae_map hlaw.1 h8
  have hread : ∀ᵐ x ∂P, ∀ i, z i ∈ points (L n) →
      IGBlueprint.Lib.N25_1Fin.Rg (IGBlueprint.Lib.N28_4Fin.sd k) (around U (z i)) (γ x i) ∧
      IGBlueprint.Lib.N43_2Fin.rd k 0 (z i) (L n) O (restrictField O (h x)) =
        (Ray.stop (around U (z i)) (around (L n) (z i)) (γ x i)).exitPath (around (L n) (z i)) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : z i ∈ points (L n)
    · filter_upwards [IGBlueprint.Lib.N43_1Fin.ae_rg_one (IGBlueprint.Lib.N28_4Fin.good hk) hf.2.1
          (hf.2.2.2.2.1 i),
        code_fam hf ⟨F, hF⟩ i hi (hLc n) (hLc (n + 1)) (hLs n) hOU] with x a1 a2 _
      exact ⟨a1, a2⟩
    · exact ae_of_all _ fun _ h => absurd h hi
  filter_upwards [hlift, hread] with x ⟨g, ⟨hgQ, hg⟩, hgh⟩ h2
  refine ⟨g, hgQ, fun i hi => ?_⟩
  obtain ⟨a1, a2⟩ := hg i hi
  obtain ⟨a3, a4⟩ := h2 i hi
  refine IGBlueprint.Lib.N43_2Fin.same_path a3 a1 hi (hLi n) ?_
  rw [← a4, ← a2]
  unfold IGBlueprint.Lib.N43_2Fin.rd
  congr 1
  have hv : ∀ w ∈ points (around O (z i)), w + z i ∈ points O := fun w hw =>
    IGBlueprint.Lib.N25_1Fin.mem_around.1 hw
  change G.pin (restrictField O g) = G.pin (restrictField O (h x)) at hgh
  rw [← IGBlueprint.Lib.N31_1Fin.reduce_pin hOn hr hv,
    ← IGBlueprint.Lib.N31_1Fin.reduce_pin hOn hr hv (T := restrictField O g), hgh]

/-- Almost surely, whenever two rays of an ordinary family in a disc meet and arrive at the meeting point
together, they also leave it together. -/
theorem ae_keep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {c : ℂ} {ε : ℚ} {k : ℝ} {z : ℕ → ℂ}
    {h : Ω → Fld (win (Metric.ball c ε))} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) k P z (fun _ => 0) h γ) :
    ∀ᵐ x ∂P, ∀ i j, ∀ s ∈ (famRay (win (Metric.ball c ε)) k z (γ x) i).I,
      ∀ t ∈ (famRay (win (Metric.ball c ε)) k z (γ x) j).I,
      (famRay (win (Metric.ball c ε)) k z (γ x) i).pos s = (famRay (win (Metric.ball c ε)) k z (γ x) j).pos t →
      Co (neg (famRay (win (Metric.ball c ε)) k z (γ x) i).pos)
        (neg (famRay (win (Metric.ball c ε)) k z (γ x) j).pos) (-s) (-t) →
      Co (famRay (win (Metric.ball c ε)) k z (γ x) i).pos (famRay (win (Metric.ball c ε)) k z (γ x) j).pos s t := by
  have hr : (0 : ℝ) < ε :=
    Metric.nonempty_ball.1 ⟨_, interior_subset (s := Metric.ball c (ε : ℝ)) (hf.2.2.2.2.1 0).1⟩
  have hG3 := IGBlueprint.Lib.N28_4Fin.graph28_3 IGBlueprint.Lib.N29_12Fin.frozen27_5
    IGBlueprint.Lib.N28_2Proof.n28_2 hf.1
  obtain ⟨F, hF⟩ := hG3.2.1
  -- in the plane, two rays of the same angle which arrive together at a common point leave it together
  have h0 : ∀ᵐ g ∂IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k), ∀ i j : ℕ, ∀ s t : ℝ,
      IGBlueprint.Lib.N28_4Fin.ln F 0 (z i) g s = IGBlueprint.Lib.N28_4Fin.ln F 0 (z j) g t →
      Co (neg (IGBlueprint.Lib.N28_4Fin.ln F 0 (z i) g)) (neg (IGBlueprint.Lib.N28_4Fin.ln F 0 (z j) g))
        (-s) (-t) →
      Co (IGBlueprint.Lib.N28_4Fin.ln F 0 (z i) g) (IGBlueprint.Lib.N28_4Fin.ln F 0 (z j) g) s t := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    exact (IGBlueprint.Lib.N28_4Fin.ae_contact IGBlueprint.Lib.N29_12Fin.frozen27_5
      IGBlueprint.Lib.N28_2Proof.n28_2 hf.1 hG3.1 hF 0 (z i) (z j)).mono
        fun g h s t hst => (h s t hst).1.keep
  -- the rays of the family are plane rays up to each level of the disc
  have h1 := copy_fam hf hF (lv_step hr c) (lv_in hr c) (lv_conn hr c) h0
  have hm : Monotone fun n => points (lv c ε n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (lv_step hr c n).2
  filter_upwards [h1, ae_fine hf] with x h2 h3 i j s hs t ht hst hc
  obtain ⟨n₁, hn₁⟩ := before_exit' hm (fun K hK hKU => lv_cover hr c hK hKU) (hf.2.2.2.2.1 i).1 (h3 i) hs
  obtain ⟨n₂, hn₂⟩ := before_exit' hm (fun K hK hKU => lv_cover hr c hK hKU) (hf.2.2.2.2.1 j).1 (h3 j) ht
  obtain ⟨g, hg, h5⟩ := h2 (max n₁ n₂)
  obtain ⟨w1, a1⟩ := hn₁ _ (le_max_left _ _)
  obtain ⟨z1, a2⟩ := hn₂ _ (le_max_right _ _)
  obtain ⟨T, -, -, b2, b3⟩ := h5 i w1
  obtain ⟨T', -, -, c2, c3⟩ := h5 j z1
  have d1 := a1 T b2
  have d2 := a2 T' c2
  -- near the given times each ray of the family is the corresponding plane ray
  have q1 : ∀ᶠ r in 𝓝 s, (famRay (win (Metric.ball c ε)) k z (γ x) i).pos r =
      IGBlueprint.Lib.N28_4Fin.ln F 0 (z i) g r := by
    filter_upwards [(IGBlueprint.Lib.N28_2Fin.isOpen_alive (h3 i).walks).mem_nhds hs, gt_mem_nhds d1]
      with r e1 e2
    exact (IGBlueprint.Lib.N43_1Fin.ray_pos_eq (k := k) (θ := 0) (h3 i) e1).trans (b3 r e2.le)
  have q2 : ∀ᶠ r in 𝓝 t, (famRay (win (Metric.ball c ε)) k z (γ x) j).pos r =
      IGBlueprint.Lib.N28_4Fin.ln F 0 (z j) g r := by
    filter_upwards [(IGBlueprint.Lib.N28_2Fin.isOpen_alive (h3 j).walks).mem_nhds ht, gt_mem_nhds d2]
      with r e1 e2
    exact (IGBlueprint.Lib.N43_1Fin.ray_pos_eq (k := k) (θ := 0) (h3 j) e1).trans (c3 r e2.le)
  have g1 := germ_eq q1
  have g2 := germ_eq q2
  have e1 := q1.self_of_nhds
  have e2 := q2.self_of_nhds
  exact (g1.co.trans (hg i j s t (e1.symm.trans (hst.trans e2))
    ((g1.co_neg.symm.trans hc).trans g2.co_neg))).trans g2.co.symm

/-- If a curve inside the window is followed by a fine ray on every initial stretch, then the following
times stay bounded and their supremum is still a live time of the ray. -/
theorem stay_fol {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ : ℝ} {j : ℤ}
    (h : Fine (around U z) γ) {x : ℝ → ℂ} {s e : ℝ} {σ : ℝ → ℝ} (hse : s < e)
    (ht : ∀ r ∈ Ico s e, Fol x (Passage.fromRay U z γ p θ j).pos s r σ)
    (hσ : σ s ∈ (Passage.fromRay U z γ p θ j).I) (hc : ContinuousOn x (Icc s e))
    (hU : x '' Icc s e ⊆ points U) :
    BddAbove (σ '' Ico s e) ∧ sSup (σ '' Ico s e) ∈ (Passage.fromRay U z γ p θ j).I := by
  set c := Passage.fromRay U z γ p θ j with hcd
  set V := around U z with hV
  have hs : s ∈ Ico s e := ⟨le_rfl, hse⟩
  by_contra hcon
  -- otherwise the followed times pass every exit time of the ray
  have key : ∀ n, ∃ r ∈ Ico s e, Ray.endTime V γ n < σ r := by
    by_contra! h1
    obtain ⟨n, h2⟩ := h1
    have h3 : ∀ y ∈ σ '' Ico s e, y ≤ Ray.endTime V γ n := by
      rintro _ ⟨r, hr, rfl⟩; exact h2 r hr
    exact hcon ⟨⟨_, h3⟩, n, csSup_le ⟨_, mem_image_of_mem _ hs⟩ h3⟩
  -- the curve lies in one of the exhausting windows
  have hK : IsCompact ((fun w => w - z) '' (x '' Icc s e)) :=
    (isCompact_Icc.image_of_continuousOn hc).image (by fun_prop)
  have hKV : (fun w => w - z) '' (x '' Icc s e) ⊆ ⋃ n, points (exhauster V n) := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : w - z ∈ points V := (IGBlueprint.Lib.N28_2Fin.points_around' U z).2 (by simpa using hU hw)
    obtain ⟨n, hn⟩ : ∃ n, w - z ∈ points (exhauster V n) := by
      by_contra! h2
      rw [← h.cover] at h1
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact h2 i hi
    exact mem_iUnion.2 ⟨n, hn⟩
  have hmono : Monotone fun n => points (exhauster V n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (h.walks.nestedCl n)
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _ (fun n => (exhauster V n).isOpen) hKV
    (directed_of_isDirected_le hmono)
  obtain ⟨m, hm⟩ := hσ
  set N := max n m with hN
  have hmN : Ray.endTime V γ m ≤ Ray.endTime V γ N := (h.walks.past (le_max_right n m)).1
  obtain ⟨r, hr, hr'⟩ := key N
  obtain ⟨q, hq, hqe⟩ := intermediate_value_Icc hr.1 (ht r hr).cont
    (⟨hm.trans hmN, hr'.le⟩ : Ray.endTime V γ N ∈ Icc (σ s) (σ r))
  -- at the exit time the ray would be inside the window it leaves
  have h1 : c.pos (σ q) = x q := (ht r hr).pos q hq
  rw [hqe, hcd, h.pos_eq (IGBlueprint.Lib.N25_6Fin.endTime_alive N), (h.walks.read le_rfl).2] at h1
  have h2 : (γ N).η (Ray.endTime V γ N) ∈ points (exhauster V N) := by
    refine hmono (le_max_left n m) (hn ⟨x q, ⟨q, ⟨hq.1, hq.2.trans hr.2.le⟩, rfl⟩, ?_⟩)
    show x q - z = _
    rw [← h1]; ring
  exact (h.walks.cons N).1.1 h2

/-- Matched stretches which start together agree wherever the second curve is simple near the matched
times. -/
theorem fol_eqOn' {x y : ℝ → ℂ} {s u : ℝ} {σ τ : ℝ → ℝ} (h : Fol x y s u σ) (h' : Fol x y s u τ)
    (hy : ∀ r ∈ Icc s u, LocArc y (σ r)) (h0 : σ s = τ s) : EqOn σ τ (Icc s u) := by
  have hcl : IsClosed ({r | σ r = τ r} ∩ Icc s u) := by
    have := (h.cont.sub h'.cont).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Pi.sub_apply, sub_eq_zero]
    tauto
  refine fun r hr => (hcl.Icc_subset_of_forall_mem_nhdsWithin h0 ?_) hr
  rintro r ⟨hr, hsr⟩
  obtain ⟨N, hN, hi⟩ := IGBlueprint.Lib.N28_4Fin.inj_nhds (hy r ⟨hsr.1, hsr.2.le⟩)
  have hr' : r ∈ Icc s u := ⟨hsr.1, hsr.2.le⟩
  have hle : 𝓝[>] r ≤ 𝓝[Icc s u] r := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hsr.2]
    exact nhdsWithin_mono _ fun q hq => ⟨hsr.1.trans hq.1.le, hq.2⟩
  have e1 := ((h.cont r hr').mono_left hle).eventually_mem hN
  have hr2 : σ r = τ r := hr
  have e2 := ((h'.cont r hr').mono_left hle).eventually_mem (show N ∈ 𝓝 (τ r) from hr2 ▸ hN)
  filter_upwards [e1, e2, Ioc_mem_nhdsGT hsr.2] with q q1 q2 q3
  have hq : q ∈ Icc s u := ⟨hsr.1.trans q3.1.le, q3.2⟩
  exact hi q1 q2 ((h.pos q hq).trans (h'.pos q hq).symm)

/-- Matched stretches on every initial piece of `[s, U)` have a matched limit on `[s, U]`, provided the
first curve is continuous on `[s, U]`, the matched times are bounded, and the second curve is continuous at
their supremum. -/
theorem fol_limit' {x y : ℝ → ℂ} {s U : ℝ} {σ : ℝ → ℝ} (hsU : s < U)
    (h : ∀ q ∈ Ico s U, Fol x y s q σ) (hxc : ContinuousOn x (Icc s U))
    (hbd : BddAbove (σ '' Ico s U)) (hyc : ContinuousAt y (sSup (σ '' Ico s U))) :
    Fol x y s U (Function.update σ U (sSup (σ '' Ico s U))) := by
  have hmono : StrictMonoOn σ (Ico s U) := fun p hp q hq hpq =>
    (h q hq).mono ⟨hp.1, hpq.le⟩ ⟨hq.1, le_rfl⟩ hpq
  have hpos : ∀ q ∈ Ico s U, y (σ q) = x q := fun q hq => (h q hq).pos q ⟨hq.1, le_rfl⟩
  set T := sSup (σ '' Ico s U)
  have hIo : Ico s U ∈ 𝓝[<] U := Ico_mem_nhdsLT hsU
  have hT : Tendsto σ (𝓝[<] U) (𝓝 T) := by
    have hne : (σ '' Ico s U).Nonempty := ⟨_, s, ⟨le_rfl, hsU⟩, rfl⟩
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup hne ha
      filter_upwards [Ico_mem_nhdsLT hq.2] with r hr
      exact haq.trans_le (hmono.monotoneOn hq ⟨hq.1.trans hr.1, hr.2⟩ hr.1)
    · filter_upwards [hIo] with r hr
      exact (le_csSup hbd ⟨r, hr, rfl⟩).trans_lt ha
  have hlt : ∀ q ∈ Ico s U, σ q < T := fun q hq => by
    obtain ⟨r, hqr, hrU⟩ := exists_between hq.2
    exact (hmono hq ⟨hq.1.trans hqr.le, hrU⟩ hqr).trans_le (le_csSup hbd ⟨r, ⟨hq.1.trans hqr.le, hrU⟩, rfl⟩)
  have hyT : y T = x U := by
    have h1 : Tendsto (fun q => y (σ q)) (𝓝[<] U) (𝓝 (y T)) := hyc.tendsto.comp hT
    have h2 : Tendsto x (𝓝[<] U) (𝓝 (x U)) := (hxc U ⟨hsU.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset hIo Ico_subset_Icc_self))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hIo] with q hq using (hpos q hq).symm
  have hne : ∀ q ∈ Ico s U, Function.update σ U T q = σ q := fun q hq =>
    Function.update_of_ne hq.2.ne _ _
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · have h1 : ContinuousWithinAt σ (Icc s U) q := by
        obtain ⟨r, hqr, hrU⟩ := exists_between hlt'
        refine ((h r ⟨hq.1.trans hqr.le, hrU⟩).cont q ⟨hq.1, hqr.le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqr)]
          with p hp hpr using ⟨hp.1, hpr.le⟩
      refine h1.congr_of_eventuallyEq ?_ (Function.update_of_ne hlt'.ne _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt')] with p hp
      exact Function.update_of_ne (ne_of_lt hp) _ _
    · have h1 : ContinuousWithinAt (Function.update σ q T) (Iio q) q := by
        rw [continuousWithinAt_update_same]
        exact hT.mono_left (nhdsWithin_mono _ sdiff_subset)
      have h2 : ContinuousWithinAt (Function.update σ q T) (Iic q) q :=
        continuousWithinAt_Iio_iff_Iic.1 h1
      exact h2.mono fun p hp => hp.2
  · intro p hp q hq hpq
    have hpU : p ∈ Ico s U := ⟨hp.1, hpq.trans_le hq.2⟩
    rw [hne p hpU]
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hne q ⟨hq.1, hlt'⟩]; exact hmono hpU ⟨hq.1, hlt'⟩ hpq
    · rw [Function.update_self]; exact hlt p hpU
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hne q ⟨hq.1, hlt'⟩]; exact hpos q ⟨hq.1, hlt'⟩
    · rw [Function.update_self]; exact hyT

/-- Two paths, the second of which leaves every common point together with the first whenever they
arrived there together: a matched stretch from `(s, t)` extends up to any later time `v'` of the first
path, as long as the second path stays alive along every matched stretch. -/
theorem continue_gen {a b : Passage} (pa : IGBlueprint.Lib.N28_2Fin.IsPath a)
    (pb : IGBlueprint.Lib.N28_2Fin.IsPath b)
    (hkeep : ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → Co (neg a.pos) (neg b.pos) (-s) (-t) →
      Co a.pos b.pos s t)
    {s t v' : ℝ} (hs : s ∈ a.I) (ht : t ∈ b.I) (hv' : v' ∈ a.I)
    (stay : ∀ e σ, s < e → e ≤ v' → (∀ r ∈ Ico s e, Fol a.pos b.pos s r σ) → σ s ∈ b.I →
      BddAbove (σ '' Ico s e) ∧ sSup (σ '' Ico s e) ∈ b.I)
    {u₀ : ℝ} (hu₀ : s < u₀) (hu₀v : u₀ ≤ v') {σ₀ : ℝ → ℝ} (hσ₀ : σ₀ s = t) (hσ₀I : σ₀ u₀ ∈ b.I)
    (hf₀ : Fol a.pos b.pos s u₀ σ₀) :
    ∃ σ, σ s = t ∧ σ v' ∈ b.I ∧ Fol a.pos b.pos s v' σ := by
  classical
  -- the times up to which a matched stretch from `(s, t)` exists
  let S := {u | s < u ∧ u ≤ v' ∧ ∃ σ : ℝ → ℝ, σ s = t ∧ σ u ∈ b.I ∧ Fol a.pos b.pos s u σ}
  have hSB : BddAbove S := ⟨v', by rintro u ⟨-, hu, -⟩; exact hu⟩
  have hS0 : u₀ ∈ S := ⟨hu₀, hu₀v, σ₀, hσ₀, hσ₀I, hf₀⟩
  set U := sSup S with hUdef
  have hUs : s < U := lt_of_lt_of_le hu₀ (le_csSup hSB hS0)
  have hUv : U ≤ v' := csSup_le ⟨_, hS0⟩ (by rintro u ⟨-, hu, -⟩; exact hu)
  have hUa : U ∈ a.I := pa.ord.out hs hv' ⟨hUs.le, hUv⟩
  have hex : ∀ q ∈ Ico s U, ∃ u ∈ S, q < u := fun q hq => exists_lt_of_lt_csSup ⟨_, hS0⟩ hq.2
  have inB : ∀ u σ, σ s = t → σ u ∈ b.I → Fol a.pos b.pos s u σ → ∀ r ∈ Icc s u, σ r ∈ b.I :=
    fun u σ h0 hu hf r hr => pb.ord.out (by rw [h0]; exact ht) hu (hf.maps hr)
  have hsig : ∀ q : ℝ, ∃ σ : ℝ → ℝ, q ∈ Ico s U → σ s = t ∧ σ q ∈ b.I ∧ Fol a.pos b.pos s q σ :=
    fun q => by
      by_cases hq : q ∈ Ico s U
      · obtain ⟨u, ⟨-, -, σ, h0, hu, hf⟩, hqu⟩ := hex q hq
        exact ⟨σ, fun _ => ⟨h0, inB u σ h0 hu hf q ⟨hq.1, hqu.le⟩, hf.mono' le_rfl hqu.le⟩⟩
      · exact ⟨id, fun h => absurd h hq⟩
  choose G hG using hsig
  -- the matched stretches agree, so they combine into one
  let R : ℝ → ℝ := fun q => G q q
  have hR : ∀ q ∈ Ico s U, EqOn R (G q) (Icc s q) := fun q hq p hp => by
    have hp' : p ∈ Ico s U := ⟨hp.1, hp.2.trans_lt hq.2⟩
    refine fol_eqOn' (hG p hp').2.2 ((hG q hq).2.2.mono' le_rfl hp.2) (fun r hr => ?_)
      ((hG p hp').1.trans (hG q hq).1.symm) ⟨hp.1, le_rfl⟩
    exact IGBlueprint.Lib.N28_2Fin.locArc_of
      (pb.arc _ (inB p (G p) (hG p hp').1 (hG p hp').2.1 (hG p hp').2.2 r hr))
  have hRF : ∀ q ∈ Ico s U, Fol a.pos b.pos s q R := fun q hq =>
    ⟨(hG q hq).2.2.cont.congr (hR q hq), (hG q hq).2.2.mono.congr (hR q hq).symm, fun r hr => by
      rw [hR q hq hr]; exact (hG q hq).2.2.pos r hr⟩
  have hRs : R s = t := (hG s ⟨le_rfl, hUs⟩).1
  -- the limit of the matched stretches
  have hst := stay U R hUs hUv hRF (by rw [hRs]; exact ht)
  have hT : sSup (R '' Ico s U) ∈ b.I := hst.2
  have hρ := fol_limit' hUs hRF (pa.contIcc hs hUa) hst.1
    (IGBlueprint.Lib.N28_2Fin.locArc_of (pb.arc _ hT)).contAt
  set T := sSup (R '' Ico s U) with hTdef
  set ρ := Function.update R U T with hρdef
  have hρU : ρ U = T := Function.update_self _ _ _
  have hρs : ρ s = t := by
    rw [hρdef, Function.update_of_ne hUs.ne]
    exact hRs
  rcases hUv.lt_or_eq with hlt | heq
  · -- before `v'` the two paths leave the common point together, so the stretch goes on
    exfalso
    have hpos : a.pos U = b.pos T := by rw [← hρU]; exact (hρ.pos U ⟨hUs.le, le_rfl⟩).symm
    have hin : Co (neg a.pos) (neg b.pos) (-U) (-T) :=
      ⟨-s, by simpa using hUs, _, by simp [hρU], IGBlueprint.Lib.N28_4Fin.fol_neg hρ⟩
    obtain ⟨u₁, hu₁, τ, hτ, hfτ⟩ := hkeep U hUa T hT hpos hin
    obtain ⟨dT, hdT, hTI, -⟩ := pb.arc T hT
    obtain ⟨u₂, hu₂, hu₂e, hτ₂⟩ := hfτ.short hu₁ (lt_min hdT (sub_pos.2 hlt))
    have hfτ' := hfτ.mono' le_rfl hu₂.2
    have hg := IGBlueprint.Lib.N28_4Fin.Fol.glue hρ hfτ' hUs.le hu₂.1.le (hρU.trans hτ.symm)
    have hlt2 : τ U < τ u₂ := hfτ'.mono ⟨le_rfl, hu₂.1.le⟩ ⟨hu₂.1.le, le_rfl⟩ hu₂.1
    have hm := min_le_left dT (v' - U)
    have hm2 := min_le_right dT (v' - U)
    have hτ₂I : τ u₂ ∈ b.I := hTI ⟨by linarith, by linarith⟩
    have hmem : u₂ ∈ S := ⟨hUs.trans hu₂.1, by linarith, _,
      by simp only [ite_eq_left hUs.le]; exact hρs,
      by simp only [ite_eq_right (not_le.2 hu₂.1)]; exact hτ₂I, hg⟩
    exact absurd (le_csSup hSB hmem) (not_le.2 hu₂.1)
  · refine ⟨ρ, hρs, ?_, ?_⟩
    · rw [← heq, hρU]; exact hT
    · rw [← heq]; exact hρ

/-- Two fine rays in one window which arrive together at every common point also leave it together; then a
common stretch of the two rays continues as long as the first ray lives. -/
theorem continue_of_keep {V : Window} {k : ℝ} {z : ℕ → ℂ} {g : ℕ → Ray} {i j : ℕ}
    (hi : Fine (around V (z i)) (g i)) (hj : Fine (around V (z j)) (g j))
    (hkeep : ∀ s ∈ (famRay V k z g i).I, ∀ t ∈ (famRay V k z g j).I,
      (famRay V k z g i).pos s = (famRay V k z g j).pos t →
      Co (neg (famRay V k z g i).pos) (neg (famRay V k z g j).pos) (-s) (-t) →
      Co (famRay V k z g i).pos (famRay V k z g j).pos s t)
    {s v t w : ℝ} (hsv : s < v) (hv : v ∈ (famRay V k z g i).I) (htw : t < w) (hw : w ∈ (famRay V k z g j).I)
    (hpc : (famRay V k z g i).piece s v = (famRay V k z g j).piece t w)
    {v' : ℝ} (hv' : v' ∈ (famRay V k z g i).I) (hvv : v ≤ v') :
    ∃ w' ∈ (famRay V k z g j).I, t < w' ∧ (famRay V k z g i).piece s v' = (famRay V k z g j).piece t w' := by
  have pa : IGBlueprint.Lib.N28_2Fin.IsPath (famRay V k z g i) :=
    hi.isPath (p := .flow k 0 0) (θ := 0) (j := 0)
  have pb : IGBlueprint.Lib.N28_2Fin.IsPath (famRay V k z g j) :=
    hj.isPath (p := .flow k 0 0) (θ := 0) (j := 0)
  have hs : s ∈ (famRay V k z g i).I :=
    IGBlueprint.Lib.N28_2Fin.low_alive (V := around V (z i)) (γ := g i) hv hsv.le
  have ht : t ∈ (famRay V k z g j).I :=
    IGBlueprint.Lib.N28_2Fin.low_alive (V := around V (z j)) (γ := g j) hw htw.le
  have ca := pa.contIcc hs hv
  have cb := pb.contIcc ht hw
  have harc : IGBlueprint.Lib.N28_2Fin.arc (famRay V k z g i).pos s v =
      IGBlueprint.Lib.N28_2Fin.arc (famRay V k z g j).pos t w := hpc
  -- the common piece starts as a matched stretch
  have h0 := IGBlueprint.Lib.N28_2Fin.arc_start hsv.le htw.le ca cb harc
  obtain ⟨u₀, hu₀, σ₀, hσ₀, hσ₀w, hf₀⟩ := IGBlueprint.Lib.N28_2Fin.fol_of_arc
    (IGBlueprint.Lib.N28_2Fin.locArc_of (pa.arc s hs)) (IGBlueprint.Lib.N28_2Fin.locArc_of (pb.arc t ht))
    h0 hsv htw ca cb harc
  have hσ₀le : σ₀ s ≤ σ₀ u₀ := hf₀.mono.monotoneOn ⟨le_rfl, hu₀.1.le⟩ ⟨hu₀.1.le, le_rfl⟩ hu₀.1.le
  have hσ₀I : σ₀ u₀ ∈ (famRay V k z g j).I := pb.ord.out ht hw ⟨by rw [← hσ₀]; exact hσ₀le, hσ₀w⟩
  -- the second ray stays alive along every matched stretch inside the window
  have stay : ∀ e σ, s < e → e ≤ v' →
      (∀ r ∈ Ico s e, Fol (famRay V k z g i).pos (famRay V k z g j).pos s r σ) →
      σ s ∈ (famRay V k z g j).I →
      BddAbove (σ '' Ico s e) ∧ sSup (σ '' Ico s e) ∈ (famRay V k z g j).I := by
    intro e σ hse hev hF hσs
    refine stay_fol (p := .flow k 0 0) (θ := 0) (j := 0) hj hse hF hσs
      (pa.contIcc hs (pa.ord.out hs hv' ⟨hse.le, hev⟩)) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hrI : r ∈ (famRay V k z g i).I := pa.ord.out hs hv' ⟨hr.1, hr.2.trans hev⟩
    have e1 := hi.pos_eq (p := .flow k 0 0) (θ := 0) (j := 0) hrI
    change (Passage.fromRay V (z i) (g i) (.flow k 0 0) 0 0).pos r ∈ points V
    rw [e1]
    exact (IGBlueprint.Lib.N28_2Fin.points_around' V (z i)).1 (hi.walks.pos_mem hrI)
  obtain ⟨σ, hσs, hσI, hF⟩ :=
    continue_gen pa pb hkeep hs ht hv' stay hu₀.1 (hu₀.2.trans hvv) hσ₀ hσ₀I hf₀
  have hsv' : s < v' := hsv.trans_le hvv
  have hlt : σ s < σ v' := hF.mono ⟨le_rfl, hsv'.le⟩ ⟨hsv'.le, le_rfl⟩ hsv'
  refine ⟨σ v', hσI, by rw [← hσs]; exact hlt, ?_⟩
  have e := IGBlueprint.Lib.N28_2Fin.arc_of_fol hsv' (pa.contIcc hs hv')
    (pb.contIcc (by rw [hσs]; exact ht) hσI) hF
  rw [hσs] at e
  exact e

end Piece

/-! The piece (ig-general, 23 December 2026). Not a word of the statement changes. Further hypotheses of the theorem are
allowed only as named pieces with a supplier. -/

theorem staysMerged (p : PairParameters) (hp : p.good) : StaysMerged p := by
  intro Ω _ P c ε z h γ hf
  filter_upwards [Piece.ae_fine hf, Piece.ae_keep hf] with x h1 h2
  intro i j s v t w a b hsv hv htw hw hag v' hv' hvv
  exact Piece.continue_of_keep (h1 i) (h1 j) (h2 i j) hsv hv htw hw hag.1 hv' hvv

end IGBlueprint.QLines
end
end File_StaysMerged

section File_Suppliers

/-! The proved parts under the merging of the rays of the zero boundary field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines





theorem familyExists : FamilyExists := by
  intro k hk V hV hVt hVc z hz φ
  obtain ⟨Λ, hfam, -⟩ := IGBlueprint.Lib.N27_5Fin.exists_family hk hV hVt hVc z hz φ
  have : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  exact ⟨Fld V × (ℕ → IGBlueprint.Lib.N28_2Fin.RayStd), inferInstance, inferInstance, Λ, Prod.fst,
    fun e i => IGBlueprint.Lib.N28_2Fin.decR (e.2 i), measurable_fst, hfam⟩

/-- the short helpers of node 27.3 -/
theorem shortHelpersAll (k : ℝ) (hk : flowing k) : ShortHelpers k :=
  IGBlueprint.Lib.N27_5Closed.shortHelpers hk

/-- every ray of every family is fine -/
theorem family_fine (p : PairParameters) (hp : p.good) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (V : Window)
    (z : ℕ → ℂ) (h : Ω → Fld V) (γ : Ω → ℕ → Ray)
    (hf : OrdinaryFamily (.proper V 0) p.q P z (fun _ => 0) h γ) :
    ∀ᵐ x ∂P, ∀ i, IGBlueprint.Lib.N28_2Fin.Fine (around V (z i)) (γ x i) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  exact ae_all_iff.2 fun i => IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of
    IGBlueprint.Lib.N23_1Fin.n23_1 (IGBlueprint.Lib.N26_1Fin.flow_good p.q hk)
    (show (Seed.flow p.q 0 0).q < 4 from hk.2) hf.2.1 (hf.2.2.2.2.1 i)

theorem freshDense (p : PairParameters) (hp : p.good) : FreshDense p := by
  intro Ω _ P c ε z h γ hf
  filter_upwards [family_fine p hp P _ z h γ hf] with x hx i x' y hxy hy
  obtain ⟨r, u, h1, h2, h3, hfr⟩ := (hx i).exists_fresh (p := .flow p.q 0 0) (θ := 0) (j := 0) hy hxy
  exact ⟨r, u, h1.le, h2, h3.le, hfr⟩

theorem rayBasics (p : PairParameters) (hp : p.good) : RayBasics p := by
  intro Ω _ P c ε z h γ hf
  filter_upwards [family_fine p hp P _ z h γ hf] with x hx i
  set V := win (Metric.ball c (ε : ℝ)) with hV
  have hF := hx i
  have hpath : IGBlueprint.Lib.N28_2Fin.IsPath (famRay V p.q z (γ x) i) := hF.isPath
  refine ⟨hpath.cont, ?_⟩
  have hlive : ∀ t ≤ Ray.endTime (around V (z i)) (γ x i) 0,
      (famRay V p.q z (γ x) i).pos t = (γ x i 0).η t + z i := by
    intro t ht
    have e1 : (famRay V p.q z (γ x) i).pos t = IGBlueprint.Lib.N25_6Fin.posAt (around V (z i)) (γ x i) t + z i :=
      hF.pos_eq (p := .flow p.q 0 0) (θ := 0) (j := 0) ⟨0, ht⟩
    rw [e1, (hF.walks.read ht).2]
  have h1 : Tendsto (fun s => (γ x i 0).η s + z i) atBot (𝓝 (z i)) := by
    simpa using (hF.walks.geo 0).1.add_const (z i)
  refine h1.congr' ?_
  filter_upwards [Iic_mem_atBot (Ray.endTime (around V (z i)) (γ x i) 0)] with t ht
  exact (hlive t ht).symm

end IGBlueprint.QLines
end


end File_Suppliers
