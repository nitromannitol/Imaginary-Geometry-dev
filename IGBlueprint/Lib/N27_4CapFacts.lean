import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4PocketCut

/-!
# What the observed side conditions say about a cap (node 27.4)

`CapSide` is stated with the measurable inverse `localRec_invExt` of the cap chart. Here it is turned
into facts about boundary points: the landing point is the value at `0`, the receiver after the
matching time and the incoming curve before the landing are read in the closed cap, and the incoming
curve at time zero avoids the closed observation disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.N27_4CapBoundary

/-- The cap sits in the sector between the later receiver and the incoming curve.
1. Just after the matching time the receiver is read on the boundary of the cap, and its reading
   tends to `0`. So the cap is not in the region cut off by the landing, and `0` is the landing point.
2. The incoming curve is read on the boundary of the cap at times arbitrarily close to landing. So the
   cap lies on the incoming side of the receiver.
3. The initial incoming point lies outside the closed disk.
The value `0` is the fallback of `localRec_invExt`, so a nonzero reading means a boundary point. -/
def CapSide {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) : Prop :=
  (∀ m : ℕ, ∃ n : ℕ, ∀ u : ℚ, localRec_sRec Ψ j w < (u : ℝ) →
    (u : ℝ) < localRec_sRec Ψ j w + 1 / ((n : ℝ) + 1) →
      localRec_invExt Ψ j w (value ((Ψ w).1.run u)) ≠ 0 ∧
        ‖localRec_invExt Ψ j w (value ((Ψ w).1.run u))‖ < 1 / ((m : ℝ) + 1)) ∧
  (∀ n : ℕ, ∃ u : ℚ, localRec_tRec Ψ j w - 1 / ((n : ℝ) + 1) < (u : ℝ) ∧
    (u : ℝ) < localRec_tRec Ψ j w ∧ localRec_invExt Ψ j w (value ((Ψ w).2.run u)) ≠ 0) ∧
  (j.D.rad : ℝ) < dist (value ((Ψ w).2.run 0)) j.D.center

section

variable {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
  {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}

theorem localRec_Fext_eq_extH : localRec_Fext Ψ j w = extH (localRec_F Ψ j w) := by
  funext z
  unfold localRec_Fext extH
  by_cases hz : z ∈ H
  · rw [if_pos hz]
  · rw [if_neg hz]

theorem closedHalf_subset_closure {s : ℝ} (hs : 0 < s) : closedHalf s ⊆ closure (halfDisk s) :=
  N6_3Nest.cdisk_sub_closure hs

theorem closure_halfDisk_eq {s : ℝ} (hs : 0 < s) : closure (halfDisk s) = closedHalf s :=
  Subset.antisymm (N27_4CapBoundary.closure_halfDisk_subset s) (closedHalf_subset_closure hs)

/-- The sequence that defines `localRec_invExt`. -/
def invSeq (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (y : ℂ)
    (m : ℕ) : ℂ :=
  open Classical in
  if hx : ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧
      ‖localRec_F Ψ j w (denseHPt idx) - y‖ < 1 / ((m : ℝ) + 1)
  then denseHPt (Nat.find hx) else 0

theorem localRec_invExt_eq_limUnder (y : ℂ) :
    localRec_invExt Ψ j w y = limUnder atTop (invSeq Ψ j w y) := by
  unfold localRec_invExt
  first
    | done
    | rfl

theorem invSeq_spec {y : ℂ} {m : ℕ} (hx : ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧
      ‖localRec_F Ψ j w (denseHPt idx) - y‖ < 1 / ((m : ℝ) + 1)) :
    invSeq Ψ j w y m ∈ halfDisk 2 ∧ dist (localRec_F Ψ j w (invSeq Ψ j w y m)) y < 1 / ((m : ℝ) + 1) := by
  classical
  unfold invSeq
  rw [dif_pos hx, dist_eq_norm]
  convert Nat.find_spec hx

/-- A nonzero reading belongs to a point of the closed cap. -/
theorem mem_closure_of_invExt_ne {y : ℂ} (h : localRec_invExt Ψ j w y ≠ 0) :
    y ∈ closure (localRec_F Ψ j w '' halfDisk 2) := by
  have hall : ∀ m : ℕ, ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧
      ‖localRec_F Ψ j w (denseHPt idx) - y‖ < 1 / ((m : ℝ) + 1) := by
    by_contra hn
    push_neg at hn
    obtain ⟨m₀, hm₀⟩ := hn
    refine h ?_
    rw [localRec_invExt_eq_limUnder]
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hnx : ¬ ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧
        ‖localRec_F Ψ j w (denseHPt idx) - y‖ < 1 / ((m : ℝ) + 1) := by
      rintro ⟨idx, h1, h2⟩
      refine absurd (h2.trans_le ?_) (not_lt.2 (hm₀ idx h1))
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    unfold invSeq
    rw [dif_neg hnx]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hs := invSeq_spec (hall m)
  exact ⟨_, ⟨_, hs.1, rfl⟩, by rw [dist_comm]; exact hs.2.trans hm⟩

variable (hc : ContinuousOn (localRec_Fext Ψ j w) (closedHalf 2))
  (hi : InjOn (localRec_Fext Ψ j w) (closedHalf 2))
include hc hi

theorem invExt_Fext {z : ℂ} (hz : z ∈ closedHalf 2) :
    localRec_invExt Ψ j w (localRec_Fext Ψ j w z) = z := by
  have hsub : halfDisk 2 ⊆ closedHalf 2 := fun u hu => ⟨le_of_lt hu.1, (mem_ball_zero_iff.1 hu.2).le⟩
  have hF : ∀ u ∈ halfDisk 2, localRec_Fext Ψ j w u = localRec_F Ψ j w u := fun u hu => if_pos hu.1
  have hall : ∀ m : ℕ, ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧
      ‖localRec_F Ψ j w (denseHPt idx) - localRec_Fext Ψ j w z‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    have hzc := closedHalf_subset_closure two_pos hz
    haveI : (𝓝[halfDisk 2] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
    have h1 : ∀ᶠ u in 𝓝[halfDisk 2] z,
        dist (localRec_Fext Ψ j w u) (localRec_Fext Ψ j w z) < 1 / ((m : ℝ) + 1) :=
      ((hc z hz).mono_left (nhdsWithin_mono _ hsub)).eventually (ball_mem_nhds _ (by positivity))
    have hop : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
    obtain ⟨u, hu, hu2⟩ := (h1.and self_mem_nhdsWithin).exists
    have h2 : {v | dist (localRec_Fext Ψ j w v) (localRec_Fext Ψ j w z) < 1 / ((m : ℝ) + 1)} ∩
        halfDisk 2 ∈ 𝓝 u := by
      refine inter_mem ?_ (hop.mem_nhds hu2)
      exact ((hc.mono hsub).continuousAt (hop.mem_nhds hu2)).tendsto (isOpen_ball.mem_nhds hu)
    obtain ⟨ε, hε, hsubε⟩ := Metric.mem_nhds_iff.1 h2
    obtain ⟨idx, hidx⟩ := dense_range_denseHPt u hu2.1 ε hε
    have h3 := hsubε (mem_ball.2 (by rw [dist_eq_norm]; exact hidx))
    refine ⟨idx, h3.2, ?_⟩
    rw [← hF _ h3.2, ← dist_eq_norm]
    exact h3.1
  rw [localRec_invExt_eq_limUnder]
  refine Tendsto.limUnder_eq ?_
  have hlim : Tendsto (fun m => localRec_Fext Ψ j w (invSeq Ψ j w (localRec_Fext Ψ j w z) m)) atTop
      (𝓝 (localRec_Fext Ψ j w z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    have hs := invSeq_spec (hall m)
    rw [hF _ hs.1]
    exact hs.2.le
  obtain ⟨q, hq, hqz, ht⟩ := tendsto_of_comp (isCompact_closedHalf 2) hc hi
    (Eventually.of_forall fun m => hsub (invSeq_spec (hall m)).1) hlim
  rwa [hi hq hz hqz] at ht

theorem exists_of_invExt_ne {y : ℂ} (h : localRec_invExt Ψ j w y ≠ 0) :
    localRec_invExt Ψ j w y ∈ closedHalf 2 ∧
      localRec_Fext Ψ j w (localRec_invExt Ψ j w y) = y := by
  have hcl : IsClosed (localRec_Fext Ψ j w '' closedHalf 2) :=
    ((isCompact_closedHalf 2).image_of_continuousOn hc).isClosed
  have hsub : localRec_F Ψ j w '' halfDisk 2 ⊆ localRec_Fext Ψ j w '' closedHalf 2 := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, ⟨le_of_lt hu.1, (mem_ball_zero_iff.1 hu.2).le⟩, if_pos hu.1⟩
  obtain ⟨z, hz, rfl⟩ := closure_minimal hsub hcl (mem_closure_of_invExt_ne h)
  rw [invExt_Fext hc hi hz]
  exact ⟨hz, rfl⟩

/-- The value of the cap at `0` is the matching point: points of the half disk near `0` are sent near
the receiver at the matching time. -/
theorem exists_tip (hside : CapSide Ψ j w)
    (ha : ContinuousAt (fun u => value ((Ψ w).1.run u)) (localRec_sRec Ψ j w)) :
    ∃ y : ℕ → ℂ, (∀ n, y n ∈ halfDisk 4) ∧ Tendsto y atTop (𝓝 0) ∧
      Tendsto (fun n => localRec_F Ψ j w (y n)) atTop
        (𝓝 (value ((Ψ w).1.run (localRec_sRec Ψ j w)))) := by
  have hsub : halfDisk 2 ⊆ closedHalf 2 := fun u hu => ⟨le_of_lt hu.1, (mem_ball_zero_iff.1 hu.2).le⟩
  have key : ∀ m : ℕ, ∃ y ∈ halfDisk 4, dist y 0 < 2 * (1 / ((m : ℝ) + 1)) ∧
      dist (localRec_F Ψ j w y) (value ((Ψ w).1.run (localRec_sRec Ψ j w))) <
        2 * (1 / ((m : ℝ) + 1)) := by
    intro m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨n, hn⟩ := hside.1 m
    obtain ⟨δ, hδ, hδa⟩ := Metric.continuousAt_iff.1 ha _ hm
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show localRec_sRec Ψ j w <
      localRec_sRec Ψ j w + min δ (1 / ((n : ℝ) + 1)) from
        lt_add_of_pos_right _ (lt_min hδ (by positivity)))
    obtain ⟨h1, h2⟩ := hn u hu1 (hu2.trans_le (by gcongr; exact min_le_right _ _))
    obtain ⟨hz, hzF⟩ := exists_of_invExt_ne hc hi h1
    have hda : dist (value ((Ψ w).1.run u)) (value ((Ψ w).1.run (localRec_sRec Ψ j w))) <
        1 / ((m : ℝ) + 1) := by
      refine hδa ?_
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hu1)]
      linarith [min_le_left δ (1 / ((n : ℝ) + 1))]
    set z := localRec_invExt Ψ j w (value ((Ψ w).1.run u)) with hzdef
    haveI : (𝓝[halfDisk 2] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (closedHalf_subset_closure two_pos hz)
    have e1 : ∀ᶠ y in 𝓝[halfDisk 2] z,
        dist (localRec_Fext Ψ j w y) (localRec_Fext Ψ j w z) < 1 / ((m : ℝ) + 1) :=
      ((hc z hz).mono_left (nhdsWithin_mono _ hsub)).eventually (ball_mem_nhds _ hm)
    have e2 : ∀ᶠ y in 𝓝[halfDisk 2] z, dist y z < 1 / ((m : ℝ) + 1) :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hm)
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    refine ⟨y, ⟨hy3.1, ball_subset_ball (by norm_num) hy3.2⟩, ?_, ?_⟩
    · have := dist_triangle y z 0
      rw [dist_zero_right z] at this
      linarith
    · have hyF : localRec_Fext Ψ j w y = localRec_F Ψ j w y := if_pos hy3.1
      rw [hyF, hzF] at hy1
      linarith [dist_triangle (localRec_F Ψ j w y) (value ((Ψ w).1.run u))
        (value ((Ψ w).1.run (localRec_sRec Ψ j w)))]
  choose y hy h1 h2 using key
  have h0 : Tendsto (fun m : ℕ => 2 * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact ⟨y, hy, tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (h1 m).le) h0),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => (h2 m).le) h0)⟩

end

section

variable {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
  {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}

theorem closure_two_subset_four :
    closure (localRec_F Ψ j w '' halfDisk 2) ⊆ closure (localRec_F Ψ j w '' halfDisk 4) :=
  closure_mono (image_mono fun _ hz => ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩)

/-- The receiver is read in the closed cap at times just after the matching time. -/
theorem CapSide.exists_receiver (hside : CapSide Ψ j w) {u₁ : ℝ} (hu₁ : localRec_sRec Ψ j w < u₁) :
    ∃ u ∈ Ioo (localRec_sRec Ψ j w) u₁,
      value ((Ψ w).1.run u) ∈ closure (localRec_F Ψ j w '' halfDisk 4) := by
  obtain ⟨n, hn⟩ := hside.1 0
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show localRec_sRec Ψ j w <
    min u₁ (localRec_sRec Ψ j w + 1 / ((n : ℝ) + 1)) from
      lt_min hu₁ (lt_add_of_pos_right _ (by positivity)))
  exact ⟨u, ⟨hu1, hu2.trans_le (min_le_left _ _)⟩, closure_two_subset_four
    (mem_closure_of_invExt_ne (hn u hu1 (hu2.trans_le (min_le_right _ _))).1)⟩

/-- The incoming curve is read in the closed cap at times arbitrarily close to the landing. -/
theorem CapSide.frequently_incoming (hside : CapSide Ψ j w) :
    ∃ᶠ u in 𝓝[<] (localRec_tRec Ψ j w),
      value ((Ψ w).2.run u) ∈ closure (localRec_F Ψ j w '' halfDisk 4) := by
  intro hev
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (show l < localRec_tRec Ψ j w from hl))
  obtain ⟨u, hu1, hu2, hu3⟩ := hside.2.1 n
  exact hsub ⟨by linarith, hu2⟩ (closure_two_subset_four (mem_closure_of_invExt_ne hu3))

/-- Pick the held cut in this initial interval. The last free cursor can be much later. -/
theorem CapSide.initial_gap (hside : CapSide Ψ j w)
    (hb : ContinuousOn (fun u => value ((Ψ w).2.run u)) (Ico 0 1)) :
    ∃ δ : ℝ, δ ∈ Ioo 0 (j.q_inc : ℝ) ∧
      ∀ u ∈ Icc (0 : ℝ) δ, value ((Ψ w).2.run u) ∉ closedBall j.D.center (j.D.rad : ℝ) := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hev : ∀ᶠ u in 𝓝[Ico (0 : ℝ) 1] 0,
      (j.D.rad : ℝ) < dist (value ((Ψ w).2.run u)) j.D.center :=
    ((hb 0 h0).tendsto.dist tendsto_const_nhds).eventually (Ioi_mem_nhds hside.2.2)
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hε j.hq_inc.1)
  refine ⟨δ, ⟨hδ, hδ'.trans_le (min_le_right _ _)⟩, ?_⟩
  intro u hu
  have hball : u ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hu.2.trans_lt (hδ'.trans_le (min_le_left _ _))
  exact fun hx => (not_lt_of_ge (mem_closedBall.1 hx)) (he
    ⟨hball, hu.1, hu.2.trans_lt ((hδ'.trans_le (min_le_right _ _)).trans j.hq_inc.2)⟩)

end

end IGBlueprint.Lib.N27_4
