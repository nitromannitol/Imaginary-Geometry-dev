import IGBlueprint.Lib.N32_2FinAsm
import IGBlueprint.Lib.N31_7FinWind

/-!
# Node 32.2: the topological properties of the contour

`loc`: near a point off the walk of two seeds the visits of the curve are all between the two seeds or all outside, according to
the winding of the walk. `fillStep`: the step `FillStep`; the curve is proper by the brackets of 32.1.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N31_2Fin (Nets)
open IGBlueprint.Lib.N31_7Fin (path_ends)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v a w : ℂ} {T : ℂ → ℝ} {η : ℝ → ℂ}

theorem trace_closed {c : Curve} : IsClosed c.finiteTrace := by
  have h1 : IsCompact c.trace := isCompact_Icc.image (N32_1Fin.continuous_run c)
  exact h1.isClosed.preimage OnePoint.continuous_coe

/-- The seeds of a walk are on it, and the walk is a closed curve in the plane. -/
theorem wlk_closed (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hu : u ∈ S) (hv : v ∈ S) (h : Lt e u v) :
    (wlk e e' u v).start = (wlk e e' u v).finish ∧ pole ∉ (wlk e e' u v).trace ∧ u ∈ (wlk e e' u v).finiteTrace ∧
      v ∈ (wlk e e' u v).finiteTrace := by
  obtain ⟨a, ha, h1, h2⟩ := betweenStep k e e' S W S Subset.rfl (dense_dy.mono hS) u hu v hv h
  obtain ⟨h3, h4, -⟩ := (windStep k e e' S W u hu v hv a ha h.1 h1.1 h2.1.symm).2
  obtain ⟨-, a0, a1, -, -⟩ := path_ends (W.ridge hu) (W.ridge hv) h.1 (W.neL u hu v hv h.1) (W.neL v hv u hu h.1.symm)
    (W.mL u hu v hv)
  obtain ⟨-, b0, b1, -, -⟩ := path_ends (W.sw.ridge hv) (W.sw.ridge hu) h.1.symm (W.neR v hv u hu h.1.symm)
    (W.neR u hu v hv h.1) (W.mR v hv u hu)
  have h5 : (wlk e e' u v).trace = ((cv e u).joinPath (cv e v)).trace ∪ ((cv e' v).joinPath (cv e' u)).trace :=
    N7_3Fin.trace_join (a1.trans b0.symm)
  refine ⟨h3, h4, ?_, ?_⟩
  · show pt u ∈ (wlk e e' u v).trace
    rw [h5]; exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, a0⟩
  · show pt v ∈ (wlk e e' u v).trace
    rw [h5]; exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, a1⟩

/-- Times of seeds in an open set of times. -/
theorem Thru.pick (hT : Thru S (Lt e) T η) {O : Set ℝ} (hO : IsOpen O) (h : O.Nonempty) : ∃ u ∈ S, T u ∈ O := by
  obtain ⟨_, ⟨u, hu, rfl⟩, h1⟩ := hT.dense.exists_mem_open hO h
  exact ⟨u, hu, h1⟩

/-- **The visits near a point off the walk.** -/
theorem loc (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hT : Thru S (Lt e) T η) (hu : u ∈ S) (hv : v ∈ S) (h : Lt e u v)
    (hw : w ∉ (wlk e e' u v).finiteTrace) : ∃ D, IsOpen D ∧ w ∈ D ∧ ∃ n : ℤ, (wlk e e' u v).winds w n ∧
      ∀ t, η t ∈ D → (t ∈ Icc (T u) (T v) ↔ n ≠ 0) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := wlk_closed W hS hu hv h
  obtain ⟨n, hn⟩ := N31_7Fin.winds_exists h1 h2 hw
  obtain ⟨ε, hε, hD⟩ := Metric.isOpen_iff.1 trace_closed.isOpen_compl w hw
  have hdis : Disjoint (ball w ε) (wlk e e' u v).finiteTrace := disjoint_left.2 hD
  -- the seeds of the disc
  have key : ∀ a ∈ S, a ∈ ball w ε → (T a ∈ Ioo (T u) (T v) ↔ n ≠ 0) := fun a ha haD => by
    have ua : u ≠ a := fun hh => disjoint_left.1 hdis haD (hh ▸ h3)
    have va : v ≠ a := fun hh => disjoint_left.1 hdis haD (hh ▸ h4)
    have h5 := (windStep k e e' S W u hu v hv a ha h.1 ua va).2
    have h6 := N31_7Fin.winds_const (convex_ball w ε).isPreconnected hdis (mem_ball_self hε) haD hn h5
    have h7 := antiStep k e e' S W v hv a ha va
    rw [mem_Ioo, ← hT.lt u hu a ha, ← hT.lt a ha v hv, h6]
    by_cases h8 : Lt e u a <;> by_cases h9 : Lt e v a
    · simp [h8, h9, h7.1 h9]
    · simp [h8, h9, not_not.1 fun hh => h9 (h7.2 hh)]
    · exact absurd (transStep k e e' S W u hu v hv a ha h h9) h8
    · simp [h8, h9]
  refine ⟨ball w ε, isOpen_ball, mem_ball_self hε, n, hn, fun t ht => ?_⟩
  have hO : IsOpen (η ⁻¹' ball w ε) := isOpen_ball.preimage hT.cont
  constructor
  · intro ht'
    have h5 : t ≠ T u := by
      rintro rfl
      rw [hT.val u hu] at ht
      exact disjoint_left.1 hdis ht h3
    have h6 : t ≠ T v := by
      rintro rfl
      rw [hT.val v hv] at ht
      exact disjoint_left.1 hdis ht h4
    obtain ⟨a, ha, h7, h8⟩ := hT.pick (hO.inter isOpen_Ioo) ⟨t, ht, lt_of_le_of_ne ht'.1 h5.symm, lt_of_le_of_ne ht'.2 h6⟩
    rw [mem_preimage, hT.val a ha] at h7
    exact (key a ha h7).1 h8
  · intro hn0
    by_contra hcon
    obtain ⟨a, ha, h7, h8⟩ := hT.pick (hO.inter isClosed_Icc.isOpen_compl) ⟨t, ht, hcon⟩
    rw [mem_preimage, hT.val a ha] at h7
    exact h8 (Ioo_subset_Icc_self ((key a ha h7).2 hn0))

/-- Two seeds around a time which are not around another one. -/
theorem around (hT : Thru S (Lt e) T η) {s t : ℝ} (hst : s ≠ t) :
    ∃ u ∈ S, ∃ v ∈ S, Lt e u v ∧ T u < t ∧ t < T v ∧ s ∉ Icc (T u) (T v) := by
  rcases lt_or_gt_of_ne hst with h | h
  · obtain ⟨u, hu, h1⟩ := hT.pick isOpen_Ioo (nonempty_Ioo.2 h)
    obtain ⟨v, hv, h2⟩ := hT.pick isOpen_Ioi ⟨t + 1, show t < t + 1 by linarith⟩
    exact ⟨u, hu, v, hv, (hT.lt u hu v hv).2 (h1.2.trans h2), h1.2, h2, fun h3 => absurd h3.1 (not_le.2 h1.1)⟩
  · obtain ⟨v, hv, h1⟩ := hT.pick isOpen_Ioo (nonempty_Ioo.2 h)
    obtain ⟨u, hu, h2⟩ := hT.pick isOpen_Iio ⟨t - 1, show t - 1 < t by linarith⟩
    exact ⟨u, hu, v, hv, (hT.lt u hu v hv).2 (lt_trans h2 h1.1), h2, h1.1, fun h3 => absurd h3.2 (not_le.2 h1.2)⟩

/-- The curve leaves every disc at both ends. -/
theorem leaves (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (nL : Nets (pth e)) (nR : Nets (pth e')) (hT : Thru S (Lt e) T η)
    (r : ℝ) : ∃ a b, ∀ t, t ∉ Icc a b → r ≤ ‖η t‖ := by
  obtain ⟨u, hu, w, hw, -, h1⟩ := bracketStep k e e' S W hS nL nR S Subset.rfl (dense_dy.mono hS) 0 (max r 1) (by positivity)
  refine ⟨T u, T w, fun t ht => ?_⟩
  by_contra hcon
  have h2 : t ∈ η ⁻¹' ball 0 (max r 1) ∩ (Icc (T u) (T w))ᶜ :=
    ⟨by rw [mem_preimage, mem_ball_zero_iff]; exact (not_le.1 hcon).trans_le (le_max_left _ _), ht⟩
  obtain ⟨a, ha, h3, h4⟩ := hT.pick ((isOpen_ball.preimage hT.cont).inter isClosed_Icc.isOpen_compl) ⟨t, h2⟩
  rw [mem_preimage, hT.val a ha] at h3
  obtain ⟨h5, h6⟩ := h1 a ha h3
  exact h4 ⟨((hT.lt u hu a ha).1 h5).le, ((hT.lt a ha w hw).1 h6).le⟩

theorem to_cobounded {l : Filter ℝ} (h : ∀ r : ℝ, ∀ᶠ t in l, r ≤ ‖η t‖) : Tendsto η l (Bornology.cobounded ℂ) := by
  have h1 : Tendsto (fun t => ‖η t‖) l atTop := tendsto_atTop.2 h
  exact tendsto_norm_atTop_iff_cobounded.1 h1

/-- **Step `FillStep`.** -/
theorem fillStep : FillStep := by
  intro k e e' S W hS nL nR T η hT
  have hlv := leaves W hS nL nR hT
  have hbot : Tendsto η atBot (Bornology.cobounded ℂ) := by
    refine to_cobounded fun r => ?_
    obtain ⟨a, b, h⟩ := hlv r
    filter_upwards [eventually_lt_atBot a] with t ht using h t fun h1 => absurd h1.1 (not_le.2 ht)
  have htop : Tendsto η atTop (Bornology.cobounded ℂ) := by
    refine to_cobounded fun r => ?_
    obtain ⟨a, b, h⟩ := hlv r
    filter_upwards [eventually_gt_atTop b] with t ht using h t fun h1 => absurd h1.2 (not_le.2 ht)
  have hsurj : Function.Surjective η := by
    have h1 : IsClosed (range η) := (closed_map hT.cont hbot htop).isClosed_range
    have h2 : S ⊆ range η := fun u hu => ⟨T u, hT.val u hu⟩
    have h3 : range η = univ := by
      rw [← h1.closure_eq]; exact ((dense_dy.mono hS).mono h2).closure_eq
    exact range_eq_univ.1 h3
  have hsolid : ∀ s t, s < t → (interior (η '' Icc s t)).Nonempty := fun s t hst => by
    obtain ⟨a, ha, h1⟩ := hT.pick isOpen_Ioo (nonempty_Ioo.2 hst)
    obtain ⟨u, hu, h2⟩ := hT.pick isOpen_Ioo (nonempty_Ioo.2 h1.1)
    obtain ⟨v, hv, h3⟩ := hT.pick isOpen_Ioo (nonempty_Ioo.2 h1.2)
    have h4 : Lt e u a := (hT.lt u hu a ha).2 h2.2
    have h5 : Lt e a v := (hT.lt a ha v hv).2 h3.1
    have h6 := transStep k e e' S W u hu a ha v hv h4 h5
    obtain ⟨D, hD, haD, n, -, h7⟩ := loc W hS hT hu hv h6
      (windStep k e e' S W u hu v hv a ha h6.1 h4.1 h5.1.symm).1
    have h8 := (h7 (T a) (by rw [hT.val a ha]; exact haD)).1 ⟨h2.2.le, h3.1.le⟩
    refine ⟨a, mem_interior.2 ⟨D, fun p hp => ?_, hD, haD⟩⟩
    obtain ⟨r, rfl⟩ := hsurj p
    have h9 := (h7 r hp).2 h8
    exact ⟨r, ⟨h2.1.le.trans h9.1, h9.2.trans h3.2.le⟩, rfl⟩
  refine ⟨hbot, htop, hsurj, fun u hu t ht => ?_, fun u hu v hv h => ?_, hsolid, fun s t hst he => ?_⟩
  · by_contra hcon
    obtain ⟨v, hv, w, hw, h1, h2, h3, h4⟩ := around hT (Ne.symm hcon)
    have hvu : v ≠ u := by rintro rfl; exact h4 ⟨le_rfl, (h2.trans h3).le⟩
    have hwu : w ≠ u := by rintro rfl; exact h4 ⟨(h2.trans h3).le, le_rfl⟩
    obtain ⟨D, -, huD, n, -, h5⟩ := loc W hS hT hv hw h1 (windStep k e e' S W v hv w hw u hu h1.1 hvu hwu).1
    exact h4 ((h5 _ (by rw [hT.val u hu]; exact huD)).2 ((h5 t (by rw [ht]; exact huD)).1 ⟨h2.le, h3.le⟩))
  · have hBc : IsClosed (η '' Icc (T u) (T v)) := (isCompact_Icc.image hT.cont).isClosed
    refine ⟨Subset.antisymm ?_ (closure_minimal interior_subset hBc), fun w hw => ?_, fun w hw => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      have h0 := (hT.lt u hu v hv).1 h
      refine mem_closure_iff.2 fun O hO htO => ?_
      obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (hO.preimage hT.cont) t htO
      have h2 : max (T u) (t - ε / 2) < min (T v) (t + ε / 2) :=
        max_lt (lt_min h0 (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
      obtain ⟨p, hp⟩ := hsolid _ _ h2
      refine ⟨p, ?_, interior_mono (image_mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))) hp⟩
      obtain ⟨r, hr, rfl⟩ := interior_subset hp
      refine h1 ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right _ _).trans hr.1, hr.2.trans (min_le_right _ _)]
    · by_contra hcon
      obtain ⟨D, hD, hwD, n, -, h1⟩ := loc W hS hT hu hv h hcon
      by_cases hn : n = 0
      · obtain ⟨p, hp, r, hr, rfl⟩ := mem_closure_iff.1 hw.1 D hD hwD
        exact (h1 r hp).1 hr hn
      · refine hw.2 (mem_interior.2 ⟨D, fun p hp => ?_, hD, hwD⟩)
        obtain ⟨r, rfl⟩ := hsurj p
        exact ⟨r, (h1 r hp).2 hn, rfl⟩
    · obtain ⟨D, hD, hwD, n, h0, h1⟩ := loc W hS hT hu hv h hw
      have h2 : (wlk e e' u v).winds w ((wlk e e' u v).indexAt w) := Classical.epsilon_spec (p := (wlk e e' u v).winds w) ⟨n, h0⟩
      have h3 := N32_1Fin.winds_unique h2 h0
      refine ⟨h2, ?_⟩
      rw [h3]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact (h1 t hwD).1 ht
      · intro hn
        obtain ⟨t, rfl⟩ := hsurj w
        exact ⟨t, (h1 t hwD).2 hn, rfl⟩
  · obtain ⟨u, hu, v, hv, h1, h2, h3, h4⟩ := around hT hst
    refine ⟨u, hu, v, hv, h1, ?_⟩
    by_contra hcon
    obtain ⟨D, -, hD, n, -, h5⟩ := loc W hS hT hu hv h1 hcon
    exact h4 ((h5 s hD).2 ((h5 t (he ▸ hD)).1 ⟨h2.le, h3.le⟩))

end IGBlueprint.Lib.N32_2Fin
