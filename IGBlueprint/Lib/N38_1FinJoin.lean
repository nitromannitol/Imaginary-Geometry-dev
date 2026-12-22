import IGBlueprint.Lib.N38_1FinVis

/-!
# Node 38.1: visits of joined paths and of paths in a chart

`chartStep`: the counts of visits are the same in an injective chart. `vis_join`: the visits of a joined path are visits of
its two parts. `join_many`: the converse for a point away from the joint. `good_join`: the counts at the scale `ε` for a
joined path. `moves_join`: the movements of a joined path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N17_2Moves (Moves moves Moves_iff)
open IGBlueprint.Lib.N19_3Fin (pj_left pj_right fwd_left fwd_right pr_val)

attribute [local instance] sphMetric sph_secondCountable
attribute [-instance] curveTopology
attribute [local irreducible] sdist

variable {δ ε : ℝ} {k : ℕ} {z : Sph} {c p q : Curve}

local notation "cl" => closure (half : Set Sph)

/-! ### Charts -/

theorem exists_low (d : ℕ → ℝ) (k : ℕ) (h : ∀ i < k, 0 < d i) : ∃ δ > 0, ∀ i < k, δ ≤ d i := by
  induction k with
  | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨δ, h1, h2⟩ := ih fun i hi => h i (by omega)
    refine ⟨min δ (d k), lt_min h1 (h k (by omega)), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
    · exact (min_le_left _ _).trans (h2 i h3)
    · exact min_le_right _ _

/-- Many visits: ordered visits with other points in between. -/
theorem many_iff : Many c k z ↔ ∃ t : ℕ → unitInterval, Monotone t ∧ (∀ i, i < k → c.rep (t (2 * i)) = z) ∧
    ∀ i, i + 1 < k → c.rep (t (2 * i + 1)) ≠ z := by
  constructor
  · rintro ⟨δ, hδ, t, h1, h2, h3⟩
    refine ⟨t, h1, h2, fun i hi he => ?_⟩
    have := h3 i hi
    rw [he, sdist_self] at this
    linarith
  · rintro ⟨t, h1, h2, h3⟩
    obtain ⟨δ, h4, h5⟩ := exists_low (fun i => sdist z (c.rep (t (2 * i + 1)))) (k - 1) fun i hi =>
      sdist_pos (h3 i (by omega)).symm
    exact ⟨δ, h4, t, h1, h2, fun i hi => h5 i (by omega)⟩

theorem many_ofRaw (P : RawCurve) : Many (Curve.ofRaw P) k z ↔ ∃ δ > 0, vis P δ k z :=
  exists_congr fun _ => and_congr_right fun _ => vis_ofRaw P

/-- **The counts in a chart.** -/
theorem chartStep : ChartStep := by
  intro f c hf hi hc z hz k
  rw [N17_2Chart.map_eq N19_1Rep.ccl hc hf, many_ofRaw, many_iff]
  have hm : ∀ u, c.rep u ∈ cl := fun u => hc (N17_2Chart.rep_mem_trace c u)
  constructor
  · rintro ⟨δ, hδ, t, h1, h2, h3⟩
    refine ⟨t, h1, fun i hi' => hi (hm _) hz (h2 i hi'), fun i hi' he => ?_⟩
    have h4 := h3 i hi'
    rw [N17_2Chart.comp_apply, he, sdist_self] at h4
    linarith
  · rintro ⟨t, h1, h2, h3⟩
    obtain ⟨δ, h4, h5⟩ := exists_low (fun i => sdist (f z) (f (c.rep (t (2 * i + 1))))) (k - 1) fun i hi' =>
      sdist_pos fun he => h3 i (by omega) (hi hz (hm _) he).symm
    exact ⟨δ, h4, t, h1, fun i hi' => congrArg f (h2 i hi'), fun i hi' => h5 i (by omega)⟩

/-! ### Joins -/

theorem vis_trace (h : Vis c δ k z) (hk : 0 < k) : z ∈ c.trace := by
  obtain ⟨t, -, h2, -⟩ := h
  exact h2 0 hk ▸ N17_2Chart.rep_mem_trace c _

theorem vis_le {k' : ℕ} (h : k' ≤ k) (hv : Vis c δ k z) : Vis c δ k' z := by
  obtain ⟨t, h1, h2, h3⟩ := hv
  exact ⟨t, h1, fun i hi => h2 i (hi.trans_le h), fun i hi => h3 i (hi.trans_le h)⟩

/-- **The visits of a joined path.** -/
theorem vis_join (hab : p.finish = q.start) (h : Vis (p.join q) δ k z) :
    ∃ i j, i + j = k ∧ Vis p δ i z ∧ Vis q δ j z := by
  rw [WindSwap.join_eq hab, vis_ofRaw] at h
  obtain ⟨t, h1, h2, h3⟩ := h
  have hex : ∃ i, k ≤ i ∨ 1 / 2 < (t (2 * i) : ℝ) := ⟨k, Or.inl le_rfl⟩
  classical
  let i := Nat.find hex
  have i1 : k ≤ i ∨ 1 / 2 < (t (2 * i) : ℝ) := Nat.find_spec hex
  have i2 : ∀ l < i, l < k ∧ (t (2 * l) : ℝ) ≤ 1 / 2 := fun l hl => by
    have := Nat.find_min hex hl
    push Not at this
    exact this
  have i3 : i ≤ k := Nat.find_min' hex (Or.inl le_rfl)
  have mp : ∀ {x y : ℝ}, x ≤ y → N17_2Raw.pr x ≤ N17_2Raw.pr y := fun h => monotone_projIcc _ h
  refine ⟨i, k - i, by omega, ⟨fun n => N17_2Raw.pr (2 * t n), fun a b hab => mp ?_, fun l hl => ?_, fun l hl => ?_⟩,
    ⟨fun n => N17_2Raw.pr (2 * t (n + 2 * i) - 1), fun a b hab => mp ?_, fun l hl => ?_, fun l hl => ?_⟩⟩
  · have := Subtype.coe_le_coe.2 (h1 hab); linarith
  · obtain ⟨l1, l2⟩ := i2 l hl
    rw [← pj_left hab _ (u := t (2 * l)) (by
      rw [pr_val (by linarith [(t (2 * l)).2.1]) (by linarith)]; ring)]
    exact h2 l l1
  · obtain ⟨l1, l2⟩ := i2 (l + 1) hl
    have l3 := Subtype.coe_le_coe.2 (h1 (show 2 * l + 1 ≤ 2 * (l + 1) by omega))
    rw [← pj_left hab _ (u := t (2 * l + 1)) (by
      rw [pr_val (by linarith [(t (2 * l + 1)).2.1]) (by linarith)]; ring)]
    exact h3 l l1
  · have := Subtype.coe_le_coe.2 (h1 (Nat.add_le_add_right hab (2 * i))); linarith
  · have l1 : 1 / 2 < (t (2 * i) : ℝ) := i1.resolve_left (by omega)
    have l3 := Subtype.coe_le_coe.2 (h1 (show 2 * i ≤ 2 * l + 2 * i by omega))
    rw [← pj_right hab _ (u := t (2 * l + 2 * i)) (by
      rw [pr_val (by linarith) (by linarith [(t (2 * l + 2 * i)).2.2])]; ring)]
    rw [show 2 * l + 2 * i = 2 * (l + i) by ring]
    exact h2 _ (by omega)
  · have l1 : 1 / 2 < (t (2 * i) : ℝ) := i1.resolve_left (by omega)
    have l3 := Subtype.coe_le_coe.2 (h1 (show 2 * i ≤ 2 * l + 1 + 2 * i by omega))
    rw [← pj_right hab _ (u := t (2 * l + 1 + 2 * i)) (by
      rw [pr_val (by linarith) (by linarith [(t (2 * l + 1 + 2 * i)).2.2])]; ring)]
    rw [show 2 * l + 1 + 2 * i = 2 * (l + i) + 1 by ring]
    exact h3 _ (by omega)

/-- **A visit of the first part and visits of the second one.** -/
theorem join_many (hab : p.finish = q.start) (hz : z ≠ p.finish) (h1 : z ∈ p.trace) (h2 : Many q k z) :
    Many (p.join q) (k + 1) z := by
  obtain ⟨δ, hδ, t, t1, t2, t3⟩ := h2
  rw [N15_3G1Cut.trace_eq_range] at h1
  obtain ⟨s, hs⟩ := h1
  have hl : ∀ s : unitInterval, (s : ℝ) / 2 ∈ unitInterval := fun s => ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have hr : ∀ s : unitInterval, (1 + (s : ℝ)) / 2 ∈ unitInterval := fun s => ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  let T : ℕ → unitInterval := fun n => if n = 0 then ⟨_, hl s⟩ else if n = 1 then ⟨_, hl 1⟩ else ⟨_, hr (t (n - 2))⟩
  have T0 : T 0 = ⟨_, hl s⟩ := rfl
  have T1 : T 1 = ⟨_, hl 1⟩ := rfl
  have T2 : ∀ n, T (n + 2) = ⟨_, hr (t n)⟩ := fun n => rfl
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => by
    rcases n with _ | _ | n
    · show (s : ℝ) / 2 ≤ ((1 : unitInterval) : ℝ) / 2
      have := s.2.2
      rw [Set.Icc.coe_one]; linarith
    · show ((1 : unitInterval) : ℝ) / 2 ≤ (1 + (t 0 : ℝ)) / 2
      have := (t 0).2.1
      rw [Set.Icc.coe_one]; linarith
    · rw [T2, show n + 2 + 1 = n + 1 + 2 by ring, T2]
      show (1 + (t n : ℝ)) / 2 ≤ (1 + (t (n + 1) : ℝ)) / 2
      have := Subtype.coe_le_coe.2 (t1 n.le_succ)
      linarith
  refine ⟨min δ (sdist z p.finish), lt_min hδ (sdist_pos hz), ?_⟩
  rw [WindSwap.join_eq hab, vis_ofRaw]
  refine ⟨T, hmono, fun i hi => ?_, fun i hi => ?_⟩
  · rcases i with _ | i
    · exact (pj_left hab s rfl).trans hs
    · rw [show 2 * (i + 1) = 2 * i + 2 by ring, T2]
      exact (pj_right hab (t (2 * i)) rfl).trans (t2 i (by omega))
  · rcases i with _ | i
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      show sdist z _ = sdist z (WindSwap.pj hab (T 1))
      rw [T1, pj_left hab 1 rfl]
      exact congrArg _ (N1_2.run_eq_rep p 1)
    · rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, T2]
      refine (min_le_left _ _).trans ((t3 i (by omega)).trans (le_of_eq ?_))
      rw [pj_right hab (t (2 * i + 1)) rfl]

/-- **The counts at the scale `ε` for a joined path.** -/
theorem good_join (hab : p.finish = q.start) {B Bp Bq Z : Set Sph} (hp : Good ε Bp p) (hq : Good ε Bq q)
    (h1 : ∀ z ∈ p.trace, z ∈ q.trace → z ∈ Bp ∧ z ∈ Bq) (h2 : ∀ z ∈ B, z ∈ p.trace → z ∈ Bp)
    (h3 : ∀ z ∈ B, z ∈ q.trace → z ∈ Bq) (hZ : Z.Finite) (h4 : ∀ z ∈ B, z ∈ p.trace → z ∈ q.trace → z ∈ Z)
    (h5 : ∀ z ∈ Z, ¬ Vis p ε 2 z ∧ ¬ Vis q ε 2 z) (h6 : ∀ z ∈ Bp, z ∈ Bq → ¬ (Vis p ε 2 z ∧ Vis q ε 2 z)) :
    Good ε B (p.join q) := by
  refine ⟨fun z hz hv => ?_, ?_, fun z hv => ?_, ?_⟩
  · obtain ⟨i, j, hij, vi, vj⟩ := vis_join hab hv
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain rfl : j = 3 := by omega
      exact hq.edge z (h3 z hz (vis_trace vj (by omega))) vj
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain rfl : i = 3 := by omega
      exact hp.edge z (h2 z hz (vis_trace vi (by omega))) vi
    obtain ⟨n1, n2⟩ := h5 z (h4 z hz (vis_trace vi hi) (vis_trace vj hj))
    rcases (show 2 ≤ i ∨ 2 ≤ j by omega) with h | h
    · exact n1 (vis_le h vi)
    · exact n2 (vis_le h vj)
  · refine ((hp.edgeFin.union hq.edgeFin).union hZ).subset ?_
    rintro z ⟨hz, hv⟩
    obtain ⟨i, j, hij, vi, vj⟩ := vis_join hab hv
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain rfl : j = 2 := by omega
      exact Or.inl (Or.inr ⟨h3 z hz (vis_trace vj (by omega)), vj⟩)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain rfl : i = 2 := by omega
      exact Or.inl (Or.inl ⟨h2 z hz (vis_trace vi (by omega)), vi⟩)
    exact Or.inr (h4 z hz (vis_trace vi hi) (vis_trace vj hj))
  · obtain ⟨i, j, hij, vi, vj⟩ := vis_join hab hv
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain rfl : j = 4 := by omega
      exact hq.all z vj
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain rfl : i = 4 := by omega
      exact hp.all z vi
    obtain ⟨b1, b2⟩ := h1 z (vis_trace vi hi) (vis_trace vj hj)
    rcases (show 3 ≤ i ∨ 3 ≤ j ∨ (2 ≤ i ∧ 2 ≤ j) by omega) with h | h | ⟨h, h'⟩
    · exact hp.edge z b1 (vis_le h vi)
    · exact hq.edge z b2 (vis_le h vj)
    · exact h6 z b1 b2 ⟨vis_le h vi, vis_le h' vj⟩
  · refine ((hp.edgeFin.union hq.edgeFin).union (hp.allFin.union hq.allFin)).subset ?_
    intro z hv
    obtain ⟨i, j, hij, vi, vj⟩ := vis_join hab hv
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain rfl : j = 3 := by omega
      exact Or.inr (Or.inr vj)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain rfl : i = 3 := by omega
      exact Or.inr (Or.inl vi)
    obtain ⟨b1, b2⟩ := h1 z (vis_trace vi hi) (vis_trace vj hj)
    rcases (show 2 ≤ i ∨ 2 ≤ j by omega) with h | h
    · exact Or.inl (Or.inl ⟨b1, vis_le h vi⟩)
    · exact Or.inl (Or.inr ⟨b2, vis_le h vj⟩)

/-- **The movements of a joined path.** -/
theorem moves_join (hab : p.finish = q.start) {m : ℕ} (h0 : δ ≤ sdist p.start p.finish) (h1 : δ ≤ sdist q.start q.finish)
    (h : Moves p δ m ∨ Moves q δ m) : Moves (p.join q) δ (m + 1) := by
  have r : ∀ c : Curve, Moves c δ m → moves c.rep δ m := fun c hc => by
    rwa [← N17_2Chart.ofRaw_rep c, Moves_iff] at hc
  rw [WindSwap.join_eq hab, Moves_iff]
  have e0 : WindSwap.pj hab (N17_2Raw.pr 0) = p.start :=
    (pj_left hab 0 (by rw [pr_val le_rfl zero_le_one, Set.Icc.coe_zero]; norm_num)).trans (N1_2.run_eq_rep p 0).symm
  have e1 : WindSwap.pj hab (N17_2Raw.pr (1 / 2)) = p.finish :=
    (pj_left hab 1 (by rw [pr_val (by norm_num) (by norm_num), Set.Icc.coe_one])).trans (N1_2.run_eq_rep p 1).symm
  have e2 : WindSwap.pj hab (N17_2Raw.pr 1) = q.finish :=
    (pj_right hab 1 (by rw [pr_val zero_le_one le_rfl, Set.Icc.coe_one]; norm_num)).trans (N1_2.run_eq_rep q 1).symm
  rcases h with h | h
  · refine N17_2Raw.moves_succ_after (u := 0) (v := 1 / 2) (a := 1 / 2) (b := 1) le_rfl (by norm_num) le_rfl
      (by norm_num) le_rfl ?_ ?_
    · rw [e1, e2, hab]; exact h1
    · rw [fwd_left]; exact r p h
  · refine N17_2Raw.moves_succ_before (a := 0) (b := 1 / 2) (u := 1 / 2) (v := 1) le_rfl (by norm_num) le_rfl
      (by norm_num) le_rfl ?_ ?_
    · rw [e0, e1]; exact h0
    · rw [fwd_right]; exact r q h

end IGBlueprint.Lib.N38_1Fin
