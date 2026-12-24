import IGBlueprint.Lib.N10_9FinMod
import IGBlueprint.Lib.N17_2Window

/-! # Node 11.4, `CoverStep`: compact families of simple curves, and a finite mesh

`few`: the curves of a compact family go at most `M` times from one closed set to another one, for one `M`. `off_diag`: a closed set of pairs off the diagonal has a
positive distance from it. `mesh`: then finitely many pairs of disjoint closed sets separate all sets whose pairs lie in it. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqj
open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local notation "I" => unitInterval

theorem off_diag {Q : Set (Sph × Sph)} (hQ : IsClosed Q) (h : ∀ p ∈ Q, p.1 ≠ p.2) : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Q, δ ≤ dist p.1 p.2 := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => absurd hp (notMem_empty p)⟩
  · obtain ⟨q, hq, hm⟩ := hQ.isCompact.exists_isMinOn hne (continuous_dist (α := Sph)).continuousOn
    exact ⟨dist q.1 q.2, dist_pos.2 (h q hq), fun p hp => hm hp⟩

/-- **Boundedly many passages** between two disjoint closed sets, for the curves of a compact family. -/
theorem few {K : Set Curve} (hK : compactCurves K) (hs : ∀ c ∈ K, c.Simple) {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    ∃ M : ℕ, ∀ c ∈ K, ∀ (J : Finset ℕ) (s : ℕ → ℝ), (∀ j ∈ J, s j ∈ I ∧ c.run (s j) ∈ B) →
      (∀ j ∈ J, ∀ j' ∈ J, j < j' → ∃ w ∈ uIcc (s j) (s j'), c.run w ∈ A) → J.card ≤ M := by
  obtain ⟨δ, hδ, hAB⟩ := off_diag (hA.prod hB) fun p hp e => disjoint_left.1 hd hp.1 (by rw [e]; exact hp.2)
  by_contra hcon
  push Not at hcon
  choose f hf J s h1 h2 h3 using hcon
  obtain ⟨c, hc, u, hu, hl⟩ := N10_9Fin.compact_lim hK hf
  have hne : c.start ≠ c.finish := fun h => zero_ne_one (hs c hc (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  obtain ⟨η, hη, h4⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous c.rep.continuous) (δ / 3) (by linarith)
  obtain ⟨n, hn, hn1⟩ := ((hl.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 3))).and
    (hu.tendsto_atTop.eventually_ge_atTop (⌊1 / η⌋₊ + 1))).exists
  obtain ⟨φ, hφ, h5⟩ := N10_9Fin.transfer (b := f (u n)) (c := c) hne hn
  set k := u n with hk
  let x : ℕ → I := fun j => if h : s k j ∈ I then ⟨s k j, h⟩ else 0
  have hx : ∀ j ∈ J k, (x j : ℝ) = s k j := fun j hj => by show ((dite _ _ _ : I) : ℝ) = _; rw [dite_eq_left (h1 k j hj).1]
  have run : ∀ v : I, (f k).run v = (f k).rep v := fun v => N17_2Chart.run_coe _ v
  have gap : ∀ j ∈ J k, ∀ j' ∈ J k, j < j' → η ≤ |((φ (x j) : I) : ℝ) - φ (x j')| := fun j hj j' hj' hjj => by
    obtain ⟨w, hw, hwA⟩ := h2 k j hj j' hj' hjj
    rw [← hx j hj, ← hx j' hj'] at hw
    have hwI : w ∈ I := (ordConnected_Icc.uIcc_subset (x j).2 (x j').2) hw
    have a1 : δ ≤ dist ((f k).run w) ((f k).run (x j)) := hAB (_, _) ⟨hwA, by rw [hx j hj]; exact (h1 k j hj).2⟩
    have a2 : η ≤ dist (φ ⟨w, hwI⟩) (φ (x j)) := not_lt.1 fun h => by
      have b1 := h4 h
      have b2 := dist_triangle4 ((f k).rep ⟨w, hwI⟩) (c.rep (φ ⟨w, hwI⟩)) (c.rep (φ (x j))) ((f k).rep (x j))
      have b3 := h5 ⟨w, hwI⟩
      have b4 := h5 (x j)
      rw [dist_comm] at b4
      rw [run (x j), show (f k).run w = (f k).rep ⟨w, hwI⟩ from run ⟨w, hwI⟩] at a1
      linarith
    rw [Subtype.dist_eq, Real.dist_eq] at a2
    refine a2.trans ?_
    rcases le_total (x j) (x j') with h | h
    · rw [uIcc_of_le (show (x j : ℝ) ≤ x j' from h)] at hw
      have c1 : ((φ (x j) : I) : ℝ) ≤ φ ⟨w, hwI⟩ := hφ (show x j ≤ ⟨w, hwI⟩ from hw.1)
      have c2 : ((φ ⟨w, hwI⟩ : I) : ℝ) ≤ φ (x j') := hφ (show (⟨w, hwI⟩ : I) ≤ x j' from hw.2)
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [uIcc_of_ge (show (x j' : ℝ) ≤ x j from h)] at hw
      have c1 : ((φ (x j') : I) : ℝ) ≤ φ ⟨w, hwI⟩ := hφ (show x j' ≤ ⟨w, hwI⟩ from hw.1)
      have c2 : ((φ ⟨w, hwI⟩ : I) : ℝ) ≤ φ (x j) := hφ (show (⟨w, hwI⟩ : I) ≤ x j from hw.2)
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
  have inj : ∀ a b : I, ⌊((a : I) : ℝ) / η⌋₊ = ⌊((b : I) : ℝ) / η⌋₊ → |(a : ℝ) - b| < η := fun a b e => by
    have e1 := Nat.floor_le (div_nonneg a.2.1 hη.le)
    have e2 := Nat.lt_floor_add_one ((a : ℝ) / η)
    have e3 := Nat.floor_le (div_nonneg b.2.1 hη.le)
    have e4 := Nat.lt_floor_add_one ((b : ℝ) / η)
    rw [e] at e1 e2
    have e5 : |(a : ℝ) / η - b / η| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    rwa [← sub_div, abs_div, abs_of_pos hη, div_lt_one hη] at e5
  have card : (J k).card ≤ (Finset.range (⌊1 / η⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun j => ⌊((φ (x j) : I) : ℝ) / η⌋₊) (fun j _ => ?_) fun j hj j' hj' e => ?_
    · refine Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)))
      exact div_le_div_of_nonneg_right (φ (x j)).2.2 hη.le
    · rcases lt_trichotomy j j' with h | h | h
      · exact absurd (gap j hj j' hj' h) (not_le.2 (inj _ _ e))
      · exact h
      · exact absurd (gap j' hj' j hj h) (not_le.2 (inj _ _ e.symm))
  rw [Finset.card_range] at card
  have := h3 k
  omega

/-- **A finite mesh**: finitely many pairs of disjoint closed sets separate all sets whose pairs lie in a closed set off the diagonal. -/
theorem mesh {Q : Set (Sph × Sph)} (hQ : IsClosed Q) (h : ∀ p ∈ Q, p.1 ≠ p.2) :
    ∃ (ι : Type) (_ : Finite ι) (S T : ι → Set Sph), (∀ i, IsClosed (S i) ∧ IsClosed (T i) ∧ Disjoint (S i) (T i)) ∧
      ∀ A B : Set Sph, (∀ p ∈ A, ∀ q ∈ B, (p, q) ∈ Q) → ∃ i, A ⊆ S i ∧ B ⊆ T i := by
  classical
  obtain ⟨δ, hδ, hd⟩ := off_diag hQ h
  obtain ⟨t, -, hf, ht⟩ := (isCompact_univ (X := Sph)).finite_cover_balls (show 0 < δ / 5 by linarith)
  have := hf.to_subtype
  let U : Set t → Set Sph := fun F => ⋃ x ∈ F, Metric.closedBall x.1 (δ / 5)
  have hU : ∀ F, IsClosed (U F) := fun F => F.toFinite.isClosed_biUnion fun x _ => Metric.isClosed_closedBall
  let hit : Set Sph → Set t := fun A => {x | ∃ p ∈ A, dist p x.1 ≤ δ / 5}
  have sub : ∀ A : Set Sph, A ⊆ U (hit A) := fun A p hp => by
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    exact mem_iUnion₂.2 ⟨⟨x, hx⟩, ⟨p, hp, (Metric.mem_ball.1 hpx).le⟩, Metric.ball_subset_closedBall hpx⟩
  refine ⟨{F : Set t × Set t // Disjoint (U F.1) (U F.2)}, inferInstance, fun F => U F.1.1, fun F => U F.1.2, fun F => ⟨hU _, hU _, F.2⟩, fun A B hAB => ?_⟩
  refine ⟨⟨(hit A, hit B), disjoint_left.2 fun z hz hz' => ?_⟩, sub A, sub B⟩
  obtain ⟨x, ⟨p, hp, h1⟩, h2⟩ := mem_iUnion₂.1 hz
  obtain ⟨y, ⟨q, hq, h3⟩, h4⟩ := mem_iUnion₂.1 hz'
  have h5 := hd _ (hAB p hp q hq)
  have h6 := dist_triangle4 p x.1 z q
  have h7 := dist_triangle z y.1 q
  rw [Metric.mem_closedBall] at h2 h4
  rw [dist_comm] at h2 h3
  have h5' : δ ≤ dist p q := h5
  linarith

end IGBlueprint.Lib.N11_4Sqj
