import IGBlueprint.Lib.N14_1Meas

/-!
# Node 14.1: every point of the left pocket passes the side test

**`chainTest_of_mem_dom`**: for a good chord `R` missing the left ray and its left pocket `q`,
every `z ∈ points q.dom` satisfies `ChainTest (pt z) R`. Join `z` to a point near `-1` by a path
in the pocket, and cover the path by finitely many rational disks with closures in the pocket.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

theorem exists_rat_ball {Ω : Set ℂ} (hΩ : IsOpen Ω) {y : ℂ} (hy : y ∈ Ω) :
    ∃ b : ℚ × ℚ × ℚ, 0 < (b.2.2 : ℝ) ∧ closedBall (ctr b) (b.2.2 : ℝ) ⊆ Ω ∧
      y ∈ ball (ctr b) (b.2.2 : ℝ) := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hΩ y hy
  obtain ⟨q1, hq1, hq1'⟩ := exists_rat_btwn (show y.re - δ / 8 < y.re + δ / 8 by linarith)
  obtain ⟨q2, hq2, hq2'⟩ := exists_rat_btwn (show y.im - δ / 8 < y.im + δ / 8 by linarith)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
  have hd : dist (ctr (q1, q2, r)) y < δ / 4 := by
    rw [Complex.dist_eq]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have e1 : (ctr (q1, q2, r) - y).re = q1 - y.re := by simp [ctr]
    have e2 : (ctr (q1, q2, r) - y).im = q2 - y.im := by simp [ctr]
    rw [e1, e2]
    have a1 : |(q1 : ℝ) - y.re| < δ / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
    have a2 : |(q2 : ℝ) - y.im| < δ / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  refine ⟨(q1, q2, r), by show (0 : ℝ) < r; linarith, fun p hp => hsub ?_, ?_⟩
  · rw [mem_closedBall] at hp
    rw [mem_ball]
    have : (r : ℝ) < δ / 2 := hr'
    linarith [dist_triangle p (ctr (q1, q2, r)) y]
  · rw [mem_ball, dist_comm]
    have : δ / 4 < (r : ℝ) := hr
    linarith

/-- A compact connected set in an open set is covered by a connected finite union of
rational balls whose closures stay inside the open set. -/
theorem exists_ballsU_cover {K Ω : Set ℂ} (hKc : IsCompact K) (hKp : IsPreconnected K)
    (hKne : K.Nonempty) (hΩo : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ S : Finset (ℚ × ℚ × ℚ), K ⊆ ballsU S ∧ IsPreconnected (ballsU S) ∧
      ∀ b ∈ S, closedBall (ctr b) (b.2.2 : ℝ) ⊆ Ω := by
  obtain ⟨w0, hw0K⟩ := hKne
  let ι := {b : ℚ × ℚ × ℚ // 0 < (b.2.2 : ℝ) ∧ closedBall (ctr b) (b.2.2 : ℝ) ⊆ Ω ∧
    (ball (ctr b) (b.2.2 : ℝ) ∩ K).Nonempty}
  have hcov : K ⊆ ⋃ i : ι, ball (ctr i.1) (i.1.2.2 : ℝ) := by
    intro y hy
    obtain ⟨b, hb0, hbΩ, hyb⟩ := exists_rat_ball hΩo (hKΩ hy)
    exact mem_iUnion.2 ⟨⟨b, hb0, hbΩ, y, hyb, hy⟩, hyb⟩
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun i : ι => ball (ctr i.1) (i.1.2.2 : ℝ))
    (fun _ => isOpen_ball) hcov
  set S : Finset (ℚ × ℚ × ℚ) := t.map (Function.Embedding.subtype _) with hS
  have hmemS : ∀ b ∈ S, closedBall (ctr b) (b.2.2 : ℝ) ⊆ Ω ∧
      (ball (ctr b) (b.2.2 : ℝ) ∩ K).Nonempty := by
    intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
    exact ⟨i.2.2.1, i.2.2.2⟩
  have hKU : K ⊆ ballsU S := by
    intro y hy
    have := ht hy
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, hyi⟩ := this
    simp only [ballsU, mem_iUnion]
    exact ⟨i.1, Finset.mem_map_of_mem _ hi, hyi⟩
  have hUconn : IsPreconnected (ballsU S) := by
    have e : ballsU S = ⋃₀ ((fun b => ball (ctr b) (b.2.2 : ℝ) ∪ K) '' (S : Set (ℚ × ℚ × ℚ))) := by
      ext y
      simp only [ballsU, mem_iUnion, mem_sUnion, mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨b, hb, hy⟩
        exact ⟨_, ⟨b, hb, rfl⟩, Or.inl hy⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, hy⟩
        rcases hy with hy | hy
        · exact ⟨b, hb, hy⟩
        · have := hKU hy
          simp only [ballsU, mem_iUnion] at this
          exact this
    rw [e]
    refine isPreconnected_sUnion w0 _ (fun s hs => ?_) (fun s hs => ?_)
    · obtain ⟨b, -, rfl⟩ := hs
      exact Or.inr hw0K
    · obtain ⟨b, hb, rfl⟩ := hs
      obtain ⟨y, hy1, hy2⟩ := (hmemS b hb).2
      exact IsPreconnected.union' ⟨y, hy1, hy2⟩ (convex_ball _ _).isPreconnected hKp
  exact ⟨S, hKU, hUconn, fun b hb => (hmemS b hb).1⟩

/-- **Every point of the left pocket passes the side test.** -/
theorem chainTest_of_mem_dom {R : Curve} (hR : N4_5I.Good R)
    (hRl : Disjoint R.realTrace Side.left.ray) {q : Pocket} (hq : q.ofChord R)
    (hqs : q.side = .left) {z : ℂ} (hz : z ∈ points q.dom) : ChainTest (pt z) R := by
  set F := R.finiteTrace with hFdef
  set Ω := points q.dom with hΩdef
  have hΩo : IsOpen Ω := isOpen_dom hq
  obtain ⟨z0, hz0, he⟩ := dom_eq hq
  have hΩF : Ω ⊆ H \ F := by rw [hΩdef, he]; exact connectedComponentIn_subset _ _
  have hΩc : IsConnected Ω := by
    rw [hΩdef, he]
    exact isConnected_connectedComponentIn_iff.2 hz0
  -- a disk at `-1`
  have hm1 : ((-1 : ℝ) : ℂ) ∉ F := fun h => Set.disjoint_left.1 hRl (show (-1 : ℝ) ∈ R.realTrace from h)
    (show 0 < -1 * (-1 : ℝ) by norm_num)
  obtain ⟨ε0, hε0, hsub0⟩ := Metric.isOpen_iff.1 (isClosed_finiteTrace R).isOpen_compl _ hm1
  obtain ⟨ε, hε, hε'⟩ := exists_rat_btwn (show (0 : ℝ) < ε0 / 2 by linarith)
  have hcb : closedBall ((-1 : ℝ) : ℂ) (ε : ℝ) ⊆ ball ((-1 : ℝ) : ℂ) ε0 := closedBall_subset_ball (by linarith)
  have hdisk : Disjoint (ball ((-1 : ℝ) : ℂ) ε0) F := Set.disjoint_left.2 fun p hp hpF => hsub0 hp hpF
  set w0 : ℂ := ((-1 : ℝ) : ℂ) + ((ε / 2 : ℝ) : ℂ) * I with hw0
  have hw0b : w0 ∈ ball ((-1 : ℝ) : ℂ) (ε : ℝ) := by
    rw [mem_ball, Complex.dist_eq, hw0]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith
  have hw0H : w0 ∈ H := by
    show 0 < w0.im
    rw [hw0]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add]; positivity
  have hw0Ω : w0 ∈ Ω :=
    ball_sub_pocket hR hRl hq hqs (by norm_num) hdisk ⟨ball_subset_ball (by linarith) hw0b, hw0H⟩
  have hq1c : (((-1 : ℚ) : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
  -- a path in the pocket
  have hpc : IsPathConnected Ω := (hΩo.isConnected_iff_isPathConnected).1 hΩc
  obtain ⟨γ, hγ⟩ := (hpc.joinedIn w0 hw0Ω z hz)
  set K := range γ with hK
  have hKc : IsCompact K := isCompact_range γ.continuous
  have hKp : IsPreconnected K := isPreconnected_range γ.continuous
  have hKΩ : K ⊆ Ω := by rintro _ ⟨t, rfl⟩; exact hγ t
  have hw0K : w0 ∈ K := ⟨0, γ.source⟩
  obtain ⟨S, hKU, hUconn, hmemS⟩ := exists_ballsU_cover hKc hKp ⟨w0, hw0K⟩ hΩo hKΩ
  refine ⟨S, -1, ε, ⟨by norm_num, hUconn, fun b hb => (hmemS b hb).trans
    (hΩF.trans fun _ h => h.1), ⟨w0, hKU hw0K, by rw [hq1c]; exact hw0b⟩⟩, fun b hb => ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ hpR ⟨p, hp, rfl⟩
    exact (hΩF (hmemS b hb hp)).2 hpR
  · rw [Set.disjoint_left]
    rintro _ hpR ⟨p, hp, rfl⟩
    rw [hq1c] at hp
    exact Set.disjoint_left.1 hdisk (hcb hp) hpR
  · exact ⟨z, hKU ⟨1, γ.target⟩, rfl⟩

end IGBlueprint.Lib.N14_1
