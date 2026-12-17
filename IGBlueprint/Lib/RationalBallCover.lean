import IGBlueprint.Lib.MathlibAll

/-! # Finite rational-ball covers of compact connected sets -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Complex

namespace IGBlueprint.Lib.N14_1

/-- The center of a rational disk. -/
def ctr (b : ℚ × ℚ × ℚ) : ℂ := ((b.1 : ℝ) : ℂ) + ((b.2.1 : ℝ) : ℂ) * I

/-- The union of the open rational disks of `S`. -/
def ballsU (S : Finset (ℚ × ℚ × ℚ)) : Set ℂ := ⋃ b ∈ S, ball (ctr b) (b.2.2 : ℝ)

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

end IGBlueprint.Lib.N14_1
