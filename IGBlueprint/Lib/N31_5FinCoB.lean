import IGBlueprint.Lib.N31_5FinDefs

/-!
# Node 31.5, step `Common`: the common arc of two passages

`exists_clock`: along a common arc the second passage is the first one after a continuous monotone change of time.
`straight_other`: a straightening of the first passage gives one of the second (turned by `π` if the arc is run
in opposite directions). `same_past`: near a common isolated visit the two pasts are the same set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_5Fin.Com

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (follow_of_piece)

variable {a b : Passage} {s t u v i j q q' : ℝ}

/-- The time `ρ r` of `a` at the position of `b` at the time `r`. -/
structure Clk (a b : Passage) (s t u v : ℝ) (ρ : ℝ → ℝ) : Prop where
  cont : ContinuousOn ρ (uIcc u v)
  maps : MapsTo ρ (uIcc u v) (Icc s t)
  pos : ∀ r ∈ uIcc u v, a.pos (ρ r) = b.pos r
  up : u < v → StrictMonoOn ρ (uIcc u v)
  down : ¬ u < v → StrictAntiOn ρ (uIcc u v)

theorem exists_clock (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I) (h : a.along b s t u v) :
    ∃ ρ, Clk a b s t u v ρ := by
  obtain ⟨hst, huv, hI, hJ, -, he, hi, hj⟩ := h
  rcases lt_or_gt_of_ne huv with h1 | h1
  · rw [uIcc_of_le h1.le] at hJ hj
    obtain ⟨σ, c1, c2, c3, c4, c5⟩ := follow_of_piece (a := b) (b := a) h1 hst (hb.mono hJ) (ha.mono hI) hj hi he.symm
    refine ⟨σ, by rwa [uIcc_of_le h1.le], ?_, by rwa [uIcc_of_le h1.le], fun _ => by rwa [uIcc_of_le h1.le],
      fun h => absurd h1 h⟩
    rw [uIcc_of_le h1.le]
    intro r hr
    have := N27_3Fin.Follow.maps c2 hr
    rwa [c3, c4] at this
  · rw [uIcc_of_ge h1.le] at hJ hj
    let b' : Passage := ⟨univ, fun r => b.pos (-r), fun _ _ => 0, 0⟩
    have hn : ∀ {r : ℝ}, r ∈ Icc (-u) (-v) → -r ∈ Icc v u := fun hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hp : b'.piece (-u) (-v) = a.piece s t := by
      rw [he]
      unfold Passage.piece
      congr 1
      funext r
      show pt (b.pos (-(-u + (-v - -u) * r))) = _
      congr 2; ring
    obtain ⟨σ, c1, c2, c3, c4, c5⟩ := follow_of_piece (a := b') (b := a) (neg_lt_neg h1) hst
      ((hb.mono hJ).comp continuousOn_neg fun r hr => hn hr) (ha.mono hI)
      (fun x hx y hy hxy => neg_injective (hj (hn hx) (hn hy) hxy)) hi hp
    have hn' : ∀ {r : ℝ}, r ∈ Icc v u → -r ∈ Icc (-u) (-v) := fun hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
    refine ⟨fun r => σ (-r), ?_, ?_, ?_, fun h => absurd h1 h.not_gt, fun _ => ?_⟩ <;> rw [uIcc_of_ge h1.le]
    · exact c1.comp continuousOn_neg fun r hr => hn' hr
    · intro r hr
      have := N27_3Fin.Follow.maps c2 (hn' hr)
      rwa [c3, c4] at this
    · intro r hr
      have h2 := c5 _ (hn' hr)
      rw [h2]
      show b.pos (- -r) = _
      rw [neg_neg]
    · exact fun x hx y hy hxy => c2 (hn' hy) (hn' hx) (neg_lt_neg hxy)

section Clock

variable {ρ : ℝ → ℝ} (h : Clk a b s t u v ρ)
include h

theorem Clk.at_visit (hi : InjOn a.pos (Icc s t)) (hiI : i ∈ Ioo s t) (hjJ : j ∈ uIoo u v)
    (hp : a.pos i = b.pos j) : ρ j = i := by
  have h1 : j ∈ uIcc u v := uIoo_subset_uIcc_self hjJ
  exact hi (h.maps h1) (Ioo_subset_Icc_self hiI) (by rw [h.pos j h1, hp])

theorem Clk.nhds {N : Set ℝ} (hjJ : j ∈ uIoo u v) (hN : N ∈ 𝓝 j) : ρ '' (N ∩ uIcc u v) ∈ 𝓝 (ρ j) := by
  have h1 : N ∩ uIcc u v ∈ 𝓝 j := inter_mem hN (Icc_mem_nhds hjJ.1 hjJ.2)
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 h1
  have hsub : uIcc (j - η / 2) (j + η / 2) ⊆ N ∩ uIcc u v := by
    rw [uIcc_of_le (by linarith)]
    intro r hr
    refine hb ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have m1 := (hsub left_mem_uIcc).2
  have m2 := (hsub right_mem_uIcc).2
  have m0 : j ∈ uIcc u v := (mem_of_mem_nhds h1).2
  refine mem_of_superset ?_ ((intermediate_value_uIcc (h.cont.mono fun r hr => (hsub hr).2)).trans (image_mono hsub))
  by_cases huv : u < v
  · have l1 := h.up huv m1 m0 (by linarith)
    have l2 := h.up huv m0 m2 (by linarith)
    rw [uIcc_of_le (l1.trans l2).le]
    exact Icc_mem_nhds l1 l2
  · have l1 := h.down huv m1 m0 (by linarith)
    have l2 := h.down huv m0 m2 (by linarith)
    rw [uIcc_of_ge (l2.trans l1).le]
    exact Icc_mem_nhds l2 l1

theorem Clk.contAt (hjJ : j ∈ uIoo u v) : ContinuousAt ρ j :=
  h.cont.continuousAt (Icc_mem_nhds hjJ.1 hjJ.2)

end Clock

/-! ### Straightenings -/

/-- The straightening turned by `π`. -/
def turned (F : Flattening) : Flattening := ⟨F.F.trans (Homeomorph.neg ℂ), fun z w => F.L z w + π⟩

/-- The straightening of the second passage. -/
def other (F : Flattening) (same : Prop) [Decidable same] : Flattening := if same then F else turned F

theorem argOf_neg_one : ArgOf π (-1 : ℂ) := by
  refine ⟨by norm_num, ?_⟩
  unfold cis
  rw [Complex.exp_pi_mul_I]; simp

theorem turned_lift {F : Flattening} (h : PairLift univ F.F F.L) : PairLift univ (turned F).F (turned F).L := by
  refine ⟨h.1.add continuousOn_const, fun z hz w hw hzw => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 z hz w hw hzw
  refine ⟨?_, by show F.L z w + π = F.L w z + π; rw [h2]⟩
  have h3 := N29_1.argOf_product h1 argOf_neg_one
  have e : ((turned F).F w - (turned F).F z) / (w - z) = (F.F w - F.F z) / (w - z) * -1 := by
    show (-F.F w - -F.F z) / (w - z) = _
    ring
  rw [e]; exact h3

theorem straight_other {F : Flattening} {ρ : ℝ → ℝ} (h : Clk a b s t u v ρ) (hF : F.straight a i) (hj : ρ j = i)
    (hjJ : j ∈ uIoo u v) : (other F (u < v)).straight b j := by
  obtain ⟨hl, h0, N, hN, hm, hr⟩ := hF
  have hN' : ρ ⁻¹' N ∩ uIcc u v ∈ 𝓝 j :=
    inter_mem ((h.contAt hjJ).preimage_mem_nhds (by rwa [hj])) (Icc_mem_nhds hjJ.1 hjJ.2)
  have hp0 : F.F (b.pos j) = 0 := by rw [← h.pos j (mem_of_mem_nhds hN').2, hj, h0]
  unfold other
  by_cases huv : u < v
  · rw [ite_eq_left huv]
    refine ⟨hl, hp0, _, hN', fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · show (F.F (b.pos x)).re < (F.F (b.pos y)).re
      rw [← h.pos x hx.2, ← h.pos y hy.2]
      exact hm hx.1 hy.1 (h.up huv hx.2 hy.2 hxy)
    · rw [← h.pos x hx.2]; exact hr _ hx.1
  · rw [ite_eq_right huv]
    refine ⟨turned_lift hl, ?_, _, hN', fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · show -F.F (b.pos j) = 0
      rw [hp0, neg_zero]
    · show (-F.F (b.pos x)).re < (-F.F (b.pos y)).re
      rw [← h.pos x hx.2, ← h.pos y hy.2, Complex.neg_re, Complex.neg_re, neg_lt_neg_iff]
      exact hm hy.1 hx.1 (h.down huv hx.2 hy.2 hxy)
    · show (-F.F (b.pos x)).im = 0
      rw [← h.pos x hx.2, Complex.neg_im, hr _ hx.1, neg_zero]

/-- The side `e` of the first passage is the side `e` or `e.opp` of the second one. -/
theorem side_other (F : Flattening) (same : Prop) [Decidable same] (e : Side) (z : ℂ) :
    (if same then e else e.opp).sign * ((other F same).F z).im = e.sign * (F.F z).im := by
  unfold other
  by_cases h : same
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
    show e.opp.sign * (-F.F z).im = _
    cases e <;> simp [Side.opp, Side.sign]

/-! ### The past near the visit -/

theorem past_near (ha : ContinuousOn a.pos a.I) (hs : a.isolatedIn (a.I ∩ Iic q) i) {M : Set ℝ} (hM : M ∈ 𝓝 i) :
    ∃ ε > 0, a.earlier q ∩ ball (a.pos i) ε ⊆ a.pos '' M := by
  obtain ⟨⟨d, hd, hdI, -⟩, hiJ, hiso⟩ := hs
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hM (Icc_mem_nhds (show i - d < i by linarith)
    (show i < i + d by linarith)))
  set C := Icc (i - η / 2) (i + η / 2) with hC
  have hCM : C ⊆ M ∩ Icc (i - d) (i + d) := fun r hr => hb (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2])
  have hCc : IsCompact (a.pos '' C) :=
    isCompact_Icc.image_of_continuousOn (ha.mono fun r hr => hdI (hCM hr).2)
  obtain ⟨ε, hε, hbε⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _
    (hiso C (Icc_mem_nhds (by linarith) (by linarith)))
  refine ⟨ε, hε, fun w hw => ?_⟩
  have h1 : a.earlier q ⊆ closure (a.pos '' ((a.I ∩ Iic q) \ C)) ∪ a.pos '' C := by
    refine closure_minimal ?_ (isClosed_closure.union hCc.isClosed)
    rintro _ ⟨r, hr, rfl⟩
    by_cases hrC : r ∈ C
    · exact .inr ⟨r, hrC, rfl⟩
    · exact .inl (subset_closure ⟨r, ⟨hr, hrC⟩, rfl⟩)
  rcases h1 hw.1 with h2 | ⟨r, hr, h2⟩
  · exact absurd h2 (hbε hw.2)
  · exact ⟨r, (hCM hr).1, h2⟩

/-- **The two pasts are the same set near a common isolated visit.** -/
theorem same_past {ρ : ℝ → ℝ} (h : Clk a b s t u v ρ) (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hI : Icc s t ⊆ a.I) (hJ : uIcc u v ⊆ b.I) (hj : ρ j = i) (hjJ : j ∈ uIoo u v)
    (hi1 : a.isolatedIn (a.I ∩ Iic q) i) (hj1 : b.isolatedIn (b.I ∩ Iic q') j) (hiq : i < q) (hjq : j < q') :
    ∃ ε > 0, a.earlier q ∩ ball (a.pos i) ε = b.earlier q' ∩ ball (a.pos i) ε := by
  have hjm : j ∈ uIcc u v := uIoo_subset_uIcc_self hjJ
  have hp : b.pos j = a.pos i := by rw [← h.pos j hjm, hj]
  have m1 := h.nhds hjJ (Iio_mem_nhds hjq)
  rw [hj] at m1
  obtain ⟨ε₁, hε₁, h1⟩ := past_near ha hi1 m1
  have m2 : ρ ⁻¹' Iio q ∩ uIcc u v ∈ 𝓝 j :=
    inter_mem ((h.contAt hjJ).preimage_mem_nhds (by rw [hj]; exact Iio_mem_nhds hiq)) (Icc_mem_nhds hjJ.1 hjJ.2)
  obtain ⟨ε₂, hε₂, h2⟩ := past_near hb hj1 m2
  rw [hp] at h2
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, subset_antisymm ?_ ?_⟩
  · rintro w ⟨hw, hwb⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := h1 ⟨hw, ball_subset_ball (min_le_left _ _) hwb⟩
    refine ⟨?_, hwb⟩
    rw [h.pos r hr.2]
    exact subset_closure ⟨r, ⟨hJ hr.2, Iio_subset_Iic_self hr.1⟩, rfl⟩
  · rintro w ⟨hw, hwb⟩
    obtain ⟨r, hr, rfl⟩ := h2 ⟨hw, ball_subset_ball (min_le_right _ _) hwb⟩
    refine ⟨?_, hwb⟩
    rw [← h.pos r hr.2]
    exact subset_closure ⟨ρ r, ⟨hI (h.maps hr.2), Iio_subset_Iic_self hr.1⟩, rfl⟩

end IGBlueprint.Lib.N31_5Fin.Com
