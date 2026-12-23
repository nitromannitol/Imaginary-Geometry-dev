import IGBlueprint.Lib.N78_MsmFol

/-!
# Node 78.1, `success_merged`: `FollowStep`, the end

`Go.stays`: from a common outgoing arc on, the ray runs on the boundary line. `followStep`: the end of the seed line is then on the boundary line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Msm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom
open IGBlueprint.Lib.N28_2Fin (Co Fol neg LocArc)
open IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N78_Mld (ry lv)
open IGBlueprint.Lib.N79_1FedMrg (Turns ae_turns ae_rides)

variable {q : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ} {h : HField}

/-- **The ray stays on the boundary line.** -/
theorem Go.stays (G : Go q w z d h) {s t : ℝ} (hs : s ∈ lv q w z h) (ht : t ∈ Ioo (0:ℝ) 1)
    (hco : Co (ry q w z h) (fun r => value ((graphPath q w h).run r)) s t) {s' : ℝ} (hs' : s' ∈ lv q w z h) (hss : s ≤ s') :
    pt (ry q w z h s') ∈ (graphPath q w h).trace := by
  set X := graphPath q w h
  have hP := path_of_fine G.fine
  have hI : Icc s s' ⊆ lv q w z h := hP.oc.out hs hs'
  have hX : IsClosed X.trace := (N4_1.isCompact_trace X).isClosed
  have hpc : ContinuousOn (fun r => pt (ry q w z h r)) (Icc s s') := fun r hr =>
    (OnePoint.continuous_coe.continuousAt.comp (locArc_of_fine G.fine r (hI hr)).contAt).continuousWithinAt
  -- the start
  obtain ⟨u, hu, σ, h0, hF⟩ := hco
  have hu : s < u := hu
  have hst : ∃ δ > 0, ∀ r ∈ Icc s (s + δ), pt (ry q w z h r) ∈ X.trace := by
    have m0 : s ∈ Icc s u := ⟨le_rfl, hu.le⟩
    have h1 := (hF.cont s m0).eventually (Ioo_mem_nhds (show 0 < σ s by rw [h0]; exact ht.1) (show σ s < 1 by rw [h0]; exact ht.2))
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
    refine ⟨min (u - s) (η / 2), lt_min (by linarith) (by linarith), fun r hr => ?_⟩
    have a1 : r ≤ u := by linarith [hr.2, min_le_left (u - s) (η / 2)]
    have a2 : r ≤ s + η / 2 := by linarith [hr.2, min_le_right (u - s) (η / 2)]
    have h3 := h2 (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith) (show r ∈ Icc s u from ⟨hr.1, a1⟩)
    have h4 : value (X.run (σ r)) = ry q w z h r := hF.pos r ⟨hr.1, a1⟩
    rw [← h4, N79_1Cross.pt_value (G.finite _ ⟨h3.1.le, h3.2⟩)]
    exact ⟨_, ⟨h3.1.le, h3.2.le⟩, rfl⟩
  by_contra hcon
  set B := {r | r ∈ Icc s s' ∧ pt (ry q w z h r) ∉ X.trace} with hB
  have hBn : B.Nonempty := ⟨s', ⟨hss, le_rfl⟩, hcon⟩
  have hBb : BddBelow B := ⟨s, fun r hr => hr.1.1⟩
  set r₀ := sInf B with hr₀
  have b1 : s ≤ r₀ := le_csInf hBn fun r hr => hr.1.1
  have b2 : r₀ ≤ s' := csInf_le hBb ⟨⟨hss, le_rfl⟩, hcon⟩
  have hlow : ∀ r ∈ Ico s r₀, pt (ry q w z h r) ∈ X.trace := fun r hr => by
    by_contra h1
    exact absurd (csInf_le hBb ⟨⟨hr.1, hr.2.le.trans b2⟩, h1⟩) (not_le.2 hr.2)
  have hstep : ∃ δ > 0, ∀ r ∈ Icc r₀ (r₀ + δ), pt (ry q w z h r) ∈ X.trace := by
    rcases b1.eq_or_lt with h1 | h1
    · rw [← h1]; exact hst
    · have h2 : pt (ry q w z h r₀) ∈ X.trace := by
        have h3 : Tendsto (fun r => pt (ry q w z h r)) (𝓝[Ico s r₀] r₀) (𝓝 (pt (ry q w z h r₀))) :=
          (hpc r₀ ⟨b1, b2⟩).mono fun r hr => ⟨hr.1, hr.2.le.trans b2⟩
        have : (𝓝[Ico s r₀] r₀).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h1.ne]; exact ⟨h1.le, le_rfl⟩
        exact hX.mem_of_tendsto h3 (mem_of_superset self_mem_nhdsWithin hlow)
      refine G.further hs (hI ⟨b1, b2⟩) h1 fun r hr => ?_
      rcases hr.2.eq_or_lt with h3 | h3
      · rw [h3]; exact h2
      · exact hlow r ⟨hr.1, h3⟩
  obtain ⟨δ, hδ, h1⟩ := hstep
  obtain ⟨r, hr, h2⟩ := exists_lt_of_csInf_lt hBn (show sInf B < r₀ + δ by rw [← hr₀]; linarith)
  exact hr.2 (h1 r ⟨csInf_le hBb hr, h2.le⟩)

/-- The facts hold almost surely. -/
theorem ae_go (hq : flowing q) (hw : w.legal) (hz : z ∈ H) (hd : denseList hWin d) : ∀ᵐ h ∂w.field q, Go q w z d h := by
  set b := N7_1H.stepsOf q w with hb0
  have hb : b.valid := N7_1H.stepsOf_valid _ _
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have e : ∀ h, b.line q 0 0 h = graphPath q w h := N65_1Fin.ArmS.line_zero hq.1 hw.1
  have hr := N78_Mom.ready_steps hq hw
  have g1 := ae_turns hq hb hr
  have g2 := ae_rides hq hb hr hd
  have g3 : ∀ᵐ h ∂b.law, ∀ j, N68_2Fin.PairFact q 0 0 b z (d j) h := ae_all_iff.2 fun j => N68_2Fin.pair_fact hq hb hz (hdH j)
  have g4 := ae_all_iff.2 fun j => contact_clock (θ := 0) hq hb (hdH j) hz
  have g5 := ae_fine_half (θ := 0) hq hb hz
  rw [law_eq] at g1 g2 g3 g4 g5
  filter_upwards [ae_chordX hq hw, g1, g2, g3, g4, g5] with h hX ⟨S, hS⟩ hR hP hC hF
  rw [e] at hS hR
  exact ⟨hX.1, ⟨0, hS.start⟩, hX.2.1, hS.finite, hF, hR, fun j s hs t ht => N68_2Fin.no_co_neg hq (hP j).fz (hP j).fw' (hP j).maps (hP j).delta hs ht, hC⟩

/-- **`FollowStep`.** -/
theorem followStep : FollowStep := by
  intro p hp j z hz
  have hq := hp.1
  have hw := N78_Mpk.moving_legal hp j
  have hb : (N7_1H.stepsOf p.q (movingWord p j)).valid := N7_1H.stepsOf_valid _ _
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d := N43_1Fin.exists_dense hWin ⟨z, hz⟩
  have g1 := N62_2Fin.ae_wlk (θ := 0) hq hb hz
  have g2 := N64_3Fin.ae_good (θ := 0) hq hb hz
  rw [law_eq] at g1 g2
  filter_upwards [ae_go hq hw hz hd, g1, g2] with h G ⟨y, hW⟩ hg
  intro w X s hs t ht hco
  have hst : halfPath p.q 0 (N7_1H.stepsOf p.q w) z h = seedCurve p.q w z 0 h := (congrFun (N78_Mpk.seedCurve_eq hz) h).symm
  rw [hst] at hW
  set L := seedCurve p.q w z 0 h
  obtain ⟨_, tr⟩ := hg.tr hz
  obtain ⟨c1, -, c3⟩ := tr.run hs
  -- the past of the ray up to the time `s`
  set K : Set Sph := pt '' insert z (Xr p.q 0 (N7_1H.stepsOf p.q w) z h '' Iic s) with hK
  have hKc : IsClosed K := (c1.image OnePoint.continuous_coe).isClosed
  have hyh : y ∉ half := fun h1 => by
    have h2 := hW.front
    rw [N17_2Far.isOpen_half.frontier_eq] at h2
    exact h2.2 h1
  have hyK : L.run 1 ∉ K := by
    rw [show L.run 1 = y from hW.finish]
    rintro ⟨v, hv, rfl⟩
    exact hyh ⟨v, c3 hv, rfl⟩
  have h1 : ∀ᶠ r in 𝓝 (1:ℝ), L.run r ∉ K := (N17_2Window.continuous_run L).continuousAt.eventually (hKc.isOpen_compl.mem_nhds hyK)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hX : IsClosed X.trace := (N4_1.isCompact_trace X).isClosed
  set t₀ := max (1 / 2) (1 - η / 2) with ht₀
  have a1 : (1:ℝ) / 2 ≤ t₀ := le_max_left _ _
  have a2 : 1 - η / 2 ≤ t₀ := le_max_right _ _
  have a3 : t₀ < 1 := max_lt (by norm_num) (by linarith)
  have hon : ∀ r ∈ Ico t₀ 1, L.run r ∈ X.trace := fun r hr => by
    have b1 : L.run r ∉ K := h2 (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hr.2])]; linarith [hr.1])
    have b2 : L.run r ∈ half := hW.open_sub ⟨r, ⟨by linarith [hr.1], hr.2⟩, rfl⟩
    rcases (hW.trace (L.run r)).1 ⟨r, ⟨by linarith [hr.1], hr.2.le⟩, rfl⟩ with h3 | h3 | ⟨s', hs', h3⟩
    · exact absurd (h3 ▸ b2) hyh
    · exact absurd ⟨z, mem_insert _ _, h3.symm⟩ b1
    · rw [h3]
      refine G.stays hs ht hco hs' ?_
      by_contra h4
      exact b1 ⟨_, mem_insert_of_mem _ ⟨s', (not_le.1 h4).le, rfl⟩, h3.symm⟩
  refine ⟨t₀, ⟨by linarith, a3⟩, fun h3 => hyh ?_, ?_⟩
  · rw [← hW.finish, ← h3]
    exact hW.open_sub ⟨t₀, ⟨by linarith, a3⟩, rfl⟩
  · have h4 : Icc t₀ 1 ⊆ L.run ⁻¹' X.trace := by
      rw [← closure_Ico a3.ne]
      exact closure_minimal hon (hX.preimage (N17_2Window.continuous_run L))
    exact image_subset_iff.2 h4

end IGBlueprint.Lib.N78_Msm
