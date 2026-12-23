import IGBlueprint.Lib.N62_6FinWal

/-!
# Node 62.6: a path inside an arc

`arc_in_arc`: an injective path whose points at rational times lie on a simple curve, and which begins where this curve begins, runs along an initial part of it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

variable {γ : ℝ → Sph} {L : Curve}

/-- A closed condition holds at all times if it holds at the rational times before the end. -/
theorem rat_closed {K : Set Sph} (hK : IsClosed K) (hγ : ContinuousOn γ (Icc 0 1)) (h : ∀ q : ℚ, (q:ℝ) ∈ Ico (0:ℝ) 1 → γ q ∈ K) : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ K := by
  intro s hs
  by_contra hn
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ s hs) (hK.isOpen_compl.mem_nhds hn))
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn (show max 0 (s - δ) < min 1 (s + δ) by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨one_pos, by linarith [hs.1]⟩, by linarith [hs.2], by linarith⟩)
  obtain ⟨h5, h6⟩ := max_lt_iff.1 h3
  obtain ⟨h7, h8⟩ := lt_min_iff.1 h4
  exact h2 (a := (q:ℝ)) ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩, h5.le, h7.le⟩ (h q ⟨h5.le, h7⟩)

/-- **A path inside an arc.** -/
theorem arc_in_arc (hL : L.Simple) (hγ : ContinuousOn γ (Icc 0 1)) (iγ : InjOn γ (Icc 0 1)) (h0 : γ 0 = L.run 0) (h : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ L.trace) :
    ∃ τ ∈ Ioc (0:ℝ) 1, Lk γ L.run 0 0 1 τ := by
  choose! κ hκ hκ' using fun s (hs : s ∈ Icc (0:ℝ) 1) => (h s hs : ∃ u ∈ unitInterval, L.run u = γ s)
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have k0 : κ 0 = 0 := hL (hκ 0 h01) h01 ((hκ' 0 h01).trans h0)
  have cκ : ContinuousOn κ (Icc 0 1) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    have h1 : IsCompact (L.run '' (C ∩ Icc 0 1)) := (isCompact_Icc.inter_left hC).image_of_continuousOn ((N1_2.continuousOn_run L).mono inter_subset_right)
    obtain ⟨V, hV, h2⟩ := continuousOn_iff_isClosed.1 hγ _ h1.isClosed
    refine ⟨V, hV, ?_⟩
    rw [← h2]
    ext s
    constructor
    · rintro ⟨h3, hs⟩; exact ⟨⟨κ s, ⟨h3, hκ s hs⟩, hκ' s hs⟩, hs⟩
    · rintro ⟨⟨u, ⟨h3, hu⟩, h4⟩, hs⟩
      have : u = κ s := hL hu (hκ s hs) (h4.trans (hκ' s hs).symm)
      exact ⟨by rw [mem_preimage, ← this]; exact h3, hs⟩
  have iκ : InjOn κ (Icc 0 1) := fun a ha b hb e => iγ ha hb (by rw [← hκ' a ha, ← hκ' b hb, e])
  have k1 : 0 < κ 1 := lt_of_le_of_ne (hκ 1 h11).1 fun e => one_ne_zero (iκ h11 h01 (by rw [k0, ← e]))
  have mκ : StrictMonoOn κ (Icc 0 1) := cκ.strictMonoOn_of_injOn_Icc zero_le_one (by rw [k0]; exact k1.le) iκ
  have im : κ '' Icc 0 1 = Icc 0 (κ 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨(hκ s hs).1, mκ.monotoneOn hs h11 hs.2⟩
    · have := intermediate_value_Icc zero_le_one cκ; rwa [k0] at this
  refine ⟨κ 1, ⟨k1, (hκ 1 h11).2⟩, zero_le_one, k1.le, h0, (hκ' 1 h11).symm, ?_⟩
  rw [← im, image_image]
  exact image_congr fun s hs => (hκ' s hs).symm

end IGBlueprint.Lib.N62_6Fin
