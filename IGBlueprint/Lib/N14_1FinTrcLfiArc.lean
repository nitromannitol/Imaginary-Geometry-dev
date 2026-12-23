import IGBlueprint.Lib.N43_2FinCut
import IGBlueprint.Lib.N43_4FinLop

/-!
# Completions of a left record, part 1: arcs in open sets of the plane

**`arc_open`**: two different points of one component of an open set of the plane are the ends of an arc in this set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcLfi
open IGBlueprint.Lib.N28_2P5 (arcFrom_seg)
open InteractingSLE.Foundations.ThetaCurve (IsArcFrom arc)

variable {O : Set ℂ} {b y z : ℂ}

/-- An arc in `O` from `b` to `y`, or `y = b`. -/
def Reach (O : Set ℂ) (b y : ℂ) : Prop := y = b ∨ ∃ w, IsArcFrom w b y ∧ arc w ⊆ O

theorem exists_segment {p q : ℂ} (h : p ≠ q) : ∃ w, IsArcFrom w p q ∧ arc w = segment ℝ p q := by
  refine ⟨fun t => p + (t : ℂ) * (q - p), ⟨?_, fun s _ t _ e => ?_, ?_, ?_⟩, ?_⟩
  · exact (by fun_prop : Continuous fun t : ℝ => p + (t : ℂ) * (q - p)).continuousOn
  · have h1 : (s : ℂ) * (q - p) = (t : ℂ) * (q - p) := add_left_cancel e
    exact Complex.ofReal_injective (mul_right_cancel₀ (sub_ne_zero.2 h.symm) h1)
  · simp
  · simp
  · rw [segment_eq_image']
    refine image_congr fun t _ => ?_
    show _ = p + t • (q - p)
    rw [Complex.real_smul]

/-- One more straight step. -/
theorem Reach.step (h : Reach O b y) {r : ℝ} (hb : ball y r ⊆ O) (hz : z ∈ ball y r) : Reach O b z := by
  have hr : 0 < r := dist_nonneg.trans_lt hz
  have hseg : ∀ p ∈ ball y r, segment ℝ p z ⊆ O := fun p hp => ((convex_ball y r).segment_subset hp hz).trans hb
  by_cases hzb : z = b
  · exact Or.inl hzb
  rcases h with rfl | ⟨w, hw, hwO⟩
  · obtain ⟨w, h1, h2⟩ := exists_segment (Ne.symm hzb)
    exact Or.inr ⟨w, h1, h2 ▸ hseg _ (mem_ball_self hr)⟩
  set L := segment ℝ y z with hL
  have hLc : IsClosed L := by rw [hL, segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed
  set A : Set ℝ := Icc 0 1 ∩ w ⁻¹' L with hA
  have hAc : IsClosed A := hw.1.preimage_isClosed_of_isClosed isClosed_Icc hLc
  have h1A : (1 : ℝ) ∈ A := ⟨⟨zero_le_one, le_rfl⟩, by show w 1 ∈ L; rw [hw.2.2.2]; exact left_mem_segment _ _ _⟩
  have hbd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  have h0 : sInf A ∈ A := hAc.csInf_mem ⟨1, h1A⟩ hbd
  set t₀ := sInf A
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1, t < t₀ → w t ∉ L := fun t ht h1 h2 => absurd (csInf_le hbd ⟨ht, h2⟩) (not_le.2 h1)
  have hmO : segment ℝ (w t₀) z ⊆ L := (convex_segment y z).segment_subset h0.2 (right_mem_segment _ _ _)
  have hLO : L ⊆ O := hseg _ (mem_ball_self hr)
  rcases h0.1.1.eq_or_lt with h1 | h1
  · have e : w t₀ = b := by rw [← h1, hw.2.2.1]
    obtain ⟨u, h2, h3⟩ := exists_segment (Ne.symm hzb)
    exact Or.inr ⟨u, h2, h3 ▸ e ▸ hmO.trans hLO⟩
  obtain ⟨u, hu, hu'⟩ := N43_4Fin.arc_piece hw.1 hw.2.1 (a := 0) (b := t₀) ⟨le_rfl, zero_le_one⟩ h0.1 h1.ne
  rw [uIcc_of_le h1.le] at hu'
  rw [hw.2.2.1] at hu
  have huO : arc u ⊆ O := by
    rw [hu']; exact (image_mono (Icc_subset_Icc le_rfl h0.1.2)).trans hwO
  by_cases hm : w t₀ = z
  · exact Or.inr ⟨u, hm ▸ hu, huO⟩
  obtain ⟨v, hv, hv'⟩ := exists_segment hm
  obtain ⟨c, h2, h3⟩ := N43_2Fin.glue hu hv (by
    rw [hu', hv']
    rintro _ ⟨⟨t, ht, rfl⟩, h4⟩
    rcases ht.2.eq_or_lt with h5 | h5
    · rw [h5]; rfl
    · exact absurd (hmO h4) (hlt t ⟨ht.1, ht.2.trans h0.1.2⟩ h5))
  exact Or.inr ⟨c, h2, by rw [h3]; exact union_subset huO (hv' ▸ hmO.trans hLO)⟩

/-- **Arcs in an open set.** -/
theorem arc_open (hO : IsOpen O) (hy : y ∈ connectedComponentIn O b) (hne : y ≠ b) : ∃ w, IsArcFrom w b y ∧ arc w ⊆ O := by
  have hbO : b ∈ O := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hy; exact hy
  set A := {q | q ∈ O ∧ Reach O b q}
  have hA : IsOpen A := by
    refine Metric.isOpen_iff.2 fun q hq => ?_
    obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hO q hq.1
    exact ⟨r, hr, fun p hp => ⟨h1 hp, hq.2.step h1 hp⟩⟩
  have hB : IsOpen (O \ A) := by
    refine Metric.isOpen_iff.2 fun q hq => ?_
    obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hO q hq.1
    refine ⟨r / 2, half_pos hr, fun p hp => ⟨h1 (ball_subset_ball (by linarith) hp), fun h2 => hq.2 ⟨hq.1, ?_⟩⟩⟩
    refine h2.2.step (r := r / 2) (fun u hu => h1 ?_) (by rw [mem_ball, dist_comm]; exact hp)
    rw [mem_ball] at hu hp ⊢
    linarith [dist_triangle u p q]
  have h1 := isPreconnected_connectedComponentIn (x := b) (F := O) |>.subset_left_of_subset_union hA hB
    (disjoint_left.2 fun p h1 h2 => h2.2 h1) (fun p hp => by
      by_cases h : p ∈ A
      · exact Or.inl h
      · exact Or.inr ⟨connectedComponentIn_subset _ _ hp, h⟩) ⟨b, mem_connectedComponentIn hbO, hbO, Or.inl rfl⟩
  exact (h1 hy).2.resolve_left hne

end IGBlueprint.Lib.N14_1FinTrcLfi
