import IGBlueprint.Lib.N79_1FedNbr

/-!
# `DoorMarks` of node 79.1: contacts of the lifted tips with their turns

`back_times`: the times of a connected set of tips are connected. `free_time`: in each interval of time there is a tip in the open half-plane which is on no other
turn of the path up to the time `B`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPdm

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {r : Radial} {T : ℝ≥0 → ℂ} {B : ℝ≥0}

/-- The times of a connected set of points of an arc. -/
theorem back_times (hc : Continuous T) (hi : Function.Injective T) {C : Set ℂ} (hC : IsPreconnected C) (h : C ⊆ T '' Icc 0 B) :
    IsPreconnected (Icc 0 B ∩ T ⁻¹' C) := by
  have hcl : IsClosedMap fun u : Icc (0 : ℝ≥0) B => T u := (hc.comp continuous_subtype_val).isClosedMap
  have h1 : IsPreconnected ((fun u : Icc (0 : ℝ≥0) B => T u) ⁻¹' C) :=
    hC.preimage_of_isClosedMap (fun a b e => Subtype.ext (hi e)) hcl fun z hz => by
      obtain ⟨u, hu, e⟩ := h hz; exact ⟨⟨u, hu⟩, e⟩
  have h2 := h1.image _ continuous_subtype_val.continuousOn
  have e : Subtype.val '' ((fun u : Icc (0 : ℝ≥0) B => T u) ⁻¹' C) = Icc 0 B ∩ T ⁻¹' C := Subtype.image_preimage_coe (Icc (0 : ℝ≥0) B) (T ⁻¹' C)
  rwa [e] at h2

/-- A tip inside the disk is inside the half-plane. -/
theorem im_pos {W : Angle} (hA : AllGen W) {v : ℝ≥0} (h : ‖radialTip W v‖ < 1) : 0 < (radialCoverTip W v).im := by
  refine (N23_1.radialCoverTip_im_nonneg hA.cont (hA.gen0 v)).lt_of_ne fun h1 => ?_
  rw [← N23_1.radialCoverTip_exp hA.cont (hA.gen0 v), Complex.norm_exp] at h
  have : (Complex.I * radialCoverTip W v).re = 0 := by simp only [Complex.mul_re, Complex.I_re, Complex.I_im]; rw [← h1]; simp
  rw [this, Real.exp_zero] at h
  exact lt_irrefl _ h

theorem turn_ne {m : ℤ} (hm : m ≠ 0) (z : ℂ) : z ≠ z + m * (2 * π) := fun e => by
  have h : (m : ℂ) * (2 * π) = 0 := by linear_combination -e
  rcases mul_eq_zero.1 h with h1 | h1
  · exact hm (by exact_mod_cast h1)
  · have : (2 * π : ℝ) = 0 := by exact_mod_cast h1
    exact Real.two_pi_pos.ne' this

/-- After a contact with an earlier turn the path leaves this turn. -/
theorem no_run (hA : AllGen r.W) (hc : Continuous (radialCoverTip r.W)) (hi : Function.Injective (radialCoverTip r.W)) {m : ℤ} {a b v u : ℝ≥0}
    (hv : v ∈ Ioo a b) (hu : u < v) (e : radialCoverTip r.W v = radialCoverTip r.W u + m * (2 * π))
    (h : ∀ w ∈ Ioo a b, ∃ u ≤ B, radialCoverTip r.W w = radialCoverTip r.W u + m * (2 * π)) : False := by
  obtain ⟨c, huc, hcv⟩ := exists_between hu
  have hK : IsClosed ((fun u => radialCoverTip r.W u + m * (2 * π)) '' Icc c B) := (isCompact_Icc.image (by fun_prop)).isClosed
  have h1 : radialCoverTip r.W v ∉ (fun u => radialCoverTip r.W u + m * (2 * π)) '' Icc c B := by
    rintro ⟨w, hw, e'⟩
    have := hi (add_right_cancel (e'.trans e))
    exact absurd hw.1 (not_le.2 (this ▸ huc))
  have h2 : ∀ᶠ w in 𝓝 v, radialCoverTip r.W w ∉ (fun u => radialCoverTip r.W u + m * (2 * π)) '' Icc c B :=
    hc.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds h1)
  obtain ⟨b', hb', hsub⟩ := exists_Ico_subset_of_mem_nhds h2 ⟨b, hv.2⟩
  obtain ⟨w, hw, hw1⟩ := N80_3Fin.Fol.tip_inside (N28_1Fin.allGen_shift hA v) (tsub_pos_of_lt (lt_min hb' hv.2))
  have hw2 : v + w < min b' b := by rw [add_comm]; exact lt_tsub_iff_right.1 hw.2
  have hvw : v < v + w := lt_add_of_pos_right _ hw.1
  obtain ⟨u', hu', e'⟩ := h (v + w) ⟨hv.1.trans hvw, hw2.trans_le (min_le_right _ _)⟩
  have h3 : u' < c := by
    by_contra hn
    exact hsub ⟨hvw.le, hw2.trans_le (min_le_left _ _)⟩ ⟨u', ⟨not_lt.1 hn, hu'⟩, e'.symm⟩
  have hS := N28_1Fin.allGen_shift hA v
  have hpos : 0 < (radialCoverTip (r.rest v).W w).im := im_pos hS hw1
  refine N23_1.radialCoverInv_interior_not_strand (s := v) hA.cont (fun t _ => hA.gen0 t) hpos m ⟨u', ⟨zero_le, (h3.trans hcv).le⟩, ?_⟩
  rw [← tip_step hA, e']; push_cast; ring

/-- **A free tip.** -/
theorem free_time (hA : AllGen r.W) (hc : Continuous (radialCoverTip r.W)) (hi : Function.Injective (radialCoverTip r.W)) {m : ℤ} (hm : m ≠ 0) {a b : ℝ≥0}
    (hab : a < b) : ∃ v ∈ Ioo a b, 0 < (radialCoverTip r.W v).im ∧ ∀ u ≤ B, radialCoverTip r.W v ≠ radialCoverTip r.W u + m * (2 * π) := by
  obtain ⟨v₀, hv₀, h0⟩ := N80_3Fin.Fol.tip_inside hA hab
  have hpos : 0 < (radialCoverTip r.W v₀).im := im_pos hA h0
  have h1 : ∀ᶠ v in 𝓝 v₀, 0 < (radialCoverTip r.W v).im := (Complex.continuous_im.comp hc).continuousAt.eventually (lt_mem_nhds hpos)
  obtain ⟨b₁, hb₁, hsub⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨b, hv₀.2⟩
  set b₂ := min b₁ b with hb₂
  have hv2 : v₀ < b₂ := lt_min hb₁ hv₀.2
  have hin : ∀ v ∈ Ioo v₀ b₂, v ∈ Ioo a b ∧ 0 < (radialCoverTip r.W v).im := fun v hv =>
    ⟨⟨hv₀.1.trans hv.1, hv.2.trans_le (min_le_right _ _)⟩, hsub ⟨hv.1.le, hv.2.trans_le (min_le_left _ _)⟩⟩
  by_contra hn
  push Not at hn
  have hall : ∀ v ∈ Ioo v₀ b₂, ∃ u ≤ B, radialCoverTip r.W v = radialCoverTip r.W u + m * (2 * π) := fun v hv => hn v (hin v hv).1 (hin v hv).2
  have later : ∀ v ∈ Ioo v₀ b₂, ∀ u, radialCoverTip r.W v = radialCoverTip r.W u + m * (2 * π) → v < u := fun v hv u e => by
    refine lt_of_le_of_ne (not_lt.1 fun h => no_run hA hc hi hv h e hall) fun h => ?_
    rw [← h] at e; exact turn_ne hm _ e
  obtain ⟨v₁, h1, h1'⟩ := exists_between hv2
  obtain ⟨v₂, h2, h2'⟩ := exists_between h1'
  have hsub2 : Icc v₁ v₂ ⊆ Ioo v₀ b₂ := fun v hv => ⟨h1.trans_le hv.1, hv.2.trans_lt h2'⟩
  set C : Set ℂ := (fun v => radialCoverTip r.W v - m * (2 * π)) '' Icc v₁ v₂ with hC
  have hCc : IsPreconnected C := isPreconnected_Icc.image _ (by fun_prop)
  have hCs : C ⊆ radialCoverTip r.W '' Icc 0 B := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, e⟩ := hall v (hsub2 hv)
    exact ⟨u, ⟨zero_le, hu⟩, by show _ = radialCoverTip r.W v - _; rw [e]; ring⟩
  have hP := back_times hc hi hCc hCs
  obtain ⟨u₁, k1, e1⟩ := hall v₁ (hsub2 ⟨le_rfl, h2.le⟩)
  obtain ⟨u₂, k2, e2⟩ := hall v₂ (hsub2 ⟨h2.le, le_rfl⟩)
  have m1 : u₁ ∈ Icc 0 B ∩ radialCoverTip r.W ⁻¹' C := ⟨⟨zero_le, k1⟩, v₁, ⟨le_rfl, h2.le⟩, by show radialCoverTip r.W v₁ - _ = _; rw [e1]; ring⟩
  have m2 : u₂ ∈ Icc 0 B ∩ radialCoverTip r.W ⁻¹' C := ⟨⟨zero_le, k2⟩, v₂, ⟨h2.le, le_rfl⟩, by show radialCoverTip r.W v₂ - _ = _; rw [e2]; ring⟩
  have hne : u₁ ≠ u₂ := fun h => h2.ne (hi (by rw [e1, e2, h]))
  obtain ⟨c, d, hcd, hI⟩ : ∃ c d, c < d ∧ Icc c d ⊆ Icc 0 B ∩ radialCoverTip r.W ⁻¹' C := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, h, hP.Icc_subset m1 m2⟩
    · exact ⟨_, _, h, hP.Icc_subset m2 m1⟩
  have hflip : ∀ u ∈ Ioo c d, ∃ v ∈ Icc v₁ v₂, radialCoverTip r.W u = radialCoverTip r.W v + (-m : ℤ) * (2 * π) := fun u hu => by
    obtain ⟨-, v, hv, e⟩ := hI (Ioo_subset_Icc_self hu)
    exact ⟨v, hv, by rw [← e]; push_cast; ring⟩
  obtain ⟨u, hu⟩ := exists_between hcd
  obtain ⟨v, hv, e⟩ := hflip u hu
  refine no_run (B := v₂) hA hc hi hu (later v (hsub2 hv) u (by rw [e]; push_cast; ring)) e fun w hw => ?_
  obtain ⟨v', hv', e'⟩ := hflip w hw
  exact ⟨v', hv'.2, e'⟩

end IGBlueprint.Lib.N79_1FedPdm
