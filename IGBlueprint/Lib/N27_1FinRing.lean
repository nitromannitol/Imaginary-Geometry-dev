import IGBlueprint.Lib.N27_1FinCorr
import IGBlueprint.Lib.N27_1FinBank
import IGBlueprint.Lib.N24_1FinDir
import IGBlueprint.Lib.N74_1Cross
import IGBlueprint.Lib.N74_1Jordan

/-!
# Node 27.1: the ring domain outside a small hull

`physB` is the half-disk `H ∩ B(0,2)` seen from the seed `i`. For a hull `K` inside the closed disk
of radius one half, the part of the exterior of `K` inside `physB` is a ring domain in the
uniformizing disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

/-- `H ∩ B(0,2)` with the seed `i` moved to the origin. -/
def physB : Set ℂ := {z | -1 < z.im ∧ ‖z + Complex.I‖ < 2}

theorem isOpen_physB : IsOpen physB :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)

theorem convex_physB : Convex ℝ physB := by
  have h1 : Convex ℝ {z : ℂ | -1 < z.im} :=
    (convex_Ioi (-1 : ℝ)).is_linear_preimage Complex.imLm.isLinear
  have h2 : {z : ℂ | ‖z + Complex.I‖ < 2} = ball (-Complex.I) 2 := by
    ext z; rw [mem_ball, dist_eq_norm, sub_neg_eq_add]; rfl
  show Convex ℝ ({z : ℂ | -1 < z.im} ∩ {z : ℂ | ‖z + Complex.I‖ < 2})
  rw [h2]; exact h1.inter (convex_ball _ _)

theorem small_mem_physB {z : ℂ} (hz : ‖z‖ < 1) : z ∈ physB := by
  constructor
  · have := (abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)).1
    exact this
  · calc ‖z + Complex.I‖ ≤ ‖z‖ + ‖Complex.I‖ := norm_add_le _ _
      _ < 2 := by rw [Complex.norm_I]; linarith

theorem norm_of_mem_physB {z : ℂ} (hz : z ∈ physB) : ‖z‖ < 3 := by
  have h1 := hz.2
  calc ‖z‖ = ‖z + Complex.I - Complex.I‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖z + Complex.I‖ + ‖Complex.I‖ := norm_sub_le _ _
    _ < 3 := by rw [Complex.norm_I]; linarith

section Hull

variable {K : Set ℂ} (h : Hull K) (hK : K ⊆ closedBall 0 (1 / 2))
include h hK

theorem ext_of_far {z : ℂ} (hz : 1 / 2 < ‖z‖) : z ∈ ext K := by
  have hS : IsPreconnected (closedBall (0 : ℂ) (1 / 2))ᶜ := N74_1Cross.isPreconnected_compl_closedBall _ (by norm_num)
  have hSK : (closedBall (0 : ℂ) (1 / 2))ᶜ ⊆ Kᶜ := compl_subset_compl.2 hK
  have hfar : ∀ᶠ w : ℂ in cocompact ℂ, w ∈ (closedBall (0 : ℂ) (1 / 2))ᶜ :=
    (isCompact_closedBall _ _).compl_mem_cocompact
  obtain ⟨w, hw1, hw2⟩ := (h.ext_cocompact.and hfar).exists
  have hP : IsPreconnected (pt '' (closedBall (0 : ℂ) (1 / 2))ᶜ) :=
    hS.image _ OnePoint.continuous_coe.continuousOn
  have hsub : pt '' (closedBall (0 : ℂ) (1 / 2))ᶜ ⊆ (pt '' K)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    rw [OnePoint.coe_injective he] at hv
    exact hSK hu hv
  have hw1' : pt w ∈ connectedComponentIn (pt '' K)ᶜ pole := hw1
  have h3 := hP.subset_connectedComponentIn (mem_image_of_mem pt hw2) hsub
  rw [← connectedComponentIn_eq hw1'] at h3
  exact h3 (mem_image_of_mem pt (by simpa using hz : z ∈ (closedBall (0 : ℂ) (1 / 2))ᶜ))

/-- The part of the exterior inside the half-disk is connected. -/
theorem preconnected_ext_physB : IsPreconnected (ext K ∩ physB) := by
  let ρ : ℂ → ℂ := fun z => ((3 / 4 / max (3 / 4) ‖z‖ : ℝ) : ℂ) * z
  have hmax : ∀ z : ℂ, (0 : ℝ) < max (3 / 4) ‖z‖ := fun z => lt_max_of_lt_left (by norm_num)
  have hρ : Continuous ρ := by
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_id
    exact continuous_const.div (continuous_const.max continuous_norm) fun z => (hmax z).ne'
  have hin : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ρ z = z := fun z hz => by
    show ((3 / 4 / max (3 / 4) ‖z‖ : ℝ) : ℂ) * z = z
    rw [max_eq_left hz]; norm_num
  have hout : ∀ z : ℂ, 3 / 4 < ‖z‖ → ‖ρ z‖ = 3 / 4 := fun z hz => by
    show ‖((3 / 4 / max (3 / 4) ‖z‖ : ℝ) : ℂ) * z‖ = 3 / 4
    have hz0 : 0 < ‖z‖ := by linarith
    rw [max_eq_right hz.le, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hρe : ∀ z ∈ ext K, ρ z ∈ ext K ∩ physB := fun z hz => by
    rcases le_or_gt ‖z‖ (3 / 4) with h1 | h1
    · rw [hin z h1]; exact ⟨hz, small_mem_physB (by linarith)⟩
    · have h2 := hout z h1
      exact ⟨ext_of_far h hK (by rw [h2]; norm_num), small_mem_physB (by rw [h2]; norm_num)⟩
  have hext : IsPreconnected (ext K) := by
    rw [← h.F_image]
    refine IsPreconnected.image ?_ _ h.F_diff.continuousOn
    exact N74_1Jordan.isPreconnected_punctured one_pos
  have hS : IsPreconnected (ρ '' ext K) := hext.image _ hρ.continuousOn
  have h34 : ((3 / 4 : ℝ) : ℂ) ∈ ext K := ext_of_far h hK (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num)
  refine isPreconnected_of_forall (((3 / 4 : ℝ) : ℂ)) fun z hz => ?_
  have hseg : segment ℝ (ρ z) z ⊆ ext K ∩ physB := by
    rcases le_or_gt ‖z‖ (3 / 4) with h1 | h1
    · rw [hin z h1, segment_same]; exact singleton_subset_iff.2 hz
    · intro w hw
      refine ⟨?_, convex_physB.segment_subset (hρe z hz.1).2 hz.2 hw⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
      have hz0 : 0 < ‖z‖ := by linarith
      have e : a • ρ z + b • z = ((a * (3 / 4 / ‖z‖) + b : ℝ) : ℂ) * z := by
        show a • (((3 / 4 / max (3 / 4) ‖z‖ : ℝ) : ℂ) * z) + b • z = _
        rw [max_eq_right h1.le, Complex.real_smul, Complex.real_smul]; push_cast; ring
      refine ext_of_far h hK ?_
      have hc : 0 ≤ a * (3 / 4 / ‖z‖) + b := by positivity
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, add_mul, mul_assoc,
        div_mul_cancel₀ _ hz0.ne']
      nlinarith
  refine ⟨ρ '' ext K ∪ segment ℝ (ρ z) z, union_subset ?_ hseg, Or.inl ⟨_, h34, hin _ ?_⟩,
    Or.inr (right_mem_segment ℝ _ _), ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact hρe w hw
  · rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  · exact IsPreconnected.union (ρ z) (mem_image_of_mem ρ hz.1) (left_mem_segment ℝ _ _) hS
      (convex_segment _ _).isPreconnected

/-- The removed set in the uniformizing disk. -/
theorem disc_ring : let L := {w : ℂ | ‖w‖ ≤ 1 ∧ (w = 0 ∨ F K w ∉ physB)}
    L ⊆ ball 0 1 ∧ IsCompact L ∧ IsConnected L ∧ IsPreconnected (ball 0 1 \ L) := by
  intro L
  have hKB : K ⊆ physB := fun z hz => small_mem_physB (by
    have := mem_closedBall_zero_iff.1 (hK hz); linarith)
  have h1 : L ⊆ ball 0 1 := fun w hw => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne hw.1 fun e => ?_
    rcases hw.2 with h0 | h0
    · rw [h0, norm_zero] at e; exact zero_ne_one e
    · exact h0 (hKB (h.F_circle e))
  have hmem : ∀ w, ‖w‖ ≤ 1 → w ∉ L → w ≠ 0 ∧ F K w ∈ physB := fun w hw hL => by
    constructor
    · exact fun h0 => hL ⟨hw, Or.inl h0⟩
    · by_contra h0; exact hL ⟨hw, Or.inr h0⟩
  have hD : ball 0 1 \ L = J K '' (ext K ∩ physB) := by
    ext w
    constructor
    · rintro ⟨hw, hL⟩
      have hw1 := mem_ball_zero_iff.1 hw
      obtain ⟨h0, hB⟩ := hmem w hw1.le hL
      have hp := mem_punc.2 ⟨hw1, h0⟩
      exact ⟨F K w, ⟨h.F_mem hp, hB⟩, h.J_F hp⟩
    · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
      have hp := h.J_mem hz
      refine ⟨hp.1, fun hL => hL.2.elim hp.2 fun h0 => h0 ?_⟩
      rw [h.F_J hz]; exact hB
  have hc2 : IsPreconnected (ball 0 1 \ L) := by
    rw [hD]
    exact (preconnected_ext_physB h hK).image _ (h.J_diff.continuousOn.mono inter_subset_left)
  -- closedness
  have hcl : IsClosed L := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro w hw
    rcases lt_or_ge 1 ‖w‖ with h2 | h2
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with v hv hL
      exact absurd hL.1 (not_le.2 hv)
    · obtain ⟨h0, hB⟩ := hmem w h2 hw
      have h3 := (h.F_cont w ⟨mem_closedBall_zero_iff.2 h2, h0⟩).preimage_mem_nhdsWithin
        (isOpen_physB.mem_nhds hB)
      rw [mem_nhdsWithin_iff_eventually] at h3
      filter_upwards [h3, isOpen_ne.mem_nhds h0] with v hv hv0 hL
      exact hL.2.elim hv0 fun h4 => h4 (hv ⟨mem_closedBall_zero_iff.2 hL.1, hv0⟩)
  have hc : IsCompact L := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hcl fun w hw =>
    mem_closedBall_zero_iff.2 hw.1
  refine ⟨h1, hc, ?_, hc2⟩
  -- connectedness of the removed set
  have hBc : IsPreconnected physBᶜ := by
    have hS : IsPreconnected (closedBall (0 : ℂ) 3)ᶜ := N74_1Cross.isPreconnected_compl_closedBall _ (by norm_num)
    have hSB : (closedBall (0 : ℂ) 3)ᶜ ⊆ physBᶜ := fun z hz hB => by
      have := norm_of_mem_physB hB
      simp at hz; linarith
    have h0 : (0 : ℂ) ∈ physB := small_mem_physB (by simp)
    refine isPreconnected_of_forall ((4 : ℝ) : ℂ) fun z hz => ?_
    have hz0 : z ≠ 0 := fun e => hz (e ▸ h0)
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    let R : Set ℂ := (fun t : ℝ => (t : ℂ) * z) '' Ici 1
    have hR : IsPreconnected R := isPreconnected_Ici.image _ (by fun_prop)
    have hRB : R ⊆ physBᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hB
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
      apply hz
      have h5 : z ∈ segment ℝ (0 : ℂ) ((t : ℂ) * z) := ⟨1 - t⁻¹, t⁻¹,
        sub_nonneg.2 (inv_le_one_of_one_le₀ ht), (inv_pos.2 ht0).le, by ring, by
          have h6 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
          rw [smul_zero, zero_add, Complex.real_smul]
          push_cast
          rw [← mul_assoc, inv_mul_cancel₀ h6, one_mul]⟩
      exact convex_physB.segment_subset h0 hB h5
    refine ⟨(closedBall (0 : ℂ) 3)ᶜ ∪ R, union_subset hSB hRB, Or.inl ?_,
      Or.inr ⟨1, mem_Ici.2 le_rfl, by simp⟩, ?_⟩
    · simp only [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real]; norm_num
    · refine IsPreconnected.union (((max 1 (4 / ‖z‖) : ℝ) : ℂ) * z) ?_
        ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩ hS hR
      simp only [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, not_le]
      rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      calc (3 : ℝ) < 4 / ‖z‖ * ‖z‖ := by rw [div_mul_cancel₀ _ hzn.ne']; norm_num
        _ ≤ max 1 (4 / ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hzn.le
  have hBe : physBᶜ ⊆ ext K := fun z hz => ext_of_far h hK (by
    by_contra h2
    exact hz (small_mem_physB (by linarith [not_lt.1 h2])))
  have hI : IsPreconnected (J K '' physBᶜ) := hBc.image _ (h.J_diff.continuousOn.mono hBe)
  have hLe : L = insert 0 (J K '' physBᶜ) := by
    ext w
    constructor
    · rintro ⟨hw, h0 | hB⟩
      · exact Or.inl h0
      · rcases eq_or_ne w 0 with h0 | h0
        · exact Or.inl h0
        · have hp := mem_punc.2 ⟨mem_ball_zero_iff.1 (h1 ⟨hw, Or.inr hB⟩), h0⟩
          exact Or.inr ⟨F K w, hB, h.J_F hp⟩
    · rintro (h0 | ⟨z, hz, rfl⟩)
      · rw [h0]; exact ⟨by simp, Or.inl rfl⟩
      · have hp := h.J_mem (hBe hz)
        refine ⟨(mem_ball_zero_iff.1 hp.1).le, Or.inr ?_⟩
        rw [h.F_J (hBe hz)]; exact hz
  rw [hLe]
  refine ⟨⟨0, mem_insert _ _⟩, hI.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)⟩
  have hfar : ∀ᶠ z : ℂ in cocompact ℂ, z ∈ physBᶜ := by
    filter_upwards [(isCompact_closedBall (0 : ℂ) 3).compl_mem_cocompact] with z hz hB
    have := norm_of_mem_physB hB
    simp at hz; linarith
  exact mem_closure_of_tendsto h.J_tendsto_inf (hfar.mono fun z hz => mem_image_of_mem _ hz)

end Hull

end IGBlueprint.Lib.N27_1Fin
