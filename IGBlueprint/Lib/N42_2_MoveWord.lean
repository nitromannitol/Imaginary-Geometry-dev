import IGBlueprint.Lib.N42_2_MoveLaw
import IGBlueprint.Lib.N72_10Scalar

/-! Node 42.2, the moved word: the word that fits the translated outer wall data. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

/-- Piecewise constant data that agree off a finite set agree off their changes. -/
theorem value_eq422 {b b' : Steps} (hb : b.valid) (hb' : b'.valid) (F : Finset ℝ)
    (h : ∀ y ∉ F, b.value y = b'.value y) (y : ℝ) (hy : y ∉ b.changes) (hy' : y ∉ b'.changes) :
    b.value y = b'.value y := by
  have hF : ∀ᶠ z in 𝓝[≠] y, z ∉ F := by
    have hcl : IsClosed ((F.erase y : Finset ℝ) : Set ℝ) := (F.erase y).finite_toSet.isClosed
    have hy0 : y ∉ ((F.erase y : Finset ℝ) : Set ℝ) := by simp
    filter_upwards [nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hy0),
      self_mem_nhdsWithin] with z hz hne
    intro hzF
    exact hz (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hzF⟩))
  obtain ⟨z, hz, h1, h2⟩ := (hF.and (((hb y hy).filter_mono nhdsWithin_le_nhds).and
    ((hb' y hy').filter_mono nhdsWithin_le_nhds))).exists
  rw [← h1, ← h2]
  exact h z hz

/-- Changing the target at `r` translates the outer wall data by `-1/r`. -/
theorem outer_retarget422 (K : ℝ) (w : Word) (hK : 0 < K) (hw : w.ordered) (r : ℝ) (hr : r ≠ 0) :
    ∃ F : Finset ℝ, ∀ y ∉ F,
      ((w.retarget K r).outerSteps K).value y = (w.outerSteps K).value (y - r⁻¹) := by
  let M1 := N7_1H.marksF (w.swap.positiveTarget K (-r))
  refine ⟨insert 0 (insert r⁻¹ (M1.image (fun m => m⁻¹) ∪
    (N7_1H.marksF w).image (fun m => r⁻¹ - m⁻¹))), fun y hy => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy
  obtain ⟨hy0, hyr, h1, h2⟩ := hy
  have hu : y - r⁻¹ ≠ 0 := sub_ne_zero.2 hyr
  have hz : -y⁻¹ ≠ -r := fun h => hyr (by rw [← neg_injective h, inv_inv])
  have hm1 : -(-y⁻¹) ∉ M1 := fun h =>
    h1 (Finset.mem_image.2 ⟨y⁻¹, by rwa [neg_neg] at h, inv_inv y⟩)
  have hry : r * y - 1 ≠ 0 := fun h => hyr (by
    field_simp
    linarith)
  have hsum : r + -y⁻¹ = r * (y - r⁻¹) / y := by
    field_simp
    ring
  have hratio : r * -y⁻¹ / (r + -y⁻¹) = -(y - r⁻¹)⁻¹ := by
    rw [hsum]
    field_simp
  have hm2 : r * -y⁻¹ / (r + -y⁻¹) ∉ N7_1H.marksF w := fun h => by
    rw [hratio] at h
    refine h2 (Finset.mem_image.2 ⟨_, h, ?_⟩)
    rw [inv_neg, inv_inv]
    ring
  have key := N35_3.heights_retarget hw hK hr hz hm1 hm2
  rw [hratio] at key
  have hturn : chi K * N35_3.turnAt r (-y⁻¹) + (if y - r⁻¹ < 0 then -(π * chi K) else π * chi K)
      = if y < 0 then -(π * chi K) else π * chi K := by
    have hs : -y⁻¹ + r = r * (y - r⁻¹) / y := by rw [add_comm, hsum]
    unfold N35_3.turnAt
    rw [hs]
    rcases lt_or_gt_of_ne hr with hr' | hr'
    · have hi : r⁻¹ < 0 := inv_lt_zero.2 hr'
      rcases lt_or_gt_of_ne hy0 with hy' | hy'
      · rcases lt_or_gt_of_ne hu with hu' | hu'
        · have : r * (y - r⁻¹) / y < 0 :=
            div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hr' hu') hy'
          rw [if_pos this, if_pos hr', if_pos hu', if_pos hy']
          ring
        · have : 0 < r * (y - r⁻¹) / y :=
            div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hr' hu') hy'
          rw [if_neg (not_lt.2 this.le), if_pos hr', if_neg (not_lt.2 hu'.le), if_pos hy']
          ring
      · have hu' : 0 < y - r⁻¹ := by linarith
        have : r * (y - r⁻¹) / y < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr' hu') hy'
        rw [if_pos this, if_pos hr', if_neg (not_lt.2 hu'.le), if_neg (not_lt.2 hy'.le)]
        ring
    · have hi : 0 < r⁻¹ := inv_pos.2 hr'
      rcases lt_or_gt_of_ne hy0 with hy' | hy'
      · have hu' : y - r⁻¹ < 0 := by linarith
        have : 0 < r * (y - r⁻¹) / y :=
          div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr' hu') hy'
        rw [if_neg (not_lt.2 this.le), if_neg (not_lt.2 hr'.le), if_pos hu', if_pos hy']
        ring
      · rcases lt_or_gt_of_ne hu with hu' | hu'
        · have : r * (y - r⁻¹) / y < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr' hu') hy'
          rw [if_pos this, if_neg (not_lt.2 hr'.le), if_pos hu', if_neg (not_lt.2 hy'.le)]
          ring
        · have : 0 < r * (y - r⁻¹) / y := div_pos (mul_pos hr' hu') hy'
          rw [if_neg (not_lt.2 this.le), if_neg (not_lt.2 hr'.le), if_neg (not_lt.2 hu'.le),
            if_neg (not_lt.2 hy'.le)]
          ring
  have hc : -π * chi (dual K) = π * chi K := by
    rw [N72_10.chi_dual_eq_neg hK]
    ring
  show -(w.retarget K r).heights K (-y⁻¹) + (if y < 0 then -(-π * chi (dual K))
      else -π * chi (dual K))
    = -w.heights K (-(y - r⁻¹)⁻¹) + (if y - r⁻¹ < 0 then -(-π * chi (dual K))
      else -π * chi (dual K))
  rw [hc, key, ← hturn]
  ring

/-- The word of the move statement. -/
theorem move422_word (K : ℝ) (w : Word) (e : Sph) (x : ℝ) (hK : 4 < K) (hw : w.legal)
    (he : e ∈ frontier half) (hne : e ≠ pt 0) (hr : e ≠ pole ∨ x ≠ 0 → w.branching K) :
    ∃ v : Word, Fits422 K v (M422 K w e x) := by
  have hK0 : 0 < K := by linarith
  have hMv : (M422 K w e x).valid :=
    moved_valid422 _ x (exchange_valid422 _ _ (wallData_valid422 K _))
  have houter : ∀ v : Word, (v.outerSteps K).valid := fun v =>
    exchange_valid422 _ _ (wallData_valid422 K v)
  have base : ∃ s : ℝ, (s ≠ 0 → w.branching K) ∧ ∃ F : Finset ℝ, ∀ y ∉ F,
      (M422 K w e x).value y = (w.outerSteps K).value (y + s) := by
    by_cases hp : e = pole
    · refine ⟨x, fun h => hr (Or.inr h), ∅, fun y _ => ?_⟩
      show ((Base422 K w e).outerSteps K).value (y + x) = _
      rw [show Base422 K w e = w from if_pos hp]
    · obtain h | ⟨r, rfl⟩ := N17_2Far.frontier_half_cases he
      · exact absurd h hp
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hne (by norm_num)
      obtain ⟨F, hF⟩ := outer_retarget422 K w hK0 hw.1 r hr0
      refine ⟨x - r⁻¹, fun _ => hr (Or.inl hp), F.image (fun m => m - x), fun y hy => ?_⟩
      have hyx : y + x ∉ F := fun h =>
        hy (Finset.mem_image.2 ⟨y + x, h, add_sub_cancel_right y x⟩)
      show ((Base422 K w (pt (r : ℂ))).outerSteps K).value (y + x) = _
      rw [show Base422 K w (pt (r : ℂ)) = w.retarget K r from (if_neg hp).trans rfl, hF _ hyx,
        add_sub_assoc]
  obtain ⟨s, hs, F, hF⟩ := base
  by_cases hs0 : s = 0
  · refine ⟨w, hw, hMv, fun y hy hy' => ?_⟩
    refine value_eq422 hMv (houter w) F (fun z hz => ?_) y hy hy'
    rw [hF z hz, hs0, add_zero]
  have hr' : -s⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hs0)
  have hb := hs hs0
  obtain ⟨G, hG⟩ := outer_retarget422 K w hK0 hw.1 (-s⁻¹) hr'
  refine ⟨w.retarget K (-s⁻¹), legal_retarget422 K w hK hb _ hr', hMv, fun y hy hy' => ?_⟩
  refine value_eq422 hMv (houter _) (F ∪ G) (fun z hz => ?_) y hy hy'
  rw [Finset.mem_union, not_or] at hz
  rw [hF z hz.1, hG z hz.2, inv_neg, inv_inv, sub_neg_eq_add]

end IGBlueprint.Lib.N42_2
