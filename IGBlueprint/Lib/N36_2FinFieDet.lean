import IGBlueprint.Lib.N36_2FinFieGeo

/-!
# Node 36.2, step `FieldStep`: the contour from one disk and the order of the points off the disk

`order_in`: the block determines the order of the visits in the disk.
`det`: the past at `z`, the block, the order of the seeds off the disk and their order with respect to one point of the disk determine the
contour.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin.Fie

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N32_3Fin IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

variable {k : ℝ} {e e' e₁ e₁' : ℂ → PlaneRay} {S : Set ℂ} {c c₁ : Contour} {z v w u : ℂ} {l : Lens}

theorem run_end (hc : c ∈ Gd) : (c.side z .right).run 1 = pole := by
  rw [side_eq hc]
  show (Curve.ofRaw (rawArm z .right c)).finish = _
  rw [N4_3Rep.finish_ofRaw, rawArm_apply, ite_eq_left hc]
  exact ite_eq_right (lt_irrefl _)

/-- **The block determines the order of the visits in the disk.** -/
theorem order_in (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c c.through) (W₁ : World k e₁ e₁' S)
    (F₁ : Full e₁ e₁' S c₁ c₁.through) (hz : z ∈ S) (B : Blk c z l) (B₁ : Blk c₁ z l)
    (hb : l.block z (c.side z .right) = l.block z (c₁.side z .right)) (hv : v ∈ S) (hw : w ∈ S)
    (hvD : v ∈ points (l.window z)) (hwD : w ∈ points (l.window z)) (h : c.through v < c.through w) :
    c₁.through v < c₁.through w := by
  have hsub : points (l.window z) ⊆ points (c.openSide z .right) := by
    obtain ⟨x, -, hC⟩ := B.comp; exact hC ▸ connectedComponentIn_subset _ _
  have hsub₁ : points (l.window z) ⊆ points (c₁.openSide z .right) := by
    obtain ⟨x, -, hC⟩ := B₁.comp; exact hC ▸ connectedComponentIn_subset _ _
  obtain ⟨θ, -, hθm, -, hθv, hθs, hA⟩ := arm_clock F.area z
  obtain ⟨θ₁, -, hθm₁, -, hθv₁, hθs₁, hA₁⟩ := arm_clock F₁.area z
  -- the times of the two points
  have mv : c.through v ∈ Ici (c.through z) := (after W hD F hz (hsub ((F.thru.val v hv).symm ▸ hvD))).le
  have mw : c.through w ∈ Ici (c.through z) := (after W hD F hz (hsub ((F.thru.val w hw).symm ▸ hwD))).le
  have mv₁ : c₁.through v ∈ Ici (c₁.through z) := (after W₁ hD F₁ hz (hsub₁ ((F₁.thru.val v hv).symm ▸ hvD))).le
  have mw₁ : c₁.through w ∈ Ici (c₁.through z) := (after W₁ hD F₁ hz (hsub₁ ((F₁.thru.val w hw).symm ▸ hwD))).le
  have rv : (c.side z .right).run (θ (c.through v)) = pt v := by rw [(hθv _ mv).2, F.thru.val v hv]
  have rw' : (c.side z .right).run (θ (c.through w)) = pt w := by rw [(hθv _ mw).2, F.thru.val w hw]
  have rv₁ : (c₁.side z .right).run (θ₁ (c₁.through v)) = pt v := by rw [(hθv₁ _ mv₁).2, F₁.thru.val v hv]
  have rw₁ : (c₁.side z .right).run (θ₁ (c₁.through w)) = pt w := by rw [(hθv₁ _ mw₁).2, F₁.thru.val w hw]
  -- a visit of the second curve is the visit of the contour
  have uniq : ∀ p ∈ S, ∀ r ∈ I, (c₁.side z .right).run r = pt p → r = θ₁ (c₁.through p) := fun p hp r hr h1 => by
    rcases hr.2.lt_or_eq with h2 | rfl
    · obtain ⟨t, ht, rfl⟩ := hθs₁ r ⟨hr.1, h2⟩
      rw [(hθv₁ t ht).2] at h1
      rw [F₁.once p hp t (OnePoint.coe_injective h1)]
    · rw [run_end ⟨F₁.area.1, F₁.area.2.1⟩] at h1
      exact absurd h1 (OnePoint.infty_ne_coe _)
  set H := l.hits z (c.side z .right) with hH
  set H₁ := l.hits z (c₁.side z .right) with hH₁
  have hbb : BddBelow H := ⟨0, fun s hs => hs.1.1⟩
  have hba : BddAbove H := ⟨1, fun s hs => hs.1.2⟩
  have hbb₁ : BddBelow H₁ := ⟨0, fun s hs => hs.1.1⟩
  have hba₁ : BddAbove H₁ := ⟨1, fun s hs => hs.1.2⟩
  have iv : θ (c.through v) ∈ H := ⟨Ico_subset_Icc_self (hθv _ mv).1, by rw [rv]; exact mem_image_of_mem pt hvD⟩
  have iw : θ (c.through w) ∈ H := ⟨Ico_subset_Icc_self (hθv _ mw).1, by rw [rw']; exact mem_image_of_mem pt hwD⟩
  have iv₁ : θ₁ (c₁.through v) ∈ H₁ := ⟨Ico_subset_Icc_self (hθv₁ _ mv₁).1, by rw [rv₁]; exact mem_image_of_mem pt hvD⟩
  have iw₁ : θ₁ (c₁.through w) ∈ H₁ := ⟨Ico_subset_Icc_self (hθv₁ _ mw₁).1, by rw [rw₁]; exact mem_image_of_mem pt hwD⟩
  have hlt := hθm mv mw h
  have hxy : sInf H < sSup H := ((csInf_le hbb iv).trans_lt hlt).trans_le (le_csSup hba iw)
  have hne : θ₁ (c₁.through v) ≠ θ₁ (c₁.through w) := fun h1 => by
    rw [h1, rw₁] at rv₁
    have h2 : w = v := OnePoint.coe_injective rv₁
    rw [h2] at h; exact lt_irrefl _ h
  have hxy₁ : sInf H₁ < sSup H₁ := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ((csInf_le hbb₁ iv₁).trans_lt h1).trans_le (le_csSup hba₁ iw₁)
    · exact ((csInf_le hbb₁ iw₁).trans_lt h1).trans_le (le_csSup hba₁ iv₁)
  have hx₁ : 0 ≤ sInf H₁ := le_csInf ⟨_, iv₁⟩ fun s hs => hs.1.1
  have hy₁ : sSup H₁ ≤ 1 := csSup_le ⟨_, iv₁⟩ fun s hs => hs.1.2
  obtain ⟨φ, h1, h2⟩ := part_clock (le_csInf ⟨_, iv⟩ fun s hs => hs.1.1) hxy (csSup_le ⟨_, iv⟩ fun s hs => hs.1.2) hx₁ hxy₁ hy₁
    hA hA₁ hb
  have jv : θ (c.through v) ∈ Icc (sInf H) (sSup H) := ⟨csInf_le hbb iv, le_csSup hba iv⟩
  have jw : θ (c.through w) ∈ Icc (sInf H) (sSup H) := ⟨csInf_le hbb iw, le_csSup hba iw⟩
  have h3 := h1 jv jw hlt
  have hI : ∀ {s}, s ∈ Icc (sInf H₁) (sSup H₁) → s ∈ I := fun hs => ⟨hx₁.trans hs.1, hs.2.trans hy₁⟩
  rw [uniq v hv _ (hI (h2 _ jv).1) ((h2 _ jv).2.trans rv), uniq w hw _ (hI (h2 _ jw).1) ((h2 _ jw).2.trans rw')] at h3
  exact (hθm₁.lt_iff_lt mv₁ mw₁).1 h3

/-- The order in the second contour. -/
theorem det_lt (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c c.through) (W₁ : World k e₁ e₁' S)
    (F₁ : Full e₁ e₁' S c₁ c₁.through) (hz : z ∈ S) (B : Blk c z l) (B₁ : Blk c₁ z l)
    (hb : l.block z (c.side z .right) = l.block z (c₁.side z .right)) (hu : u ∈ S) (huD : u ∈ points (l.window z))
    (hE : ∀ a ∈ dyadicSeeds ⊤, ∀ b ∈ dyadicSeeds ⊤, a ∉ points (l.window z) → (b ∉ points (l.window z) ∨ b = u) →
      (c.through a < c.through b ↔ c₁.through a < c₁.through b)) (hu' : u ∈ dyadicSeeds ⊤)
    (hv : v ∈ dyadicSeeds ⊤) (hw : w ∈ dyadicSeeds ⊤) (h : c.through v < c.through w) : c₁.through v < c₁.through w := by
  have ne : ∀ {p}, p ∈ S → c.through v ≠ c.through w := fun _ => h.ne
  have one : ∀ {c : Contour} {e e' : ℂ → PlaneRay}, World k e e' S → Full e e' S c c.through → Blk c z l →
      ∀ {a b : ℂ}, a ∈ S → b ∈ S → a ∉ points (l.window z) → b ∈ points (l.window z) →
        (c.through a < c.through b ↔ c.through a < c.through u) := by
    intro c e e' W F B a b ha hb haD hbD
    rcases cut W hD F hz B ha haD with h1 | h1
    · exact ⟨fun _ => h1 _ ((F.thru.val u hu).symm ▸ huD), fun _ => h1 _ ((F.thru.val b hb).symm ▸ hbD)⟩
    · exact ⟨fun h2 => absurd h2 (h1 _ ((F.thru.val b hb).symm ▸ hbD)).not_gt,
        fun h2 => absurd h2 (h1 _ ((F.thru.val u hu).symm ▸ huD)).not_gt⟩
  by_cases hvD : v ∈ points (l.window z)
  · by_cases hwD : w ∈ points (l.window z)
    · exact order_in W hD F W₁ F₁ hz B B₁ hb (hD hv) (hD hw) hvD hwD h
    · have h1 : ¬ c₁.through w < c₁.through v := by
        rw [one W₁ F₁ B₁ (hD hw) (hD hv) hwD hvD, ← hE w hw u hu' hwD (Or.inr rfl), ← one W F B (hD hw) (hD hv) hwD hvD]
        exact h.not_gt
      refine lt_of_le_of_ne (not_lt.1 h1) fun h2 => ?_
      have h3 := F₁.thru.val v (hD hv)
      rw [h2, F₁.thru.val w (hD hw)] at h3
      rw [h3] at hwD; exact hwD hvD
  · by_cases hwD : w ∈ points (l.window z)
    · rw [one W₁ F₁ B₁ (hD hv) (hD hw) hvD hwD, ← hE v hv u hu' hvD (Or.inr rfl), ← one W F B (hD hv) (hD hw) hvD hwD]
      exact h
    · exact (hE v hv w hw hvD (Or.inl hwD)).1 h

/-- The order with respect to `z` is determined by the two rays from `z`. -/
theorem det_z (W : World k e e' S) (W₁ : World k e₁ e₁' S) (hz : z ∈ S) (a1 : e z = e₁ z) (a2 : e' z = e₁' z) (hv : v ∈ S) :
    (Lt e v z ↔ Lt e₁ v z) ∧ (Lt e z v ↔ Lt e₁ z v) := by
  obtain ⟨d, hd⟩ := W.alt z hz
  have hd₁ : Alt (e₁ z) (e₁' z) d := by rw [← a1, ← a2]; exact hd
  have eL : Lf e e' d z = Lf e₁ e₁' d z := by unfold Lf; rw [a1, a2]
  have eR : Rt e e' d z = Rt e₁ e₁' d z := by unfold Rt; rw [a1, a2]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := lf_of_lt W hv hz hd h
    rw [eL] at h1; exact lt_of_lf W₁ hv hz hd₁ h1
  · have h1 := lf_of_lt W₁ hv hz hd₁ h
    rw [← eL] at h1; exact lt_of_lf W hv hz hd h1
  · have h1 := rt_of_lt W hv hz hd h
    rw [eR] at h1; exact lt_of_rt W₁ hv hz hd₁ h1
  · have h1 := rt_of_lt W₁ hv hz hd₁ h
    rw [← eR] at h1; exact lt_of_rt W hv hz hd h1

/-- The order of the dyadic points and `z` determines the contour. -/
theorem det_all (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c c.through) (W₁ : World k e₁ e₁' S)
    (F₁ : Full e₁ e₁' S c₁ c₁.through) (hz : z ∈ S) (hs : ∀ s : Side, ∀ a ∈ dyadicSeeds ⊤, ∀ b ∈ dyadicSeeds ⊤,
      On e z s a b ↔ On e₁ z s a b) : c.η = c₁.η := by
  have hr : ∀ t : ℝ, 0 ≤ t → c.η (c.through z + t) = c₁.η (c₁.through z + t) := fun t ht => by
    have h1 := same_side W W₁ hD F F₁ hz (hs .right) ht
    simpa only [Side.sign, one_mul] using h1
  have hl : ∀ t : ℝ, 0 ≤ t → c.η (c.through z - t) = c₁.η (c₁.through z - t) := fun t ht => by
    have h1 := same_side W W₁ hD F F₁ hz (hs .left) ht
    simpa only [Side.sign, neg_mul, one_mul, ← sub_eq_add_neg] using h1
  have all : ∀ t : ℝ, c.η (c.through z + t) = c₁.η (c₁.through z + t) := fun t => by
    rcases le_total 0 t with h | h
    · exact hr t h
    · have h1 := hl (-t) (by linarith)
      rwa [sub_neg_eq_add, sub_neg_eq_add] at h1
  have h0 : (0 : ℂ) ∈ S := hD N32_2Fin.zero_mem_dy
  have h1 : c₁.through z = c.through z := by
    have h2 := all (-c.through z)
    have h4 : c.η 0 = 0 := by
      have := F.thru.val 0 h0
      rwa [F.zero] at this
    rw [add_neg_cancel, h4] at h2
    have h3 := F₁.once 0 h0 _ h2.symm
    rw [F₁.zero] at h3
    linarith
  funext t
  have h2 := all (t - c.through z)
  rwa [h1, add_sub_cancel] at h2

/-- **The past, the block and the order of the seeds off the disk determine the contour.** -/
theorem det (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c c.through) (W₁ : World k e₁ e₁' S)
    (F₁ : Full e₁ e₁' S c₁ c₁.through) (hz : z ∈ S) (hp : c.side z .left = c₁.side z .left) (B : Blk c z l) (B₁ : Blk c₁ z l)
    (hb : l.block z (c.side z .right) = l.block z (c₁.side z .right)) (huD : u ∈ points (l.window z)) (hu' : u ∈ dyadicSeeds ⊤)
    (hE : ∀ a ∈ dyadicSeeds ⊤, ∀ b ∈ dyadicSeeds ⊤, a ∉ points (l.window z) → (b ∉ points (l.window z) ∨ b = u) →
      (c.through a < c.through b ↔ c₁.through a < c₁.through b)) : c.η = c₁.η := by
  have hu := hD hu'
  have key : ∀ a ∈ dyadicSeeds ⊤, ∀ b ∈ dyadicSeeds ⊤, (Lt e a b ↔ Lt e₁ a b) := fun a ha b hb' =>
    (F.thru.lt a (hD ha) b (hD hb')).trans (Iff.trans
      ⟨det_lt W hD F W₁ F₁ hz B B₁ hb hu huD hE hu' ha hb', det_lt W₁ hD F₁ W F hz B₁ B hb.symm hu huD
        (fun a ha b hb h1 h2 => (hE a ha b hb h1 h2).symm) hu' ha hb'⟩ (F₁.thru.lt a (hD ha) b (hD hb')).symm)
  obtain ⟨a1, a2⟩ := pastStep k e e' e₁ e₁' S W W₁ hD c _ c₁ _ F F₁ z hz hp
  refine det_all W hD F W₁ F₁ hz fun s a ha b hb' => ?_
  cases s with
  | left => exact and_congr (key a ha b hb') (det_z W W₁ hz a1 a2 (hD hb')).1
  | right => exact and_congr (det_z W W₁ hz a1 a2 (hD ha)).2 (key a ha b hb')

end IGBlueprint.Lib.N36_2Fin.Fie
