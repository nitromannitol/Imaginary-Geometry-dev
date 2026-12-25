import MoT.S11C1C
import MoT.S11C1D
import MoT.S11S4A

/-!
# 11.C2, part E: the exact identities for one good sample and all large heights
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11C1

open Anc Sk11

variable {γ w : ℝ} {σ : Test hWin} {a : Stage} {G : HField} {y : ℝ}

theorem open_zero : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton

/-- The length on a smaller edge. -/
theorem sub_len {E I : Set ℝ} {h : HField} (H : EdgeRule γ hWin E h) (hI : IsOpen I) (hIE : I ⊆ E) {B : Set ℝ} (hB : B ⊆ I)
    (hBm : MeasurableSet B) : qLenOn γ I h B = qLenOn γ E h B := by
  have hc : EdgeChart id hWin hWin I E id := ⟨⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩, flat hI,
    fun x hx => ⟨hIE hx, (continuous_id.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds⟩⟩
  have := rule0 H hc hB hBm
  rwa [chg_id, image_id] at this

theorem conf_slit (h : SlitGeom a y) : Conf (slitMap a) hWin hWin := ⟨h.diff, h.bij.injOn, fun _ hz => (h.bij.mapsTo hz).1⟩

theorem chg_shift {f : ℂ → ℂ} (hf : Conf f hWin hWin) (h : HField) (c : ℝ) : chg γ hWin f (shift h c) = shift (chg γ hWin f h) c :=
  S03S2.chg_add γ hf h continuousOn_const

/-- `H = f^* J`. -/
theorem field_pull (h : SlitGeom a y) : fieldS γ w σ a G = chg γ hWin (slitMap a) (fieldJ γ w σ a G) := (chg_shift (conf_slit h) _ _).symm

/-- The outer length of `H` is the length of `J` on the image, on the left. -/
theorem outer_left (h : SlitGeom a y) (L : SlitLen γ w σ a G) {x : ℝ} (hx : x < -1) : ∃ u : ℝ, u < 0 ∧ bdry (slitMap a) x = (u : ℂ) ∧
    qLenOn γ offTwo (fieldS γ w σ a G) (Ico x (-1)) = qLen γ (fieldJ γ w σ a G) (Ico u 0) := by
  obtain ⟨g, hg, hi, hb⟩ := h.outerL
  have gm : ∀ v, v < -1 → g v < 0 := fun v hv => by have : g v ∈ Iio (0 : ℝ) := hi ▸ mem_image_of_mem g hv; exact this
  have hc : EdgeChart (slitMap a) hWin hWin (Iio (-1)) {0}ᶜ g :=
    ⟨conf_slit h, flat isOpen_Iio, fun v hv => ⟨(gm v hv).ne, by rw [← hb v hv]; exact h.lim v⟩⟩
  have hs : Ico x (-1) ⊆ Iio (-1 : ℝ) := fun v hv => hv.2
  refine ⟨g x, gm x hx, hb x hx, ?_⟩
  rw [← sub_len L.ruleH isOpen_Iio (fun v hv => by simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]; have : v < -1 := hv
                                                   exact ⟨this.ne, by linarith⟩) hs measurableSet_Ico,
    field_pull h, rule0 L.ruleJ hc hs measurableSet_Ico]
  show qLen γ _ _ = _
  congr 1
  ext v
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨hg.monotoneOn hx hv.2 hv.1, gm v hv.2⟩
  · intro hv
    obtain ⟨u, hu, rfl⟩ : v ∈ g '' Iio (-1) := hi ▸ hv.2
    exact ⟨u, ⟨(hg.le_iff_le hx hu).1 hv.1, hu⟩, rfl⟩

/-- The same on the right. -/
theorem outer_right (h : SlitGeom a y) (L : SlitLen γ w σ a G) {x : ℝ} (hx : y < x) : ∃ u : ℝ, 0 < u ∧ bdry (slitMap a) x = (u : ℂ) ∧
    qLenOn γ offTwo (fieldS γ w σ a G) (Ioc y x) = qLen γ (fieldJ γ w σ a G) (Ioc 0 u) := by
  obtain ⟨g, hg, hi, hb⟩ := h.outerR
  have hy := h.y_pos
  have gm : ∀ v, y < v → 0 < g v := fun v hv => by have : g v ∈ Ioi (0 : ℝ) := hi ▸ mem_image_of_mem g hv; exact this
  have hc : EdgeChart (slitMap a) hWin hWin (Ioi y) {0}ᶜ g :=
    ⟨conf_slit h, flat isOpen_Ioi, fun v hv => ⟨(gm v hv).ne', by rw [← hb v hv]; exact h.lim v⟩⟩
  have hs : Ioc y x ⊆ Ioi y := fun v hv => hv.1
  refine ⟨g x, gm x hx, hb x hx, ?_⟩
  rw [← sub_len L.ruleH isOpen_Ioi (fun v hv => by simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]; have : y < v := hv
                                                   exact ⟨by linarith, by linarith⟩) hs measurableSet_Ioc,
    field_pull h, rule0 L.ruleJ hc hs measurableSet_Ioc]
  show qLen γ _ _ = _
  congr 1
  ext v
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨gm v hv.1, hg.monotoneOn hv.1 hx hv.2⟩
  · intro hv
    obtain ⟨u, hu, rfl⟩ : v ∈ g '' Ioi y := hi ▸ hv.1
    exact ⟨u, ⟨hu, (hg.le_iff_le hu hx).1 hv.2⟩, rfl⟩

/-- The zoom at an access `x` is the pullback of the zoom at the root. -/
theorem zoom_pull (h : SlitGeom a y) {ε e₀ : ℝ} (hε : 0 < ε) (h₀ : 0 < e₀) (x b : ℝ)
    (hc : Conf (fun z : ℂ => slitMap a (x + ε * z) / e₀) hWin hWin) :
    rescale γ ε b (atRoot γ x (fieldS γ w σ a G)) =
      chg γ hWin (fun z : ℂ => slitMap a (x + ε * z) / e₀) (rescale γ e₀ b (fieldJ γ w σ a G)) := by
  have h₀c : (e₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₀.ne'
  rw [zoom_aff γ x hε, field_pull h, chg_comp γ (conf_slit h) (conf_aff hε x)]
  unfold rescale
  rw [chg_shift hc, chg_comp γ (conf_mul_half h₀) hc]
  congr 2
  funext z
  show slitMap a (x + ε * z) = e₀ * (slitMap a (x + ε * z) / e₀)
  rw [mul_div_cancel₀ _ h₀c]

theorem exp_cancel (γ b : ℝ) : ENNReal.ofReal (Real.exp (γ / 2 * b)) * ENNReal.ofReal (Real.exp (-(γ / 2) * b)) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp

/-- **One good sample, all large heights.** -/
theorem exact_of (hγ : γ ∈ Ioo 0 2) (h : SlitGeom a y) (L : SlitLen γ w σ a G)
    (hM : ∀ x ∈ Icc (-1 : ℝ) 0, ∀ x' : ℝ, 0 ≤ x' → bdry (slitMap a) x = bdry (slitMap a) x' →
      qLenOn γ offTwo (fieldS γ w σ a G) (Icc x 0) = qLenOn γ offTwo (fieldS γ w σ a G) (Icc 0 x')) :
    ∀ᶠ b in atTop, ∃ p, ZoomExact γ w σ y a G b p := by
  have hy := h.y_pos
  have FH : Fine offTwo (qLenOn γ offTwo (fieldS γ w σ a G)) := Fine.of L.diffH L.finH
  have FJ : Fine {0}ᶜ (qLenOn γ {0}ᶜ (fieldJ γ w σ a G)) := Fine.of L.diffJ L.finJ
  have eJ : atRoot γ 0 (fieldJ γ w σ a G) = fieldJ γ w σ a G := S11S4.chg_zero γ _
  have E1 := scale_spec hγ.1 L.ruleH FH .left (x := -1) (r := 1) one_pos fun v h0 hv => by
    have := abs_lt.1 hv
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun e => h0 (by linarith), fun e => by linarith⟩
  have E2 := scale_spec hγ.1 L.ruleH FH .right (x := y) (r := y) hy fun v h0 hv => by
    have := abs_lt.1 hv
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun e => by linarith, fun e => by linarith⟩
  have E3 := scale_spec hγ.1 L.ruleJ FJ .left (x := 0) (r := 1) one_pos fun v h0 _ => by simpa using h0
  have E4 := scale_spec hγ.1 L.ruleJ FJ .right (x := 0) (r := 1) one_pos fun v h0 _ => by simpa using h0
  rw [eJ] at E3 E4
  filter_upwards [E1, E2, E3, E4] with b h1 h2 h3 h4
  obtain ⟨p1, -, l1⟩ := h1
  obtain ⟨p2, -, l2⟩ := h2
  obtain ⟨p3, -, l3⟩ := h3
  obtain ⟨p4, -, l4⟩ := h4
  clear E1 E2 E3 E4
  change 0 < scaleL γ w σ a G b at p1
  change qLenOn γ offTwo _ (arc .left (-1) (scaleL γ w σ a G b)) = _ at l1
  change 0 < scaleR γ w σ y a G b at p2
  change qLenOn γ offTwo _ (arc .right y (scaleR γ w σ y a G b)) = _ at l2
  change 0 < scaleJ γ w σ a G b at p3
  change qLenOn γ {0}ᶜ _ (arc .left 0 (scaleJ γ w σ a G b)) = _ at l3
  set c := zoomScale γ (.len .right) 1 b (fieldJ γ w σ a G)
  rw [arc_left] at l1 l3
  rw [arc_right] at l2 l4
  have eL : mapL γ w σ a G b = fun z : ℂ => slitMap a ((-1 : ℝ) + scaleL γ w σ a G b * z) / scaleJ γ w σ a G b := by
    funext z; simp [mapL]
  have eR : mapR γ w σ y a G b = fun z : ℂ => slitMap a (y + scaleR γ w σ y a G b * z) / scaleJ γ w σ a G b := rfl
  -- names for the three scales
  have zL : zoomL γ w σ a G b = rescale γ (scaleL γ w σ a G b) b (atRoot γ (-1) (fieldS γ w σ a G)) := rfl
  have zR : zoomR γ w σ y a G b = rescale γ (scaleR γ w σ y a G b) b (atRoot γ y (fieldS γ w σ a G)) := rfl
  have zJ : zoomJ γ w σ a G b = rescale γ (scaleJ γ w σ a G b) b (fieldJ γ w σ a G) := rfl
  generalize hs1 : scaleL γ w σ a G b = ε₁ at *
  generalize hs2 : scaleR γ w σ y a G b = ε₂ at *
  generalize hs3 : scaleJ γ w σ a G b = e₀ at *
  -- the unit points
  have U1 : bdry (slitMap a) (-1 + ε₁ * Side.left.sign) = ((e₀ * (Side.left.sign * 1) : ℝ) : ℂ) := by
    obtain ⟨u, hu, hb, hl⟩ := outer_left h L (x := -1 - ε₁) (by linarith)
    have hl : qLenOn γ {0}ᶜ (fieldJ γ w σ a G) (Ico u 0) = qLenOn γ {0}ᶜ (fieldJ γ w σ a G) (Ico (0 - e₀) 0) := by
      rw [l3, ← l1]; exact hl.symm
    have : u = 0 - e₀ := by
      rcases lt_trichotomy u (0 - e₀) with hlt | e | hlt
      · exact absurd hl (FJ.lt_left hlt (by linarith) fun v hv => by have := hv.2; simp only [mem_compl_iff, mem_singleton_iff]; linarith).ne'
      · exact e
      · exact absurd hl (FJ.lt_left hlt hu.le fun v hv => by have := hv.2; simp only [mem_compl_iff, mem_singleton_iff]; linarith).ne
    rw [show -1 + ε₁ * Side.left.sign = -1 - ε₁ by simp [Side.sign]; ring, hb, this]
    simp [Side.sign]
  have U2 : bdry (slitMap a) (y + ε₂ * Side.right.sign) = ((e₀ * (Side.right.sign * (c / e₀)) : ℝ) : ℂ) := by
    obtain ⟨u, hu, hb, hl⟩ := outer_right h L (x := y + ε₂) (by linarith)
    have hl : qLenOn γ {0}ᶜ (fieldJ γ w σ a G) (Ioc 0 u) = qLenOn γ {0}ᶜ (fieldJ γ w σ a G) (Ioc 0 (0 + c)) := by
      rw [l4, ← l2]; exact hl.symm
    have : u = 0 + c := by
      rcases lt_trichotomy u (0 + c) with hlt | e | hlt
      · exact absurd hl (FJ.lt_right hu.le hlt fun v hv => by have := hv.1; simp only [mem_compl_iff, mem_singleton_iff]; linarith).ne
      · exact e
      · exact absurd hl (FJ.lt_right (by linarith) hlt fun v hv => by have := hv.1; simp only [mem_compl_iff, mem_singleton_iff]; linarith).ne'
    rw [show y + ε₂ * Side.right.sign = y + ε₂ by simp [Side.sign], hb, this]
    congr 1; simp [Side.sign]; field_simp
  have C1 := slit_chart h (x := -1) (s := .left) p1 p3 (S11C1.root_left h) U1 fun v hv => by
    have hv : v < 0 := by simpa [Side.sign] using hv
    obtain ⟨u, hu, hb, -⟩ := outer_left h L (x := -1 + ε₁ * v) (by linarith [mul_neg_of_pos_of_neg p1 hv])
    exact ⟨u, by simpa [Side.sign] using hu, hb⟩
  have C2 := slit_chart h (x := y) (s := .right) p2 p3 (S11C1.root_right h) U2 fun v hv => by
    have hv : 0 < v := by simpa [Side.sign] using hv
    obtain ⟨u, hu, hb, -⟩ := outer_right h L (x := y + ε₂ * v) (by linarith [mul_pos p2 hv])
    exact ⟨u, by simpa [Side.sign] using hu, hb⟩
  have conf1 := fun {s q F} (C : S11J.SlitChart (zoomEta a e₀) (lastVisit a / e₀ ^ 2) s q F) =>
    (⟨C.diff, C.bij.injOn, fun _ hz => (C.bij.mapsTo hz).1⟩ : Conf F hWin hWin)
  refine ⟨c / e₀, ?_, ?_, ?_, div_pos p4 p3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [hs1, hs2, hs3]
  · exact p3
  · exact p1
  · exact p2
  rotate_left
  · rw [eL]; exact C1
  · rw [eR]; exact C2
  rotate_right 1
  · have h1 := zoom_len L.ruleJ (x := 0) p3 b open_zero (fun v hv => by simpa using ⟨p3.ne', hv⟩)
      (B := Ioc 0 (c / e₀)) (fun v hv => hv.1.ne') measurableSet_Ioc
    rw [eJ] at h1
    rw [zJ]
    refine h1.trans ?_
    have : (fun v => 0 + e₀ * v) '' Ioc 0 (c / e₀) = Ioc 0 (0 + c) := by
      simp only [zero_add]
      rw [image_mul_left_Ioc p3, mul_zero, mul_div_cancel₀ _ p3.ne']
    rw [this, l4, exp_cancel]
  · rw [eL, zL, zJ]; exact zoom_pull h p1 p3 (-1) b (conf1 C1)
  · rw [eR, zR, zJ]; exact zoom_pull h p2 p3 y b (conf1 C2)
  · intro x hx x' hx'
    have m1 : ε₁ * x ∈ Ioo 0 1 := ⟨mul_pos p1 hx.1, by have := mul_lt_mul_of_pos_left hx.2 p1; rwa [mul_inv_cancel₀ p1.ne'] at this⟩
    have m2 : ε₂ * x' ∈ Ioo 0 y := ⟨mul_pos p2 hx'.1, by have := mul_lt_mul_of_pos_left hx'.2 p2; rwa [mul_div_cancel₀ _ p2.ne'] at this⟩
    have b1 : qLenOn γ (Ioo 0 ε₁⁻¹) (zoomL γ w σ a G b) (Ioc 0 x) =
        ENNReal.ofReal (Real.exp (γ / 2 * b)) * qLenOn γ offTwo (fieldS γ w σ a G) (Ioc (-1) (-1 + ε₁ * x)) := by
      rw [zL, zoom_len L.ruleH p1 b isOpen_Ioo (fun v hv => ?_) (fun v hv => ⟨hv.1, hv.2.trans_lt hx.2⟩) measurableSet_Ioc]
      · congr 2
        rw [show (fun v => -1 + ε₁ * v) = (fun v => -1 + v) ∘ fun v => ε₁ * v from rfl, image_comp, image_mul_left_Ioc p1,
          image_const_add_Ioc]
        simp
      · have h1 := mul_pos p1 hv.1
        have h2 := mul_lt_mul_of_pos_left hv.2 p1
        rw [mul_inv_cancel₀ p1.ne'] at h2
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨by linarith, by linarith⟩
    have b2 : qLenOn γ (Ioo (-(y / ε₂)) 0) (zoomR γ w σ y a G b) (Ico (-x') 0) =
        ENNReal.ofReal (Real.exp (γ / 2 * b)) * qLenOn γ offTwo (fieldS γ w σ a G) (Ico (y - ε₂ * x') y) := by
      rw [zR, zoom_len L.ruleH p2 b isOpen_Ioo (fun v hv => ?_) (fun v hv => ⟨by linarith [hv.1, hx'.2], hv.2⟩) measurableSet_Ico]
      · congr 2
        rw [show (fun v => y + ε₂ * v) = (fun v => y + v) ∘ fun v => ε₂ * v from rfl, image_comp, image_mul_left_Ico p2,
          image_const_add_Ico]
        simp [sub_eq_add_neg]
      · have h1 := mul_neg_of_pos_of_neg p2 hv.2
        have h2 := mul_lt_mul_of_pos_left hv.1 p2
        rw [mul_neg, mul_div_cancel₀ _ p2.ne'] at h2
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨by linarith, by linarith⟩
    rw [b1, b2, eL, eR, frame_bdry h p1, frame_bdry h p2, ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top,
      div_left_inj' (Complex.ofReal_ne_zero.2 p3.ne')]
    have h5 := seam_root h FH.atom FH.fin (fun c d hc hcd => FH.pos c d hcd fun v hv => by
        have := hv.1
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨by linarith, by linarith⟩) hM
      (u := -1 + ε₁ * x) (u' := y - ε₂ * x') ⟨by linarith [m1.1], by linarith [m1.2]⟩ ⟨by linarith [m2.2], by linarith [m2.1]⟩
    rw [show y + ε₂ * -x' = y - ε₂ * x' by ring]
    exact h5

end MoT.S11C1
