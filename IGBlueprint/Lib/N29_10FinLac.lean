import IGBlueprint.Lib.N29_10FinDefs
import IGBlueprint.Lib.N28_1Fin
import IGBlueprint.Lib.N28_2P10Zero
import IGBlueprint.Lib.N29_6FinEnds

/-!
# Node 29.10, steps 1 and 2: the configuration and its contacts

After a clean closure at `v` the force collides with the driver at times arbitrarily close to `v` (`ae_accumulate`). A
collision is a repeat, two visits are separated in time, and the exterior at time `v` has its boundary on the loop: so
the ray returns to the open loop. The base is not visited again (`ae_first_no_return`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_10Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N28_1Fin

/-- A later point on the trace of a closed loop is on the loop. -/
theorem on_loop {e : PlaneRay} (h : GoodPlane e) {u v t : ℝ} (huv : u < v) (hl : e.η u = e.η v) (hvt : v < t)
    (ht : e.η t ∈ e.trace v) : ∃ r ∈ Icc u v, e.η r = e.η t := by
  obtain ⟨-, -, hdom⟩ := domain_of_repeat h huv hl
  let d : ℝ≥0 := ⟨t-v, (sub_pos.2 hvt).le⟩
  have hd : v+(d : ℝ) = t := by change v+(t-v) = t; ring
  have hc := tip_circle_of_trace h.gen (s := v) (v := d) (by rwa [hd])
  have h2 := (step_at h.gen v d).2.1
  change e.inv v (pt (radialTip (e.inward v).W d)) = _ at h2
  have hηc := N24_5.continuous_η_of_generated h.gen
  have hCc : IsClosed (pt '' (e.η '' Icc u v)) :=
    ((isCompact_Icc.image hηc).image OnePoint.continuous_coe).isClosed
  have hU : IsComp (pt '' (e.η '' Icc u v))ᶜ (e.domain v) :=
    ⟨pole, fun ⟨_, _, h0⟩ => OnePoint.coe_ne_infty _ h0, hdom⟩
  obtain ⟨z, ⟨r, hr, rfl⟩, hz⟩ := ArcNonconstancy.mapsTo_of_isComp hCc hU (N24_5Ray.atTip_of_generated h.gen v).1.1
    (mem_image_of_mem pt hc)
  rw [h2, hd] at hz
  exact ⟨r, hr, OnePoint.coe_injective hz⟩

/-- **Step 1.** -/
theorem step_laced : StepLaced := by
  intro p hp hq hc
  obtain ⟨⟨Z, -, hZ⟩, -⟩ := n28_1_of p hp hq hc
  filter_upwards [hZ, ae_goodPlane hp hq, ae_first_no_return hp hq, N28_2P10.ae_accumulate hp hq hc] with e h1 h h3 h4
  obtain ⟨m, u, hmu, ⟨huv, hl, hi, -⟩, hd1, hi0, hd2⟩ := h1.1 0
  set v := Z 0 e with hv
  -- the open loop is fresh
  have hfresh : ∀ w ≤ u, ∀ r ∈ Ioo u v, e.η w ≠ e.η r := fun w hw r hr he =>
    Set.disjoint_left.1 hd2 ⟨r, hr, rfl⟩ (he ▸ mem_insert_of_mem _ ⟨w, hw, rfl⟩)
  -- the base is not visited later
  have hno : ∀ w > v, e.η w ≠ e.η v := by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hmu
    refine h3 r v ⟨u, ⟨hr2.le, huv⟩, hl⟩ ?_
    have key : ∀ a ∈ Ico (r : ℝ) v, ∀ b ∈ Ico (r : ℝ) v, a < b → e.η a ≠ e.η b := by
      intro a ha b hb hab he
      rcases le_or_gt b u with h5 | h5
      · exact hab.ne (hi0 ⟨hr1.le.trans ha.1, hab.le.trans h5⟩ ⟨hr1.le.trans hb.1, h5⟩ he)
      rcases le_or_gt a u with h6 | h6
      · exact hfresh a h6 b ⟨h5, hb.2⟩ he
      · exact hab.ne (hi ⟨h6.le, ha.2⟩ ⟨h5.le, hb.2⟩ he)
    intro a ha b hb he
    rcases lt_trichotomy a b with h5 | h5 | h5
    · exact absurd he (key a ha b hb h5)
    · exact h5
    · exact absurd he.symm (key b hb a ha h5)
  have hbase : ∀ w, e.η w = e.η v → w = u ∨ w = v := by
    intro w hw
    rcases lt_trichotomy w v with h5 | h5 | h5
    · rcases lt_or_ge w u with h6 | h6
      · rcases le_or_gt w m with h7 | h7
        · exact absurd (mem_insert_of_mem _ ⟨w, h7, rfl⟩ : e.η w ∈ e.trace m)
            (Set.disjoint_left.1 hd1 (hw ▸ ⟨v, right_mem_Icc.2 huv.le, rfl⟩))
        · exact Or.inl (hi0 ⟨h7.le, h6.le⟩ ⟨hmu.le, le_rfl⟩ (hw.trans hl.symm))
      · exact Or.inl (hi ⟨h6, h5⟩ ⟨le_rfl, huv⟩ (hw.trans hl.symm))
    · exact Or.inr h5
    · exact absurd hw (hno w h5)
  -- the first collision after a rational time inside the loop
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn huv
  have hz : N28_2P10.Zero e v := collision_of_repeat h huv hl
  have hnz : ∀ x ∈ Ico (r : ℝ) v, ¬ N28_2P10.Zero e x := by
    intro x hx h0
    obtain ⟨w, hw, he⟩ := N29_6Fin.repeat_of_collision h h0
    have hxu : u < x := hr1.trans_le hx.1
    rcases le_or_gt w u with h6 | h6
    · exact hfresh w h6 x ⟨hxu, hx.2⟩ he
    · exact hw.ne (hi ⟨h6.le, hw.trans hx.2⟩ ⟨hxu.le, hx.2⟩ he)
  obtain ⟨l, hlc, hli, hle⟩ := h.lift
  obtain ⟨δ, hδ, hsep⟩ := repeat_sep (m := v) (t := v+1) hlc.continuousOn hli.injOn fun x _ => hle x
  obtain ⟨t, ht, h0⟩ := h4 r v hr2.le hz hnz (min δ 1) (lt_min hδ one_pos)
  obtain ⟨w, hw, he⟩ := N29_6Fin.repeat_of_collision h h0
  have ht1 : t < v+δ := ht.2.trans_le (by linarith [min_le_left δ 1])
  have ht2 : t ≤ v+1 := (ht.2.trans_le (by linarith [min_le_right δ 1])).le
  have hwv : w < v := by
    by_contra! h7
    linarith [hsep w t h7 hw ht2 he]
  obtain ⟨s, hs, hst⟩ := on_loop h huv hl ht.1 (he ▸ mem_insert_of_mem _ ⟨w, hwv.le, rfl⟩)
  have hsv : e.η s ≠ e.η v := fun h7 => hno t ht.1 (hst.symm.trans h7)
  exact ⟨u, s, v, t, lt_of_le_of_ne hs.1 fun h7 => hsv (h7 ▸ hl), lt_of_le_of_ne hs.2 fun h7 => hsv (h7 ▸ rfl), ht.1, hl,
    hst, hi, hfresh, hbase⟩

/-! ### Contacts -/

section Contacts
variable {f : ℝ → ℂ}

theorem deck_inv (k : ℤ) (z : ℂ) : deck k (deck (-k) z) = z := by simp only [deck]; push_cast; ring

/-- A point of the line and of a higher translate is on the first translate. -/
theorem mid_low (hf : ProperLine f) (hB : Below f (deck 1 ∘ f)) {a b : ℝ} {k : ℤ} (hk : 1 ≤ k) (h : f a = deck k (f b)) :
    ∃ c, Contact f a c := by
  have h1 := properLine_deck hf 1
  have h2 := below_deck hf hB hk
  obtain ⟨c, hc⟩ := mem_range_of_notMem h1 (hB.down hf a)
    (by rw [h]; exact h2.up (properLine_deck hf k) b)
  exact ⟨c, hc.symm⟩

/-- A point of the first translate and of a lower translate is on the line. -/
theorem mid_high (hf : ProperLine f) (hB : Below f (deck 1 ∘ f)) {a b : ℝ} {k : ℤ} (hk : 1 ≤ k) (h : f a = deck k (f b)) :
    ∃ c, Contact f c b := by
  have h2 := below_deck hf hB (show 1-k ≤ 0 by omega)
  rw [deck_zero_comp] at h2
  have e : deck 1 (f b) = deck (1-k) (f a) := by rw [h]; simp only [deck]; push_cast; ring
  obtain ⟨c, hc⟩ := mem_range_of_notMem hf (z := deck 1 (f b))
    (by rw [e]; exact h2.down (properLine_deck hf (1-k)) a) (hB.up (properLine_deck hf 1) b)
  exact ⟨c, hc⟩

theorem lt_sig (x : ℝ) : N29_5Fin.lt (N24_5Ray.sig x) = x := N24_5Ray.log_sig x

theorem sig_Ioo (x : ℝ) : N24_5Ray.sig x ∈ Ioo (0 : ℝ) 1 := ⟨N24_5Ray.sig_pos x, N24_5Ray.sig_lt_one x⟩

theorem arc_sig (g : ℝ → ℂ) (x : ℝ) : lineArc g (N24_5Ray.sig x) = pk (g x) := by
  rw [lineArc_mid (sig_Ioo x), lt_sig]

theorem Contact.arc {a b : ℝ} (h : Contact f a b) :
    lineArc f (N24_5Ray.sig a) = lineArc (deck 1 ∘ f) (N24_5Ray.sig b) := by
  rw [arc_sig, arc_sig]; exact congrArg pk h

/-- Contacts have the same order on both lines. -/
theorem Contact.lt (hf : ProperLine f) (hB : Below f (deck 1 ∘ f)) {a b a' b' : ℝ} (h : Contact f a b)
    (h' : Contact f a' b') (hab : a < a') : b < b' :=
  N24_5Ray.sig_strictMono.lt_iff_lt.1 (contact_lt hf (properLine_deck hf 1) hB (N24_5Ray.sig_mem _) (N24_5Ray.sig_mem _)
    (N24_5Ray.sig_mem _) (N24_5Ray.sig_mem _) h.arc h'.arc (N24_5Ray.sig_strictMono hab))

theorem Contact.ne {a b : ℝ} (h : Contact f a b) : a ≠ b := by
  rintro rfl
  have h1 := congrArg Complex.im (show f a = deck 1 (f a) from h)
  simp [deck, fullTurn] at h1

theorem Contact.exp {a b : ℝ} (h : Contact f a b) : Complex.exp (f a) = Complex.exp (f b) := by
  rw [show f a = deck 1 (f b) from h, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by simp only [deck, fullTurn]; push_cast; ring⟩

/-- Two times of one point: one is a translate of the other. -/
theorem deck_of_exp (hf : ProperLine f) {a b : ℝ} (hab : a ≠ b) (h : Complex.exp (f a) = Complex.exp (f b)) :
    ∃ k : ℤ, 1 ≤ k ∧ (f a = deck k (f b) ∨ f b = deck k (f a)) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have e : f a = deck n (f b) := by rw [hn]; simp only [deck, fullTurn]; push_cast; ring
  rcases lt_trichotomy n 0 with h1 | h1 | h1
  · refine ⟨-n, by omega, Or.inr ?_⟩
    rw [hn]; simp only [deck, fullTurn]; push_cast; ring
  · subst h1
    exact absurd (hf.inj (by rw [e]; simp [deck])) hab
  · exact ⟨n, h1, Or.inl e⟩

end Contacts

/-- **Step 2.** -/
theorem step_contact : StepContact := by
  intro f η u s v t hf hB hη L
  have huv := L.us.trans L.sv
  have hex : ∀ {a b : ℝ}, Contact f a b → η a = η b := fun h => by rw [← hη, ← hη, h.exp]
  -- a further visit of the point of time `s` is later than `v`
  have hs : ∀ c, c ≠ s → η c = η s → v < c := by
    intro c hc he
    by_contra! h1
    rcases le_or_gt c u with h2 | h2
    · exact L.fresh c h2 s ⟨L.us, L.sv⟩ he
    rcases h1.eq_or_lt with rfl | h3
    · exact L.us.ne (L.inj ⟨le_rfl, huv⟩ ⟨L.us.le, L.sv⟩ (L.loop.trans he))
    · exact hc (L.inj ⟨h2.le, h3⟩ ⟨L.us.le, L.sv⟩ he)
  obtain ⟨m, hm, h1⟩ := deck_of_exp hf (L.sv.trans L.vt).ne (by rw [hη, hη]; exact L.back)
  obtain ⟨k, hk, h2 | h2⟩ := deck_of_exp hf huv.ne (by rw [hη, hη]; exact L.loop)
  · left
    obtain ⟨c, hc⟩ := mid_low hf hB hk h2
    have hc' : c = v := (L.base c ((hex hc).symm.trans L.loop)).resolve_left fun h => hc.ne h.symm
    subst hc'
    refine ⟨hc, ?_⟩
    rcases h1 with h1 | h1
    · obtain ⟨c', h3⟩ := mid_low hf hB hm h1
      exact ⟨c', hs c' h3.ne.symm (hex h3).symm, h3⟩
    · obtain ⟨c', h3⟩ := mid_high hf hB hm h1
      have h4 := hs c' h3.ne (hex h3)
      exact absurd (hc.lt hf hB h3 (huv.trans h4)) (not_lt.2 L.sv.le)
  · right
    obtain ⟨c, hc⟩ := mid_low hf hB hk h2
    have hc' : c = u := (L.base c (hex hc).symm).resolve_right fun h => hc.ne h.symm
    subst hc'
    refine ⟨hc, ?_⟩
    rcases h1 with h1 | h1
    · obtain ⟨c', h3⟩ := mid_low hf hB hm h1
      have h4 := hs c' h3.ne.symm (hex h3).symm
      exact absurd (h3.lt hf hB hc L.sv) (not_lt.2 (huv.trans h4).le)
    · obtain ⟨c', h3⟩ := mid_high hf hB hm h1
      exact ⟨c', hs c' h3.ne (hex h3), h3⟩

end IGBlueprint.Lib.N29_10Fin
