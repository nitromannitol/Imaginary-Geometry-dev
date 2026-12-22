import IGBlueprint.Lib.N43_4FinApt

/-!
# Node 43.4: two arms which reach the same point of the wrong shore have met before (deterministic)

`before_shore`: the cases of `Lands`. If neither arm is at the end of an excursion, both come along the shore from the same side
(`Side1`), so one arm runs between two contacts of the other and out, and they meet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint

local notation "𝕀" => unitInterval

variable {s : Side} {a b : Curve} {d : ℕ → ℂ} {R : ℕ → Curve}

/-- Just before the time `t` the contacts are at points with a smaller value of `e * y`. -/
def Side1 (e : ℝ) (a : Curve) (t x : ℝ) : Prop :=
  ∃ r ∈ Ico 0 t, ∀ r' ∈ Ioo r t, ∀ y : ℝ, a.run r' = realPt y → e * y < e * x

/-- A late point of a last piece. -/
theorem late_pt {f g : Curve} (ha : a.Simple) (hf : f.Simple) {t t₁ q p σ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t) (ht : t ≤ 1)
    (hin : a.run '' Ico t₁ t ⊆ half) (hq : q ∈ Ico (0 : ℝ) 1) (hS : Same a t₁ t f q 1) (hp : p ∈ Ico (0 : ℝ) 1)
    (hJ : Joins f p g σ) : ∃ r ∈ Ico t₁ t, a.run r ∈ half ∧ a.run r ∈ g.run '' Icc σ 1 ∧ a.run r ∈ f.run '' Icc p 1 := by
  have hm1 : max p q < 1 := max_lt hp.2 hq.2
  have h1 : f.run (max p q) ∈ a.run '' Icc t₁ t := by rw [hS.2]; exact ⟨_, ⟨le_max_right _ _, hm1.le⟩, rfl⟩
  obtain ⟨r, hr, e⟩ := h1
  have h2 : r ≠ t := fun h => by
    have h3 := hS.finish ha hf ht₁ hlt.le ht hq.1 hq.2.le le_rfl
    rw [h, h3] at e
    exact hm1.ne (hf (show max p q ∈ 𝕀 from ⟨hp.1.trans (le_max_left _ _), hm1.le⟩) ⟨zero_le_one, le_rfl⟩ e.symm)
  have hr' : r ∈ Ico t₁ t := ⟨hr.1, hr.2.lt_of_ne h2⟩
  refine ⟨r, hr', hin ⟨r, hr', rfl⟩, ?_, ?_⟩
  · rw [e, ← hJ.2]; exact ⟨_, ⟨le_max_left _ _, hm1.le⟩, rfl⟩
  · rw [e]; exact ⟨_, ⟨le_max_left _ _, hm1.le⟩, rfl⟩

/-- A last excursion which ends on the ray `R i`, and a common point of the ray and of the other arm. -/
theorem late_common (hF : Fam d R) (ha : a.Simple) (hb : b.Simple) (hbf : b.finish ∉ half) (hbH : Helped b d R) {i : ℕ}
    (hp : b.start ∉ (R i).trace) {t t₁ q : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t) (ht : t ≤ 1) (hin : a.run '' Ico t₁ t ⊆ half)
    (hq : q ∈ Ico (0 : ℝ) 1) (hS : Same a t₁ t (R i) q 1) (hend : a.run t ∉ half) (hm : ((R i).trace ∩ b.trace ∩ half).Nonempty) :
    ∃ r ∈ Ico 0 t, ∃ v ∈ 𝕀, a.run r = b.run v ∧ a.run r ∈ half := by
  obtain ⟨m, ⟨⟨p, hp0, hpm⟩, v, hv, hvm⟩, hmh⟩ := hm
  have he := hS.finish ha (hF.simple i) ht₁ hlt.le ht hq.1 hq.2.le le_rfl
  have hp1 : p < 1 := hp0.2.lt_of_ne fun h => hend (by rw [he, ← h, hpm]; exact hmh)
  have hv0 : 0 < v := hv.1.lt_of_ne fun h => hp ⟨p, hp0, by rw [hpm, ← hvm, ← h]; rfl⟩
  have hv1 : v < 1 := hv.2.lt_of_ne fun h => hbf (by show b.run 1 ∈ half; rw [← h, hvm]; exact hmh)
  obtain ⟨j, hj, t', ht', e, he', -, -, q', hq', g⟩ := help_in hbH hb hF.simple ⟨hv0, hv1⟩ (hvm ▸ hmh) (pt (d i))
  have hJ := hF.same i j (fun e => hj (by rw [e])) p hp0 q' ⟨hq'.1, hq'.2.le⟩ (by rw [hpm, ← hvm, g.1]) (hpm ▸ hmh)
  obtain ⟨r, hr, h1, h2, -⟩ := late_pt ha (hF.simple i) ht₁ hlt ht hin hq hS ⟨hp0.1, hp1⟩ hJ
  rw [← g.2] at h2
  obtain ⟨w, hw, h3⟩ := h2
  exact ⟨r, ⟨ht₁.trans hr.1, hr.2⟩, w, ⟨hv.1.trans hw.1, hw.2.trans he'.2⟩, h3.symm, h1⟩

/-! ### Contacts from the same side -/

/-- A contact just before the time `t`. -/
theorem contact_before (ha : Arm s a) {t r : ℝ} (ht : t ≤ 1) (hl : ¬ Lands a t) (hr : r ∈ Ico 0 t) :
    ∃ r' ∈ Ioo r t, ∃ y : ℝ, a.run r' = realPt y := by
  have h1 : ¬ a.run '' Ioo r t ⊆ half := fun h => hl ⟨r, hr, h⟩
  obtain ⟨_, ⟨r', hr', rfl⟩, h2⟩ := not_subset.1 h1
  have hI : r' ∈ 𝕀 := ⟨hr.1.trans hr'.1.le, hr'.2.le.trans ht⟩
  rcases ha.mem hI h2 with ⟨h3, -⟩ | ⟨-, y, -, h3⟩
  · exact absurd h3 (hr'.2.trans_le ht).ne
  · exact ⟨r', hr', y, h3.symm⟩

theorem pl_real {t y : ℝ} (h : a.run t = realPt y) : pl a t = y := by
  show value (a.run t) = _; rw [h]; rfl

/-- Near a contact the values are near. -/
theorem near_val (ha : Arm s a) {t x y e : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : a.run t = realPt x) (hy : e * y < e * x) :
    ∃ r₁ ∈ Ico 0 t, ∀ r' ∈ Ioo r₁ t, e * y < e * (pl a r').re := by
  have h2 : ContinuousAt (fun r' => e * (pl a r').re) t :=
    (Complex.continuous_re.continuousAt.comp (ha.pl_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_mul e
  have h3 : ∀ᶠ r' in 𝓝 t, e * y < e * (pl a r').re := h2.eventually (lt_mem_nhds (by
    show _ < e * (pl a t).re; rw [pl_real h, Complex.ofReal_re]; exact hy))
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨max 0 (t - ε), ⟨le_max_left _ _, max_lt ht.1 (by linarith)⟩, fun r' hr' => h4 ?_⟩
  have := (le_max_right 0 (t - ε)).trans_lt hr'.1
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr'.2]

/-- **Arms which come along the shore from the same side meet.** -/
theorem cross_side (ha : Arm s a) (hb : Arm s b) {e : ℝ} (he : e = 1 ∨ e = -1) {t u x : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (h : a.run t = realPt x) (h' : b.run u = realPt x) (hl : ¬ Lands a t) (hl' : ¬ Lands b u) (hS : Side1 e a t x) (hS' : Side1 e b u x) :
    ∃ r ∈ Ico 0 t, ∃ v ∈ 𝕀, a.run r = b.run v := by
  obtain ⟨ra, hra, h1⟩ := hS
  obtain ⟨rb, hrb, h1'⟩ := hS'
  obtain ⟨t₁, ht₁, y₁, e₁⟩ := contact_before ha ht.2.le hl hra
  have k₁ := h1 t₁ ht₁ y₁ e₁
  obtain ⟨ub, hub, h2⟩ := near_val hb hu h' k₁
  obtain ⟨u₁, hu₁, z₁, f₁⟩ := contact_before hb hu.2.le hl' (r := max rb ub) ⟨hrb.1.trans (le_max_left _ _), max_lt hrb.2 hub.2⟩
  have k₂ := h1' u₁ ⟨(le_max_left _ _).trans_lt hu₁.1, hu₁.2⟩ z₁ f₁
  have k₃ := h2 u₁ ⟨(le_max_right _ _).trans_lt hu₁.1, hu₁.2⟩
  rw [pl_real f₁, Complex.ofReal_re] at k₃
  obtain ⟨tb, htb, h3⟩ := near_val ha ht h k₂
  obtain ⟨t₂, ht₂, y₂, e₂⟩ := contact_before ha ht.2.le hl (r := max t₁ tb) ⟨htb.1.trans (le_max_right _ _), max_lt ht₁.2 htb.2⟩
  have k₄ := h3 t₂ ⟨(le_max_right _ _).trans_lt ht₂.1, ht₂.2⟩
  rw [pl_real e₂, Complex.ofReal_re] at k₄
  have t12 : t₁ < t₂ := (le_max_left _ _).trans_lt ht₂.1
  have hu₁0 : 0 ≤ u₁ := hrb.1.trans ((le_max_left _ _).trans hu₁.1.le)
  have ht₁0 : 0 ≤ t₁ := hra.1.trans ht₁.1.le
  -- the two sets
  set J : Set ℂ := (fun z => z - (z₁ : ℂ)) '' (pl a '' Icc t₁ t₂) with hJ
  have sa : Icc t₁ t₂ ⊆ 𝕀 := Icc_subset_Icc ht₁0 (ht₂.2.le.trans ht.2.le)
  have sb : Icc u₁ u ⊆ 𝕀 := Icc_subset_Icc hu₁0 hu.2.le
  have hJc : IsCompact J := (isCompact_Icc.image_of_continuousOn (ha.pl_cont.mono sa)).image (by fun_prop)
  have hJp : IsPreconnected J := (isPreconnected_Icc.image _ (ha.pl_cont.mono sa)).image _ (by fun_prop)
  have hJi : ∀ z ∈ J, 0 ≤ z.im := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩; simpa using ha.two.up r (sa hr)
  have m₁ : ((y₁ - z₁ : ℝ) : ℂ) ∈ J := ⟨_, ⟨t₁, ⟨le_rfl, t12.le⟩, rfl⟩, by rw [pl_real e₁]; push_cast; rfl⟩
  have m₂ : ((y₂ - z₁ : ℝ) : ℂ) ∈ J := ⟨_, ⟨t₂, ⟨t12.le, le_rfl⟩, rfl⟩, by rw [pl_real e₂]; push_cast; rfl⟩
  obtain ⟨M, hM⟩ := hJc.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ m₁)
  let g : ℝ → ℂ := fun r => ((x + e * r - z₁ : ℝ) : ℂ)
  let K : Set ℂ := (fun z => z - (z₁ : ℂ)) '' (pl b '' Icc u₁ u) ∪ g '' Ici 0
  have hg0 : g 0 = pl b u - z₁ := by rw [pl_real h']; simp [g]
  have hu₁u : u₁ ≤ u := hu₁.2.le
  have hKp : IsPreconnected K := by
    refine IsPreconnected.union (g 0) ⟨_, ⟨u, ⟨hu₁u, le_rfl⟩, rfl⟩, hg0.symm⟩ ⟨0, self_mem_Ici, rfl⟩
      ((isPreconnected_Icc.image _ (hb.pl_cont.mono sb)).image _ (by fun_prop)) (isPreconnected_Ici.image _ (by fun_prop))
  have hKi : ∀ z ∈ K, 0 ≤ z.im := by
    rintro _ (⟨_, ⟨r, hr, rfl⟩, rfl⟩ | ⟨r, hr, rfl⟩)
    · simpa using hb.two.up r (sb hr)
    · exact (Complex.ofReal_im _).ge
  have hK0 : (0 : ℂ) ∈ K := .inl ⟨_, ⟨u₁, ⟨le_rfl, hu₁u⟩, rfl⟩, by rw [pl_real f₁]; exact sub_self _⟩
  let B : ℝ := M + |x - z₁| + 1
  have hB : g B ∈ K := .inr ⟨B, show (0 : ℝ) ≤ B by positivity, rfl⟩
  have hBn : ∀ z ∈ J, ‖z‖ < ‖g B‖ := fun z hz => by
    refine (hM z hz).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h5 := neg_abs_le (x - z₁)
    have h6 := le_abs_self (x - z₁)
    rcases he with rfl | rfl
    · have h7 := le_abs_self (x + 1 * B - z₁)
      simp only [B] at h7 ⊢; linarith
    · have h7 := neg_abs_le (x + -1 * B - z₁)
      simp only [B] at h7 ⊢; linarith
  have hne : (K ∩ J).Nonempty := by
    rcases he with rfl | rfl
    · exact N10_8Fin.cross_far hJc hJp hJi (by linarith : y₁ - z₁ < 0) (by linarith : 0 < y₂ - z₁) m₁ m₂ hKp hKi hK0 hB hBn
    · exact N10_8Fin.cross_far hJc hJp hJi (by linarith : y₂ - z₁ < 0) (by linarith : 0 < y₁ - z₁) m₂ m₁ hKp hKi hK0 hB hBn
  obtain ⟨z, hz, _, ⟨r, hr, rfl⟩, hrz⟩ := hne
  have hrt : r < t := hr.2.trans_lt ht₂.2
  refine ⟨r, ⟨ht₁0.trans hr.1, hrt⟩, ?_⟩
  rcases hz with ⟨_, ⟨v, hv, rfl⟩, h5⟩ | ⟨ρ, hρ, h5⟩
  · refine ⟨v, sb hv, ?_⟩
    rw [← ha.pt_pl (sa hr), ← hb.pt_pl (sb hv)]
    exact congrArg pt (sub_left_injective (hrz.trans h5.symm))
  · exfalso
    have h6 : pl a r = ((x + e * ρ : ℝ) : ℂ) := by
      have : pl a r - z₁ = ((x + e * ρ - z₁ : ℝ) : ℂ) := hrz.trans h5.symm
      rw [← sub_eq_zero] at this ⊢
      rw [← this]; push_cast; ring
    have h7 := h1 r ⟨ht₁.1.trans_le hr.1, hrt⟩ (x + e * ρ) (by rw [← ha.pt_pl (sa hr), h6]; rfl)
    have h8 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have h9 : (0 : ℝ) ≤ ρ := hρ
    nlinarith

/-- An arm which misses the rational points is in the half-plane at some time of every interval. -/
theorem inner_time (ha : Arm s a) (hQ : ∀ q : ℚ, realPt q ∉ a.trace) {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) (ht : t ≤ 1) :
    ∃ r' ∈ Icc r t, a.run r' ∈ half := by
  by_contra hcon
  push Not at hcon
  have sI : Icc r t ⊆ 𝕀 := Icc_subset_Icc hr ht
  have h1 : ∀ r' ∈ Icc r t, (pl a r').im = 0 := fun r' hr' =>
    le_antisymm (not_lt.1 fun h => hcon r' hr' (by rw [← ha.pt_pl (sI hr')]; exact mem_half_pt.2 h)) (ha.two.up r' (sI hr'))
  have h2 : (pl a r).re ≠ (pl a t).re := fun e => hrt.ne (ha.pl_inj (sI ⟨le_rfl, hrt.le⟩) (sI ⟨hrt.le, le_rfl⟩)
    (Complex.ext e (by rw [h1 r ⟨le_rfl, hrt.le⟩, h1 t ⟨hrt.le, le_rfl⟩])))
  have hc : ContinuousOn (fun r' => (pl a r').re) (Icc r t) := Complex.continuous_re.comp_continuousOn (ha.pl_cont.mono sI)
  have key : ∀ q : ℚ, (q : ℝ) ∈ (fun r' => (pl a r').re) '' Icc r t → False := fun q ⟨r', hr', e⟩ => by
    refine hQ q ⟨r', sI hr', ?_⟩
    rw [← ha.pt_pl (sI hr')]
    exact congrArg pt (Complex.ext (by simpa using e) (by simpa using h1 r' hr'))
  rcases lt_or_gt_of_ne h2 with h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    exact key q (intermediate_value_Icc hrt.le hc ⟨hq1.le, hq2.le⟩)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    exact key q (intermediate_value_Icc' hrt.le hc ⟨hq1.le, hq2.le⟩)

/-- **Two arms at the same point of the wrong shore have joined before.** -/
theorem before_shore (hF : Fam d R) (ha : Arm s a) (hb : Arm s b) (haH : Helped a d R) (hbH : Helped b d R)
    (hp : ∀ i, pt (d i) ≠ a.start → a.start ∉ (R i).trace) (hp' : ∀ i, pt (d i) ≠ b.start → b.start ∉ (R i).trace)
    (hP : ∀ i j, d i ≠ d j → ∀ x ∈ s.opp.ray, (R i).finish = realPt x → (R j).finish = realPt x →
      ((R i).trace ∩ (R j).trace ∩ half).Nonempty)
    (hM : ∀ j, pt (d j) ≠ a.start → ∀ x ∈ s.opp.ray, (R j).finish = realPt x → ∀ t ∈ 𝕀, a.run t = realPt x → ¬ Lands a t →
      ((R j).trace ∩ a.trace ∩ half).Nonempty)
    (hM' : ∀ j, pt (d j) ≠ b.start → ∀ x ∈ s.opp.ray, (R j).finish = realPt x → ∀ t ∈ 𝕀, b.run t = realPt x → ¬ Lands b t →
      ((R j).trace ∩ b.trace ∩ half).Nonempty) {e : ℝ} (he : e = 1 ∨ e = -1) {t u x : ℝ}
    (hS : ¬ Lands a t → Side1 e a t x) (hS' : ¬ Lands b u → Side1 e b u x) (hQ : ∀ q : ℚ, realPt q ∉ a.trace)
    (hJ : ∀ t ∈ 𝕀, ∀ v ∈ 𝕀, a.run t = b.run v → Joins a t b v) (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) (hx : x ∈ s.opp.ray)
    (h : a.run t = realPt x) (h' : b.run u = realPt x) : ∃ r ∈ Ico 0 t, ∃ v ∈ Ico 0 u, a.run r ∈ half ∧ Joins a r b v := by
  have hn : a.run t ∉ half := h ▸ real_not_half x
  have hn' : b.run u ∉ half := h' ▸ real_not_half x
  have hfa : a.finish ∉ half := shore_not_half ha.finish
  have hfb : b.finish ∉ half := shore_not_half hb.finish
  have ht1 : t ∈ 𝕀 := Ioo_subset_Icc_self ht
  have hu1 : u ∈ 𝕀 := Ioo_subset_Icc_self hu
  -- a common point before the contact on one of the arms is enough
  have key : ∀ r ∈ 𝕀, ∀ v ∈ 𝕀, a.run r = b.run v → r < t ∨ v < u → a.run r ∈ half →
      ∃ r ∈ Ico 0 t, ∃ v ∈ Ico 0 u, a.run r ∈ half ∧ Joins a r b v := fun r hr v hv e1 e2 e3 => by
    have hj := hJ r hr v hv e1
    rcases e2 with e2 | e2
    · exact ⟨r, ⟨hr.1, e2⟩, v, ⟨hv.1, time_lt (Same.symm hj) hb.simple ha.simple hv ⟨hr.1, e2⟩ ht1.2 hu1 (h'.trans h.symm)⟩, e3, hj⟩
    · exact ⟨r, ⟨hr.1, time_lt hj ha.simple hb.simple hr ⟨hv.1, e2⟩ hu1.2 ht1 (h.trans h'.symm)⟩, v, ⟨hv.1, e2⟩, e3, hj⟩
  by_cases hl : Lands a t
  · obtain ⟨i, hi, t₁, ht₁, g1, q, hq, g2⟩ := help_land haH ha.simple hF.simple ht1.2 hn hl b.start
    have e1 : (R i).run 1 = realPt x :=
      (g2.finish ha.simple (hF.simple i) ht₁.1.le ht₁.2.le ht1.2 hq.1 hq.2.le le_rfl).symm.trans h
    have hm : ((R i).trace ∩ b.trace ∩ half).Nonempty := by
      by_cases hl' : Lands b u
      · obtain ⟨j, hj, t₂, ht₂, g1', q', hq', g2'⟩ := help_land hbH hb.simple hF.simple hu1.2 hn' hl' (pt (d i))
        have hij : d j ≠ d i := fun e => hj (by rw [e])
        have e2 : (R j).run 1 = realPt x :=
          (g2'.finish hb.simple (hF.simple j) ht₂.1.le ht₂.2.le hu1.2 hq'.1 hq'.2.le le_rfl).symm.trans h'
        obtain ⟨m, ⟨⟨p, hp, hpm⟩, p', hp', hpm'⟩, hm⟩ := hP j i hij x hx e2 e1
        have hp1 : p < 1 := hp.2.lt_of_ne fun e => real_not_half x (by rw [← e2, ← e, hpm]; exact hm)
        obtain ⟨r, hr, k1, k2, k3⟩ := late_pt hb.simple (hF.simple j) ht₂.1.le ht₂.2 hu1.2 g1' hq' g2' ⟨hp.1, hp1⟩
          (hF.same j i hij p hp p' hp' (hpm.trans hpm'.symm) (hpm ▸ hm))
        exact ⟨_, ⟨image_mono (Icc_subset_Icc_left hp'.1) k2, ⟨r, ⟨ht₂.1.le.trans hr.1, hr.2.le.trans hu1.2⟩, rfl⟩⟩, k1⟩
      · exact hM' i hi x hx e1 u hu1 h' hl'
    obtain ⟨r, hr, v, hv, k1, k2⟩ := late_common hF ha.simple hb.simple hfb hbH (hp' i hi) ht₁.1.le ht₁.2 ht1.2 g1 hq g2 hn hm
    exact key r ⟨hr.1, hr.2.le.trans ht1.2⟩ v hv k1 (.inl hr.2) k2
  · by_cases hl' : Lands b u
    · obtain ⟨j, hj, t₂, ht₂, g1', q', hq', g2'⟩ := help_land hbH hb.simple hF.simple hu1.2 hn' hl' a.start
      have e2 : (R j).run 1 = realPt x :=
        (g2'.finish hb.simple (hF.simple j) ht₂.1.le ht₂.2.le hu1.2 hq'.1 hq'.2.le le_rfl).symm.trans h'
      obtain ⟨v, hv, r, hr, k1, k2⟩ := late_common hF hb.simple ha.simple hfa haH (hp j hj) ht₂.1.le ht₂.2 hu1.2 g1' hq' g2' hn'
        (hM j hj x hx e2 t ht1 h hl)
      exact key r hr v ⟨hv.1, hv.2.le.trans hu1.2⟩ k1.symm (.inr hv.2) (k1 ▸ k2)
    · obtain ⟨r, hr, v, hv, k1⟩ := cross_side ha hb he ht hu h h' hl hl' (hS hl) (hS' hl')
      have hr1 : r ∈ 𝕀 := ⟨hr.1, hr.2.le.trans ht1.2⟩
      obtain ⟨r', hr', k2⟩ := inner_time ha hQ hr.1 hr.2 ht1.2
      have k3 : a.run r' ∈ b.run '' Icc v 1 := by rw [← (hJ r hr1 v hv k1).2]; exact ⟨r', ⟨hr'.1, hr'.2.trans ht1.2⟩, rfl⟩
      obtain ⟨v', hv', k4⟩ := k3
      exact key r' ⟨hr.1.trans hr'.1, hr'.2.trans ht1.2⟩ v' ⟨hv.1.trans hv'.1, hv'.2⟩ k4.symm
        (.inl (hr'.2.lt_of_ne fun e => hn (e ▸ k2))) k2

end IGBlueprint.Lib.N43_4Fin
