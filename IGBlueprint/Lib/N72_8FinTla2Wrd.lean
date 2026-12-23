import IGBlueprint.Lib.N72_8FinTtlDefs
import IGBlueprint.Lib.N72_8FinTlaLow
import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.Lib.N8_4FinSplit

/-!
# Node 72.8, `LapStep`: a countable list of words for the partner

`wrd k c`: the word with the height `λ` on the right, and on the left finitely many heights from a list, which change at rational points. `exists_code`: a function which is locally constant,
with values in the list, near a compact set of negative numbers is given there by a code without marks in the set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N65_1Fin (lam_pos)

variable {k d : ℝ} {ℋ : Set ℝ}

/-- The heights: `-λ` and `λ` at first, and the value `η` on the left of `m` for each entry `(m, η)`; the first entry of the list counts. -/
def stp (k : ℝ) : List (ℚ × ℋ) → ℝ → ℝ
  | [], t => if t < 0 then -lam k else lam k
  | (m, η) :: c, t => if t < m then η else stp k c t

def cms (c : List (ℚ × ℋ)) : Finset ℝ := insert 0 (c.map fun p => (p.1 : ℝ)).toFinset

def cst (k : ℝ) (c : List (ℚ × ℋ)) : Steps := ⟨stp k c, cms c⟩

def wrd (k : ℝ) (c : List (ℚ × ℋ)) : Word := (cst k c).word k 0 0

theorem mem_cms {c : List (ℚ × ℋ)} {x : ℝ} : x ∈ cms c ↔ x = 0 ∨ ∃ p ∈ c, (p.1 : ℝ) = x := by simp [cms]

theorem cst_valid (c : List (ℚ × ℋ)) : (cst k c).valid := by
  show ∀ y ∉ cms c, ∀ᶠ z in 𝓝 y, stp k c z = stp k c y
  induction c with
  | nil =>
    intro y hy
    have h0 : y ≠ 0 := fun h => hy (mem_cms.2 (Or.inl h))
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      simp only [stp, h, show z < 0 from hz, ite_true]
    · filter_upwards [Ioi_mem_nhds h] with z hz
      simp only [stp, not_lt.2 h.le, not_lt.2 (le_of_lt (show 0 < z from hz)), ite_false]
  | cons p c ih =>
    obtain ⟨m, η⟩ := p
    intro y hy
    have h0 : y ≠ m := fun h => hy (mem_cms.2 (Or.inr ⟨_, List.mem_cons_self, h.symm⟩))
    have h1 : y ∉ cms c := fun h => hy (by
      rcases mem_cms.1 h with h | ⟨p, hp, h⟩
      · exact mem_cms.2 (Or.inl h)
      · exact mem_cms.2 (Or.inr ⟨p, List.mem_cons_of_mem _ hp, h⟩))
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      simp only [stp, h, show z < m from hz, ite_true]
    · filter_upwards [Ioi_mem_nhds h, ih y h1] with z hz hz'
      simp only [stp, not_lt.2 h.le, not_lt.2 (le_of_lt (show (m : ℝ) < z from hz)), ite_false, hz']

/-- Codes with all marks negative. -/
def Neg (c : List (ℚ × ℋ)) : Prop := ∀ p ∈ c, (p.1 : ℝ) < 0

theorem stp_pos {c : List (ℚ × ℋ)} (hc : Neg c) {t : ℝ} (ht : 0 ≤ t) : stp k c t = lam k := by
  induction c with
  | nil => simp only [stp, not_lt.2 ht, ite_false]
  | cons p c ih =>
    obtain ⟨m, η⟩ := p
    have h1 : ¬t < m := not_lt.2 ((hc _ List.mem_cons_self).le.trans ht)
    simp only [stp, h1, ite_false]
    exact ih fun p hp => hc p (List.mem_cons_of_mem _ hp)

/-- On the left all heights are in the list, or `-λ`. -/
theorem stp_neg {c : List (ℚ × ℋ)} {t : ℝ} (ht : t < 0) : stp k c t = -lam k ∨ stp k c t ∈ ℋ := by
  induction c with
  | nil => left; simp only [stp, ht, ite_true]
  | cons p c ih =>
    obtain ⟨m, η⟩ := p
    by_cases h : t < m
    · right; simp only [stp, h, ite_true]; exact η.2
    · simp only [stp, h, ite_false]; exact ih

/-- Below all marks the height is constant. -/
theorem stp_below {c : List (ℚ × ℋ)} {s t t' : ℝ} (hc : ∀ p ∈ c, s ≤ (p.1 : ℝ)) (hs : s ≤ 0) (ht : t < s) (ht' : t' < s) : stp k c t = stp k c t' := by
  cases c with
  | nil => simp only [stp, ht.trans_le hs, ht'.trans_le hs, ite_true]
  | cons p c =>
    obtain ⟨m, η⟩ := p
    have := hc _ List.mem_cons_self
    simp only [stp, ht.trans_le this, ht'.trans_le this, ite_true]

theorem wrd_marks {c : List (ℚ × ℋ)} {x : ℝ} (hx : x ∉ cms c) : x ∉ (wrd k c).marks := fun h => by
  rcases (N5_2Fin.word_marks (cst_valid c) k 0 0 x).1 h with h | h
  · exact hx (mem_cms.2 (Or.inl h))
  · have h1 : x + 0 ∉ (cst k c).changes := by rw [add_zero]; exact hx
    exact h ((N5_2Fin.lim_eq_of_notMem (cst_valid c) h1).1.trans (N5_2Fin.lim_eq_of_notMem (cst_valid c) h1).2.symm)

theorem wrd_heights (hk : 0 < k) {c : List (ℚ × ℋ)} {x : ℝ} (hx : x ∉ cms c) : (wrd k c).heights k x = stp k c x := by
  have h0 : x ≠ 0 := fun h => hx (mem_cms.2 (Or.inl h))
  have := N5_2Fin.heights_value hk (cst_valid (k := k) c) 0 0 h0 (by rw [add_zero]; exact hx)
  rw [zero_mul, add_zero, add_zero] at this; exact this

/-- **The words of the list are legal**, if all heights in the list are less than `λ`. -/
theorem wrd_legal (hk : 0 < k) (hH : ∀ η ∈ ℋ, η < lam k) {c : List (ℚ × ℋ)} (hc : Neg c) :
    (wrd k c).legal ∧ (∀ r, 0 ≤ r → (wrd k c).cum .right r = 0) ∧ Clean k (wrd k c) := by
  have hl := lam_pos hk
  have hv := cst_valid (k := k) c
  have hr : ∀ r : ℝ, 0 ≤ r → (wrd k c).cum .right r = 0 := fun r hr => by
    have h1 := N5_2Fin.cum_right_lim hk hv 0 0 hr
    have h2 : N5_2Fin.limR (cst k c).value (r + 0) = lam k := N5_2Fin.limR_eq (by
      rw [add_zero]
      filter_upwards [self_mem_nhdsWithin] with z hz using stp_pos hc (hr.trans (le_of_lt hz)))
    rw [h2, zero_mul, add_zero] at h1
    change lam k * (1 + (wrd k c).cum .right r) = lam k at h1
    have h3 : lam k * (wrd k c).cum .right r = 0 := by linarith [h1, mul_add (lam k) 1 ((wrd k c).cum .right r)]
    exact (mul_eq_zero.1 h3).resolve_left hl.ne'
  refine ⟨⟨N5_2.word_ordered _ _ _ _, fun s r hr0 => ?_⟩, hr, fun y hy => ?_⟩
  · cases s
    · have h1 := N5_2Fin.cum_left_lim hk hv 0 0 hr0
      obtain ⟨z, hz1, hz2⟩ := ((N5_2Fin.eventually_limL hv (-r + 0)).and self_mem_nhdsWithin).exists
      have hz0 : z < 0 := lt_of_lt_of_le hz2 (by linarith)
      rw [zero_mul, add_zero, ← hz1.2] at h1
      have h2 : stp k c z < lam k := by
        rcases stp_neg (k := k) (c := c) hz0 with h | h
        · rw [h]; linarith
        · exact hH _ h
      have h3 : -lam k * (1 + (wrd k c).cum .left r) < lam k := by rw [show (wrd k c).cum .left r = ((cst k c).word k 0 0).cum .left r from rfl, h1]; exact h2
      nlinarith
    · rw [hr r hr0]; norm_num
  · have h1 : y ∉ cms c := fun h => by
      rcases mem_cms.1 h with h | ⟨p, hp, h⟩
      · exact hy.ne' h
      · linarith [hc p hp]
    exact ⟨wrd_marks h1, by rw [wrd_heights hk h1, stp_pos hc hy.le]⟩

theorem low_ordered {w : Word} (h : w.ordered) : (Tsn.low k d w).ordered := by
  rw [N8_4Fin.ordered_iff] at h ⊢
  intro s
  obtain ⟨h1, h2⟩ := h s
  cases s
  · refine ⟨List.pairwise_cons.2 ⟨fun p hp => by simpa using h2 p hp, h1⟩, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · exact h2 p hp
  · refine ⟨List.pairwise_cons.2 ⟨fun p hp => by simpa using h2 p hp, h1⟩, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · exact h2 p hp

theorem wrd_low (hk : 0 < k) (hH : ∀ η ∈ ℋ, η < lam k) {c : List (ℚ × ℋ)} (hc : Neg c) (hd : 0 < d) (hd' : d < 2 * lam k) : (Tsn.low k d (wrd k c)).legal := by
  have hl := lam_pos hk
  obtain ⟨h1, h2, -⟩ := wrd_legal hk hH hc
  have h3 : 0 < d / lam k := div_pos hd hl
  have h4 : d / lam k < 2 := (div_lt_iff₀ hl).2 hd'
  have hcum : ∀ s r, 0 ≤ r → -2 < (Tsn.low k d (wrd k c)).cum s r := fun s r hr => by
    rw [Tsn.Tla.low_cum s hr]
    cases s
    · have := h1.2 .left r hr
      simp only [Side.sign]; linarith
    · rw [h2 r hr]; simp only [Side.sign]; linarith
  exact ⟨low_ordered h1.1, hcum⟩

/-- The function `f` is given by the code near the points of `K` from `s` on. -/
def Fits (k : ℝ) (K : Set ℝ) (f : ℝ → ℝ) (s : ℝ) (c : List (ℚ × ℋ)) : Prop := Neg c ∧ (∀ p ∈ c, s ≤ (p.1 : ℝ)) ∧
  ∀ x ∈ K, s ≤ x → x < 0 → ∃ r > 0, ∀ t ∈ Ioo (x - r) (x + r), t ∉ cms c ∧ stp k c t = f t

theorem fits_step {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ} {s s' : ℝ} (hs : s < 0) (hss : s' ≤ s) {U : Set ℝ} (hU : IsOpen U) (hsU : Icc s' s ⊆ U)
    (h : (∀ x ∈ U, x ∉ K) ∨ ∃ η ∈ ℋ, ∀ t ∈ U, f t = η) {c : List (ℚ × ℋ)} (hc : Fits k K f s c) : ∃ c' : List (ℚ × ℋ), Fits k K f s' c' := by
  obtain ⟨h1, h2, h3⟩ := hc
  by_cases hne : (K ∩ Ico s' s).Nonempty
  swap
  · exact ⟨c, h1, fun p hp => hss.trans (h2 p hp), fun x hx hsx hx0 => h3 x hx (not_lt.1 fun h => hne ⟨x, hx, hsx, h⟩) hx0⟩
  obtain ⟨y, hyK, hy⟩ := hne
  obtain ⟨η, hη, hf⟩ := h.resolve_left fun h => h y (hsU ⟨hy.1, hy.2.le⟩) hyK
  by_cases hsK : s ∈ K
  · refine ⟨c, h1, fun p hp => hss.trans (h2 p hp), fun x hx hsx hx0 => ?_⟩
    rcases le_or_gt s x with h | h
    · exact h3 x hx h hx0
    · obtain ⟨r, hr, h4⟩ := h3 s hsK le_rfl hs
      obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 hU s (hsU ⟨hss, le_rfl⟩)
      rw [Real.ball_eq_Ioo] at h5
      set u := s - min r ε / 2 with hu
      have hm : 0 < min r ε := lt_min hr hε
      have hu1 : u < s := by linarith
      have hu2 : stp k c u = η := by
        rw [(h4 u ⟨by linarith [min_le_left r ε], by linarith⟩).2]
        exact hf u (h5 ⟨by linarith [min_le_right r ε], by linarith⟩)
      obtain ⟨δ, hδ, h6⟩ := Metric.isOpen_iff.1 (hU.inter isOpen_Iio) x ⟨hsU ⟨hsx, h.le⟩, h⟩
      rw [Real.ball_eq_Ioo] at h6
      refine ⟨δ, hδ, fun t ht => ⟨fun hm => ?_, ?_⟩⟩
      · have ht2 : t < s := (h6 ht).2
        rcases mem_cms.1 hm with h7 | ⟨p, hp, h7⟩
        · linarith
        · linarith [h2 p hp]
      · rw [stp_below h2 hs.le (h6 ht).2 hu1, hu2, hf t (h6 ht).1]
  · obtain ⟨x₁, hx₁, hmax⟩ := (hK.inter_right (isClosed_Icc (a := s') (b := s))).exists_isGreatest ⟨y, hyK, hy.1, hy.2.le⟩
    have hx₁s : x₁ < s := lt_of_le_of_ne hx₁.2.2 fun h => hsK (h ▸ hx₁.1)
    obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn hx₁s
    refine ⟨(m, ⟨η, hη⟩) :: c, fun p hp => ?_, fun p hp => ?_, fun x hx hsx hx0 => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hm2.trans hs
      · exact h1 p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hx₁.2.1.trans hm1.le
      · exact hss.trans (h2 p hp)
    · have hmem : ∀ t : ℝ, t ∈ cms ((m, (⟨η, hη⟩ : ℋ)) :: c) → t = m ∨ t ∈ cms c := fun t ht => by
        rcases mem_cms.1 ht with h | ⟨p, hp, h⟩
        · exact Or.inr (mem_cms.2 (Or.inl h))
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact Or.inl h.symm
          · exact Or.inr (mem_cms.2 (Or.inr ⟨p, hp, h⟩))
      rcases le_or_gt s x with h | h
      · obtain ⟨r, hr, h4⟩ := h3 x hx h hx0
        refine ⟨min r (x - m), lt_min hr (by linarith), fun t ht => ?_⟩
        have ht1 : (m : ℝ) < t := by linarith [ht.1, min_le_right r (x - m)]
        obtain ⟨h5, h6⟩ := h4 t ⟨by linarith [ht.1, min_le_left r (x - m)], by linarith [ht.2, min_le_left r (x - m)]⟩
        refine ⟨fun hh => (hmem t hh).elim (fun e => ht1.ne' e) h5, ?_⟩
        simp only [stp, not_lt.2 ht1.le, ite_false]; exact h6
      · have hxm : x < m := (hmax ⟨hx, hsx, h.le⟩).trans_lt hm1
        obtain ⟨δ, hδ, h6⟩ := Metric.isOpen_iff.1 (hU.inter isOpen_Iio) x ⟨hsU ⟨hsx, h.le⟩, hxm⟩
        rw [Real.ball_eq_Ioo] at h6
        refine ⟨δ, hδ, fun t ht => ?_⟩
        have ht1 : t < m := (h6 ht).2
        refine ⟨fun hh => (hmem t hh).elim (fun e => ht1.ne e) fun hh => ?_, ?_⟩
        · rcases mem_cms.1 hh with h7 | ⟨p, hp, h7⟩
          · linarith
          · linarith [h2 p hp]
        · simp only [stp, ht1, ite_true]; exact (hf t (h6 ht).1).symm

/-- **A code for a locally constant function** near a compact set. -/
theorem exists_code {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ} (hf : ∀ x ∈ K, x < 0 → ∃ r > 0, ∃ η ∈ ℋ, ∀ t ∈ Ioo (x - r) (x + r), f t = η)
    (h0 : ∃ ε > 0, ∀ t ∈ Ioo (-ε) 0, f t = -lam k) :
    ∃ c : List (ℚ × ℋ), Neg c ∧ ∀ x ∈ K, x < 0 → ∃ r > 0, ∀ t ∈ Ioo (x - r) (x + r), t ∉ cms c ∧ stp k c t = f t := by
  obtain ⟨ε, hε, h0⟩ := h0
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  set b := -(ε / 2) with hb
  set a := min b (-M) with ha
  have hb0 : b < 0 := by linarith
  have hab : a ≤ b := min_le_left _ _
  have hstart : Fits k K f b ([] : List (ℚ × ℋ)) := by
    refine ⟨fun p hp => absurd hp List.not_mem_nil, fun p hp => absurd hp List.not_mem_nil, fun x _ hx hx0 => ⟨min (-x) (ε / 2), lt_min (by linarith) (by linarith), fun t ht => ?_⟩⟩
    have ht0 : t < 0 := by linarith [ht.2, min_le_left (-x) (ε / 2)]
    have ht1 : -ε < t := by linarith [ht.1, min_le_right (-x) (ε / 2)]
    refine ⟨fun h => ?_, ?_⟩
    · rcases mem_cms.1 h with h | ⟨p, hp, -⟩
      · exact ht0.ne h
      · exact absurd hp List.not_mem_nil
    · rw [h0 t ⟨ht1, ht0⟩]; simp only [stp, ht0, ite_true]
  have hcov : ∀ x : Icc a b, ∃ U : Set ℝ, IsOpen U ∧ (x : ℝ) ∈ U ∧ ((∀ y ∈ U, y ∉ K) ∨ ∃ η ∈ ℋ, ∀ t ∈ U, f t = η) := fun x => by
    by_cases hx : (x : ℝ) ∈ K
    · obtain ⟨r, hr, η, hη, h1⟩ := hf x hx (x.2.2.trans_lt hb0)
      exact ⟨Ioo (x - r) (x + r), isOpen_Ioo, ⟨by linarith, by linarith⟩, Or.inr ⟨η, hη, h1⟩⟩
    · exact ⟨Kᶜ, hK.isClosed.isOpen_compl, hx, Or.inl fun y hy => hy⟩
  choose U hU hxU hU' using hcov
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab (c := fun x => Subtype.val ⁻¹' U x)
    (fun x => (hU x).preimage continuous_subtype_val) (fun x _ => mem_iUnion.2 ⟨x, hxU x⟩)
  have key : ∀ j ≤ m, ∃ c : List (ℚ × ℋ), Fits k K f (t (m - j)) c := by
    intro j
    induction j with
    | zero => intro _; refine ⟨[], ?_⟩; rw [Nat.sub_zero, hm m le_rfl]; exact hstart
    | succ j ih =>
      intro hj
      obtain ⟨c, hc⟩ := ih (by omega)
      have e : m - j = m - (j + 1) + 1 := by omega
      obtain ⟨i, hi⟩ := htc (m - (j + 1))
      refine fits_step hK ((t (m - j)).2.2.trans_lt hb0) (htm (by omega)) (hU i) (fun x hx => ?_) (hU' i) hc
      have hx' : x ∈ Icc a b := ⟨(t _).2.1.trans hx.1, hx.2.trans (t _).2.2⟩
      exact hi (show (⟨x, hx'⟩ : Icc a b) ∈ _ from ⟨hx.1, by rw [← e]; exact hx.2⟩)
  obtain ⟨c, h1, -, h3⟩ := key m le_rfl
  refine ⟨c, h1, fun x hx hx0 => h3 x hx ?_ hx0⟩
  rw [Nat.sub_self, ht0]
  have := mem_closedBall_zero_iff.1 (hM hx)
  rw [Real.norm_eq_abs] at this
  exact (min_le_right _ _).trans (abs_le.1 this).1

/-- The words of the codes are countably many. -/
theorem wrd_countable (h : ℋ.Countable) : (range fun c : List (ℚ × ℋ) => wrd k c).Countable := by
  have := h.to_subtype
  exact countable_range _

end IGBlueprint.Lib.N72_8Fin.Ttl
