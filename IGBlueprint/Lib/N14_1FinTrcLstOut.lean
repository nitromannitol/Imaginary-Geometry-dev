import IGBlueprint.Lib.N14_1FinTrcLstOne

/-!
# Every crosscut with both ends on one ray has an outer chart

`exists_out`. The chart is `mo ∘ m ∘ mo`, with the inner chart `m` of `inner`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcLst
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N6_4Fin (rl)
open IGBlueprint.Lib.N77_3Fin.Sup (rl_of real_rl)

local notation "I" => unitInterval

/-- The source interval of the cut. -/
theorem cut_iff {X x : ℝ} (hX : 1 < |X|) : |X - 1 / x| < 1 ↔ x ∈ Ioo (1 / (X + 1)) (1 / (X - 1)) := by
  rcases lt_abs.1 hX with h | h
  · have h1 : 0 < X + 1 := by linarith
    have h2 : 0 < X - 1 := by linarith
    constructor
    · intro h3
      obtain ⟨h4, h5⟩ := abs_lt.1 h3
      have h6 : 0 < 1 / x := by linarith
      have h7 : 0 < x := one_div_pos.1 h6
      constructor
      · rw [div_lt_comm₀ h1 h7]; linarith
      · rw [lt_div_comm₀ h7 h2]; linarith
    · rintro ⟨h3, h4⟩
      have h7 : 0 < x := (one_div_pos.2 h1).trans h3
      rw [div_lt_comm₀ h1 h7] at h3
      rw [lt_div_comm₀ h7 h2] at h4
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have h1 : X + 1 < 0 := by linarith
    have h2 : X - 1 < 0 := by linarith
    have k1 : ∀ {u v : ℝ}, u < 0 → v < 0 → (1 / u < v ↔ 1 / v < u) := fun {u v} hu hv => by
      rw [div_lt_iff_of_neg hu, div_lt_iff_of_neg hv, mul_comm]
    have k2 : ∀ {u v : ℝ}, u < 0 → v < 0 → (v < 1 / u ↔ u < 1 / v) := fun {u v} hu hv => by
      rw [lt_div_iff_of_neg hu, lt_div_iff_of_neg hv, mul_comm]
    constructor
    · intro h3
      obtain ⟨h4, h5⟩ := abs_lt.1 h3
      have h6 : 1 / x < 0 := by linarith
      have h7 : x < 0 := one_div_neg.1 h6
      exact ⟨(k1 h1 h7).2 (by linarith), (k2 h2 h7).2 (by linarith)⟩
    · rintro ⟨h3, h4⟩
      have h7 : x < 0 := h4.trans (one_div_neg.2 h2)
      have h5 := (k1 h1 h7).1 h3
      have h6 := (k2 h2 h7).1 h4
      exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem cut_pos {X : ℝ} (hX : 1 < |X|) : (0 < 1 / (X + 1) ∨ 1 / (X - 1) < 0) ∧ 1 / X ∈ Ioo (1 / (X + 1)) (1 / (X - 1)) := by
  have h0 : X ≠ 0 := by rintro rfl; norm_num at hX
  refine ⟨?_, (cut_iff hX).1 (by rw [one_div_one_div, sub_self, abs_zero]; exact one_pos)⟩
  rcases lt_abs.1 hX with h | h
  · exact .inl (one_div_pos.2 (by linarith))
  · exact .inr (one_div_neg.2 (by linarith))

/-- The points outside `(c, b)` are those which the Moebius map takes to the segment. -/
theorem seg_iff {b c p y : ℝ} (hcp : c < p) (hpb : p < b) (hA : 0 < p ^ 2) (hy : y ≠ p) :
    -p - p ^ 2 / (y - p) ∈ Icc (-p - p ^ 2 / (b - p)) (-p - p ^ 2 / (c - p)) ↔ y ∉ Ioo c b := by
  have hb : 0 < b - p := sub_pos.2 hpb
  have hc : c - p < 0 := sub_neg.2 hcp
  have e : ∀ u v : ℝ, -p - u ≤ -p - v ↔ v ≤ u := fun u v => by constructor <;> intro h <;> linarith
  rw [mem_Icc, e, e]
  rcases lt_or_gt_of_ne hy with h | h
  · have h' : y - p < 0 := sub_neg.2 h
    constructor
    · rintro ⟨_, h2⟩ ⟨h3, _⟩
      rw [div_le_iff_of_neg hc, div_mul_eq_mul_div, div_le_iff_of_neg h'] at h2
      nlinarith
    · intro hn
      have h3 : y ≤ c := not_lt.1 fun h3 => hn ⟨h3, h.trans hpb⟩
      refine ⟨(div_neg_of_pos_of_neg hA h').le.trans (div_pos hA hb).le, ?_⟩
      rw [div_le_iff_of_neg hc, div_mul_eq_mul_div, div_le_iff_of_neg h']
      nlinarith
  · have h' : 0 < y - p := sub_pos.2 h
    constructor
    · rintro ⟨h2, _⟩ ⟨_, h3⟩
      rw [div_le_div_iff₀ h' hb] at h2
      nlinarith
    · intro hn
      have h3 : b ≤ y := not_lt.1 fun h3 => hn ⟨hcp.trans h, h3⟩
      exact ⟨div_le_div_of_nonneg_left hA.le hb (by linarith), (div_neg_of_pos_of_neg hA hc).le.trans (div_pos hA h').le⟩

/-- **The outer chart of a crosscut.** -/
theorem exists_out {κ : ℝ → ℂ} {b c : ℝ} (hc : ContinuousOn κ I) (hi : InjOn κ I) (h0 : κ 0 = b) (h1 : κ 1 = c) (hu : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (κ t).im)
    (hbc : (0 < c ∧ c < b) ∨ (b < c ∧ c < 0)) : ∃ ψ g, Out (pt '' (κ '' I)) (min b c) (max b c) ψ g := by
  set p := (b + c) / 2 with hp
  have hp' : (0 < c ∧ c < p ∧ p < b) ∨ (b < p ∧ p < c ∧ c < 0) := by
    rcases hbc with h | h
    · exact .inl ⟨h.1, by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith, h.2⟩
  clear_value p
  obtain ⟨m, X, s, y₁, y₀, hm, mp, mX, hX, mc, hs, e1, e0, ms, ms', mr, mseg, -⟩ := inner hc hi h0 h1 hu hp'
  set K := pt '' (κ '' I) with hK
  set lo := min b c with hlo
  set hi' := max b c with hhi
  have hp0 : p ≠ 0 := by rcases hp' with h | h <;> [exact (h.1.trans h.2.1).ne'; exact (h.2.1.trans h.2.2).ne]
  have hA : 0 < p ^ 2 := by positivity
  have hlp : lo < p ∧ p < hi' := by
    rcases hp' with h | h
    · rw [hlo, hhi, min_eq_right (h.2.1.trans h.2.2).le, max_eq_left (h.2.1.trans h.2.2).le]; exact h.2
    · rw [hlo, hhi, min_eq_left (h.1.trans h.2.1).le, max_eq_right (h.1.trans h.2.1).le]; exact ⟨h.1, h.2.1⟩
  have h00 : (0 : ℝ) ∉ Ioo lo hi' := by
    rintro ⟨h3, h4⟩
    rcases hbc with h | h
    · rw [hlo, min_eq_right h.2.le] at h3; linarith [h.1]
    · rw [hhi, max_eq_right h.1.le] at h4; linarith [h.2]
  have hX0 : X ≠ 0 := by rintro rfl; norm_num at hX
  -- the two outer maps
  set M := mo (p ^ 2) p p with hM
  set M' := mo (p ^ 2) (-p) (-p) with hM'
  have mm : ∀ z, M (M' z) = z := mo_mo hA p p
  have mm' : ∀ z, M' (M z) = z := fun z => by have := mo_mo hA (-p) (-p) z; rwa [neg_neg] at this
  set V := mo 1 X 0 with hV
  set V' := mo 1 (-0) (-X) with hV'
  have vv : ∀ z, V (V' z) = z := mo_mo one_pos X 0
  have M'y : ∀ {y : ℝ}, y ≠ p → M' (realPt y) = realPt (-p - p ^ 2 / (y - p)) := fun {y} h => by
    rw [hM', mo_real _ _ _ (by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 h), ← sub_eq_add_neg]
  have hseg : ∀ {y : ℝ}, y ≠ p → (-p - p ^ 2 / (y - p) ∈ uIcc y₁ y₀ ↔ y ∉ Ioo lo hi') := fun {y} hy => by
    rw [e1, e0]
    rcases hp' with h | h
    · have h2 := seg_iff h.2.1 h.2.2 hA hy
      rw [hlo, hhi, min_eq_right (h.2.1.trans h.2.2).le, max_eq_left (h.2.1.trans h.2.2).le, ← h2, uIcc_of_le]
      have h3 := (div_pos hA (sub_pos.2 h.2.2)); have h4 := (div_neg_of_pos_of_neg hA (sub_neg.2 h.2.1)); linarith
    · have h2 := seg_iff h.1 h.2.1 hA hy
      rw [hlo, hhi, min_eq_left (h.1.trans h.2.1).le, max_eq_right (h.1.trans h.2.1).le, ← h2, uIcc_comm, uIcc_of_le]
      have h3 := (div_pos hA (sub_pos.2 h.2.1)); have h4 := (div_neg_of_pos_of_neg hA (sub_neg.2 h.1)); linarith
  set ψ : SphereMap := M ∘ m ∘ V with hψ
  have cM := mo_cht hA p p
  have cM' := mo_cht hA (-p) (-p)
  have cV := mo_cht one_pos X 0
  have cψ : Cht ψ := cM.comp (hm.cht.comp cV)
  have ψ0 : ψ (pt 0) = pt 0 := by
    have h2 := mo_ne 1 X 0
    rw [neg_zero, real_zero] at h2
    show M (m (V (pt 0))) = _
    rw [show V (pt 0) = pole from h2, mp, ← real_zero, hM, mo_real _ _ _ (by rwa [zero_add])]
    refine congrArg realPt ?_
    rw [zero_add, pow_two, mul_div_cancel_right₀ _ hp0, sub_self]
  have ψt : ψ pole = pole := by
    show M (m (V pole)) = _
    rw [hV, mo_pole, mX]; exact mo_ne _ _ _
  have Vx : ∀ {x : ℝ}, x ≠ 0 → V (realPt x) = realPt (X - 1 / x) := fun {x} hx => by
    rw [hV, mo_real _ _ _ (by rwa [add_zero]), add_zero]
  have MK : ∀ {q : Sph}, q ∈ m '' Ct → M q ∈ K := fun {q} hq => by
    rw [mc] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [mm]; exact hz
  -- the image
  have him : ψ '' closure half = M '' (m '' closure half) := by
    rw [hψ, image_comp, image_comp, hV, mo_image one_pos]
  -- the real line
  have hin : ∀ x : ℝ, x ∈ Ioo (1 / (X + 1)) (1 / (X - 1)) → ψ (realPt x) ∈ K ∩ half := fun x hx => by
    have hx0 : x ≠ 0 := by rcases (cut_pos hX).1 with h | h <;> [exact (h.trans hx.1).ne'; exact (hx.2.trans h).ne]
    have h2 := (cut_iff hX).2 hx
    show M (m (V (realPt x))) ∈ _
    rw [Vx hx0]
    exact ⟨MK ⟨_, ⟨_, abs_le.1 h2.le, rfl⟩, rfl⟩, cM.up (hm.cut _ h2)⟩
  have hout : ∀ x : ℝ, x ∉ Ioo (1 / (X + 1)) (1 / (X - 1)) → ∃ y, y ∉ Ioo lo hi' ∧ ψ (realPt x) = realPt y := fun x hx => by
    by_cases hx0 : x = 0
    · exact ⟨0, h00, by rw [hx0, real_zero, ψ0]⟩
    have h2 : 1 ≤ |X - 1 / x| := not_lt.1 fun h => hx ((cut_iff hX).1 h)
    obtain ⟨y', hy', e⟩ := mr _ h2
    have h3 : y' + p ≠ 0 := fun h => by
      have h4 : realPt (X - 1 / x) = realPt X := hm.cht.inj (real_closed _) (real_closed _) (by rw [e, mX]; exact congrArg realPt (by linarith))
      have h5 := real_inj h4
      exact one_div_ne_zero hx0 (by linarith)
    have h4 : ψ (realPt x) = realPt (p - p ^ 2 / (y' + p)) := by
      show M (m (V (realPt x))) = _
      rw [Vx hx0, e, hM, mo_real _ _ _ h3]
    have h5 : p - p ^ 2 / (y' + p) ≠ p := fun h => div_ne_zero hA.ne' h3 (by linarith)
    refine ⟨_, (hseg h5).1 ?_, h4⟩
    have h6 : -p - p ^ 2 / (p - p ^ 2 / (y' + p) - p) = y' := by
      rw [show p - p ^ 2 / (y' + p) - p = -(p ^ 2 / (y' + p)) by ring, div_neg, div_div_cancel₀ hA.ne']; ring
    rw [h6]; exact hy'
  have hmiss : ∀ y ∈ Ioo lo hi', realPt y ∉ ψ '' closure half := by
    rintro y hy ⟨q, hq, e⟩
    rcases half_cases hq with h | h | ⟨x, rfl⟩
    · exact real_not y (e ▸ cψ.up h)
    · rw [h, ψt] at e; exact real_pole y e.symm
    · by_cases hx : x ∈ Ioo (1 / (X + 1)) (1 / (X - 1))
      · exact real_not y (e ▸ (hin x hx).2)
      · obtain ⟨y', hy', e'⟩ := hout x hx
        rw [e'] at e; exact hy' (real_inj e ▸ hy)
  have hsurj : ∀ y, y ∉ Ioo lo hi' → ∃ x : ℝ, ψ (realPt x) = realPt y := fun y hy => by
    have hyp : y ≠ p := fun h => hy (h ▸ hlp)
    have h2 : M' (realPt y) ∈ m '' closure half := by rw [M'y hyp]; exact mseg _ ((hseg hyp).2 hy)
    have h3 : realPt y ∈ ψ '' closure half := by rw [him]; exact ⟨_, h2, mm _⟩
    obtain ⟨q, hq, e⟩ := h3
    rcases half_cases hq with h | h | ⟨x, rfl⟩
    · exact absurd (cψ.up h) (by rw [e]; exact real_not y)
    · rw [h, ψt] at e; exact absurd e.symm (real_pole y)
    · exact ⟨x, e⟩
  -- the order
  have hinc : ∀ {x y : ℝ}, x ∉ Ioo (1 / (X + 1)) (1 / (X - 1)) → y ∉ Ioo (1 / (X + 1)) (1 / (X - 1)) → x < y → rl ψ x < rl ψ y := by
    intro x y hx hy hxy
    have e : Ioo (0 : ℝ) 0 = ∅ := Ioo_self 0
    rcases (cut_pos hX).1 with h | h
    · exact inc3 cψ ψt (l₁ := 0) le_rfl h.le (fun x _ hx => (hout x hx).imp fun _ h => h.2) (by simp) hx (by simp) hy hxy
    · exact inc3 cψ ψt (r₂ := 0) h.le le_rfl (fun x hx _ => (hout x hx).imp fun _ h => h.2) hx (by simp) hy (by simp) hxy
  have hev : ∀ x y : ℝ, ψ (realPt x) = realPt y → rl ψ x = y := fun x y e => rl_of e
  classical
  set g : ℝ → ℝ := fun y => if h : ∃ x : ℝ, ψ (realPt x) = realPt y then h.choose else 1 / X with hg
  have g1 : ∀ y, y ∉ Ioo lo hi' → ψ (realPt (g y)) = realPt y := fun y hy => by
    have h := hsurj y hy
    simp only [hg, dite_eq_left h]; exact h.choose_spec
  have g2 : ∀ y ∈ Ioo lo hi', g y = 1 / X := fun y hy =>
    dite_eq_right fun ⟨x, h⟩ => hmiss y hy ⟨_, real_closed x, h⟩
  have g3 : ∀ {x y : ℝ}, y ∉ Ioo lo hi' → ψ (realPt x) = realPt y → g y = x := fun {x y} hy e =>
    real_inj (cψ.inj (real_closed _) (real_closed _) ((g1 y hy).trans e.symm))
  have g4 : ∀ y, y ∉ Ioo lo hi' → g y ∉ Ioo (1 / (X + 1)) (1 / (X - 1)) := fun y hy hn => real_not y (g1 y hy ▸ (hin _ hn).2)
  have g5 : ∀ {y y' : ℝ}, y ∉ Ioo lo hi' → y' ∉ Ioo lo hi' → y < y' → g y < g y' := fun {y y'} hy hy' h => by
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h2 | h2
    · have h3 := hinc (g4 y' hy') (g4 y hy) h2
      rw [hev _ _ (g1 y hy), hev _ _ (g1 y' hy')] at h3; linarith
    · have h3 := (g1 y' hy').symm.trans ((congrArg (fun z => ψ (realPt z)) h2).trans (g1 y hy))
      exact h.ne (real_inj h3).symm
  -- the ends
  have hX1 : X + 1 ≠ 0 := fun h => by rw [show X = -1 by linarith] at hX; norm_num at hX
  have hX2 : X - 1 ≠ 0 := fun h => by rw [show X = 1 by linarith] at hX; norm_num at hX
  have E : ∀ {y y' : ℝ}, y ≠ p → y' = -p - p ^ 2 / (y - p) → M (realPt y') = realPt y := fun {y y'} h e => by rw [e, ← M'y h, mm]
  have hbp : b ≠ p := by rcases hp' with h | h <;> [exact h.2.2.ne'; exact h.1.ne]
  have hcp : c ≠ p := by rcases hp' with h | h <;> [exact h.2.1.ne; exact h.2.1.ne']
  have E1 : ψ (realPt (1 / (X + 1))) = M (m (realPt (-1))) := by
    show M (m (V _)) = _; rw [Vx (one_div_ne_zero hX1), one_div_one_div]; ring_nf
  have E2 : ψ (realPt (1 / (X - 1))) = M (m (realPt 1)) := by
    show M (m (V _)) = _; rw [Vx (one_div_ne_zero hX2), one_div_one_div]; ring_nf
  have hlt := (cut_pos hX).2.1.trans (cut_pos hX).2.2
  have n1 : 1 / (X + 1) ∉ Ioo (1 / (X + 1)) (1 / (X - 1)) := fun h => lt_irrefl _ h.1
  have n2 : 1 / (X - 1) ∉ Ioo (1 / (X + 1)) (1 / (X - 1)) := fun h => lt_irrefl _ h.2
  have hends : ψ (realPt (1 / (X + 1))) = realPt lo ∧ ψ (realPt (1 / (X - 1))) = realPt hi' := by
    have h2 := hinc n1 n2 hlt
    rcases hs with rfl | rfl
    · have a1 : ψ (realPt (1 / (X - 1))) = realPt b := by rw [E2, ms, E hbp e1]
      have a2 : ψ (realPt (1 / (X + 1))) = realPt c := by rw [E1, ms', E hcp e0]
      rw [hev _ _ a1, hev _ _ a2] at h2
      rw [hlo, hhi, min_eq_right h2.le, max_eq_left h2.le]; exact ⟨a2, a1⟩
    · rw [neg_neg] at ms'
      have a1 : ψ (realPt (1 / (X - 1))) = realPt c := by rw [E2, ms', E hcp e0]
      have a2 : ψ (realPt (1 / (X + 1))) = realPt b := by rw [E1, ms, E hbp e1]
      rw [hev _ _ a1, hev _ _ a2] at h2
      rw [hlo, hhi, min_eq_left h2.le, max_eq_right h2.le]; exact ⟨a2, a1⟩
  have nlo : lo ∉ Ioo lo hi' := fun h => lt_irrefl _ h.1
  have nhi : hi' ∉ Ioo lo hi' := fun h => lt_irrefl _ h.2
  have glo : g lo = 1 / (X + 1) := g3 nlo hends.1
  have ghi : g hi' = 1 / (X - 1) := g3 nhi hends.2
  refine ⟨ψ, g, ⟨cψ, ψ0, ψt, fun y y' hy => ?_, g3 h00 (by rw [real_zero, ψ0]), g1, fun y hy => ?_, ?_, ?_, ?_, hmiss, fun S hS hSc hd hn => ?_⟩⟩
  · rcases hy.eq_or_lt with rfl | hy
    · exact le_rfl
    by_cases h2 : y ∈ Ioo lo hi' <;> by_cases h3 : y' ∈ Ioo lo hi'
    · rw [g2 y h2, g2 y' h3]
    · rw [g2 y h2]
      have h4 : hi' ≤ y' := not_lt.1 fun h => h3 ⟨h2.1.trans hy, h⟩
      have h5 : g hi' ≤ g y' := by rcases h4.eq_or_lt with h | h <;> [rw [h]; exact (g5 nhi h3 h).le]
      exact ((cut_pos hX).2.2.le.trans ghi.ge).trans h5
    · rw [g2 y' h3]
      have h4 : y ≤ lo := not_lt.1 fun h => h2 ⟨h, hy.trans h3.2⟩
      have h5 : g y ≤ g lo := by rcases h4.eq_or_lt with h | h <;> [rw [h]; exact (g5 h2 nlo h).le]
      exact h5.trans (glo.le.trans (cut_pos hX).2.1.le)
    · exact (g5 h2 h3 hy).le
  · rw [g2 y hy]; exact hin _ (cut_pos hX).2
  · rw [glo, ghi]; exact hout
  · rw [glo, ghi]; exact hin
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ h2
    have h3 : m (V q) ∈ m '' Ct := by rw [mc]; exact ⟨_, h2, mm' _⟩
    exact Ct_not ((hm.mem_ct (cV.maps (subset_closure hq))).1 h3) (cV.up hq)
  · have h2 : M' '' S ⊆ m '' closure half := by
      obtain ⟨q, hq, hq'⟩ := hn
      rw [him] at hq'
      obtain ⟨r, hr, e⟩ := hq'
      refine hm.stay (hS.image _ (cM'.cont.mono hSc)) ?_ ?_ (q₀ := M' q) ⟨q, hq, rfl⟩ (by rw [← e, mm']; exact hr)
      · rintro _ ⟨z, hz, rfl⟩; exact cM'.maps (hSc hz)
      · rintro _ ⟨z, hz, rfl⟩ h3
        exact disjoint_left.1 hd hz (mm z ▸ MK h3)
    intro z hz
    rw [him]; exact ⟨_, h2 ⟨z, hz, rfl⟩, mm z⟩

end IGBlueprint.Lib.N14_1FinTrcLst
