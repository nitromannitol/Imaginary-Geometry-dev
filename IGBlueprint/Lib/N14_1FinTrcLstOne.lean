import IGBlueprint.Lib.N14_1FinTrcLst

/-!
# The chart of the outer side of one crosscut

`Out K lo hi ψ g`: `ψ` is the chart of the side of the crosscut `K` which has `0` and `∞` on its boundary, `0` and `∞` are fixed. The ends of `K` are
`lo < hi`, on one side of `0`. `g` is the inverse of `ψ` on the line off `(lo, hi)`; it takes `(lo, hi)` to a point which `ψ` puts on the cut.
`exists_out`: every crosscut with both ends on one ray has such a chart.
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

/-- The chart of the outer side of a crosscut. -/
structure Out (K : Set Sph) (lo hi : ℝ) (ψ : SphereMap) (g : ℝ → ℝ) : Prop where
  cht : Cht ψ
  zero : ψ (pt 0) = pt 0
  top : ψ pole = pole
  mono : Monotone g
  org : g 0 = 0
  eq : ∀ y, y ∉ Ioo lo hi → ψ (realPt (g y)) = realPt y
  pin : ∀ y ∈ Ioo lo hi, ψ (realPt (g y)) ∈ K ∩ half
  real : ∀ x, x ∉ Ioo (g lo) (g hi) → ∃ y, y ∉ Ioo lo hi ∧ ψ (realPt x) = realPt y
  cut : ∀ x ∈ Ioo (g lo) (g hi), ψ (realPt x) ∈ K ∩ half
  off : Disjoint (ψ '' half) K
  miss : ∀ y ∈ Ioo lo hi, realPt y ∉ ψ '' closure half
  stay : ∀ S : Set Sph, IsPreconnected S → S ⊆ closure half → Disjoint S K → (S ∩ ψ '' closure half).Nonempty → S ⊆ ψ '' closure half

/-- The inner chart, before the two Moebius maps. -/
theorem inner {κ : ℝ → ℂ} {b c p : ℝ} (hc : ContinuousOn κ I) (hi : InjOn κ I) (h0 : κ 0 = b) (h1 : κ 1 = c) (hu : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (κ t).im)
    (hp : (0 < c ∧ c < p ∧ p < b) ∨ (b < p ∧ p < c ∧ c < 0)) : ∃ (m : SphereMap) (X s y₁ y₀ : ℝ), N14_1FinTrcFwd.Cap m ∧ m pole = pt 0 ∧ m (realPt X) = realPt (-p) ∧ 1 < |X| ∧
      m '' Ct = mo (p ^ 2) (-p) (-p) '' (pt '' (κ '' I)) ∧ (s = 1 ∨ s = -1) ∧ y₁ = -p - p ^ 2 / (b - p) ∧ y₀ = -p - p ^ 2 / (c - p) ∧
      m (realPt s) = realPt y₁ ∧ m (realPt (-s)) = realPt y₀ ∧ (∀ x : ℝ, 1 ≤ |x| → ∃ y ∈ uIcc y₁ y₀, m (realPt x) = realPt y) ∧
      (∀ y ∈ uIcc y₁ y₀, realPt y ∈ m '' closure half) ∧ y₁ * y₀ < 0 := by
  have hp0 : p ≠ 0 := by rcases hp with h | h <;> [exact (h.1.trans h.2.1).ne'; exact (h.2.1.trans h.2.2).ne]
  have hA : 0 < p ^ 2 := by positivity
  have hbp : b - p ≠ 0 := by rcases hp with h | h <;> [exact (sub_pos.2 h.2.2).ne'; exact (sub_neg.2 h.1).ne]
  have hcp : c - p ≠ 0 := by rcases hp with h | h <;> [exact (sub_neg.2 h.2.1).ne; exact (sub_pos.2 h.2.1).ne']
  set y₁ := -p - p ^ 2 / (b - p) with e1
  set y₀ := -p - p ^ 2 / (c - p) with e0
  have f1 : y₁ = -(p * b) / (b - p) := by rw [e1]; field_simp; ring
  have f0 : y₀ = -(p * c) / (c - p) := by rw [e0]; field_simp; ring
  -- the signs
  have sg : (y₁ < -p ∧ -p < 0 ∧ 0 < y₀) ∨ (y₀ < 0 ∧ 0 < -p ∧ -p < y₁) := by
    rcases hp with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · refine .inl ⟨by rw [e1]; have := div_pos hA (sub_pos.2 a3); linarith, by linarith, ?_⟩
      rw [f0]; exact div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos (a1.trans a2) a1)) (sub_neg.2 a2)
    · refine .inr ⟨?_, by linarith, by rw [e1]; have := div_neg_of_pos_of_neg hA (sub_neg.2 a1); linarith⟩
      rw [f0]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos_of_neg_of_neg (a2.trans a3) a3)) (sub_pos.2 a2)
  have hopp : y₁ * y₀ < 0 := by
    rcases sg with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · exact mul_neg_of_neg_of_pos (a1.trans a2) a3
    · exact mul_neg_of_pos_of_neg (a2.trans a3) a1
  -- the crosscut after the map
  have hne : ∀ t ∈ I, κ t + ((-p : ℝ) : ℂ) ≠ 0 := fun t ht e => by
    have e' : κ t = p := by push_cast at e; linear_combination e
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, h0] at e'; exact hbp (sub_eq_zero.2 (Complex.ofReal_injective e'))
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h', h1] at e'; exact hcp (sub_eq_zero.2 (Complex.ofReal_injective e'))
    · have := hu t ⟨h, h'⟩; rw [e'] at this; simp at this
  set κ' : ℝ → ℂ := fun t => ((-p : ℝ) : ℂ) - ((p ^ 2 : ℝ) : ℂ) / (κ t + ((-p : ℝ) : ℂ)) with hκ
  have pκ : ∀ t ∈ I, pt (κ' t) = mo (p ^ 2) (-p) (-p) (pt (κ t)) := fun t ht => (mo_pt _ _ _ (hne t ht)).symm
  have C : Crs κ' y₁ y₀ := by
    refine ⟨continuousOn_const.sub (continuousOn_const.div (hc.add continuousOn_const) hne), fun t ht r hr e => ?_, ?_, ?_, fun t ht => ?_, hopp⟩
    · have e2 := congrArg pt e
      rw [pκ t ht, pκ r hr] at e2
      have e3 := congrArg (mo (p ^ 2) p p) e2
      have hmm := mo_mo hA p p
      rw [hmm, hmm] at e3
      exact hi ht hr (OnePoint.coe_injective e3)
    · show _ = _; rw [hκ, e1]; simp only [h0]; push_cast; ring
    · show _ = _; rw [hκ, e0]; simp only [h1]; push_cast; ring
    · have h2 := (mo_cht hA (-p) (-p)).up (show pt (κ t) ∈ half from ⟨_, hu t ht, rfl⟩)
      rw [← pκ t ⟨ht.1.le, ht.2.le⟩] at h2
      exact N17_2Chart.mem_half.1 h2
  obtain ⟨m, s, hs, hm, mp, mc, ms, ms', -, mr⟩ := crosscut_chart C
  have hct : m '' Ct = mo (p ^ 2) (-p) (-p) '' (pt '' (κ '' I)) := by
    rw [mc, ← image_comp, ← image_comp, ← image_comp]
    exact image_congr fun t ht => pκ t ht
  -- the segment is in the image
  have hct' : ∀ y : ℝ, realPt y ∈ m '' Ct → y = y₁ ∨ y = y₀ := fun y hy => by
    rw [mc] at hy
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := hy
    have e' : κ' t = y := OnePoint.coe_injective e
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, C.zero] at e'; exact .inl (Complex.ofReal_injective e').symm
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h', C.one] at e'; exact .inr (Complex.ofReal_injective e').symm
    · have := C.up t ⟨h, h'⟩; rw [e'] at this; simp at this
  have hseg : ∀ y ∈ uIcc y₁ y₀, realPt y ∈ m '' closure half := by
    intro y hy
    by_cases g1 : y = y₁
    · exact ⟨_, real_closed s, by rw [ms, g1]⟩
    by_cases g0 : y = y₀
    · exact ⟨_, real_closed (-s), by rw [ms', g0]⟩
    refine hm.stay (K := realPt '' uIcc 0 y) (q₀ := realPt 0) (isPreconnected_uIcc.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn)
      (by rintro _ ⟨x, _, rfl⟩; exact real_closed x) ?_ ⟨0, left_mem_uIcc, rfl⟩ ⟨pole, pole_closed, by rw [mp, real_zero]⟩ ⟨y, right_mem_uIcc, rfl⟩
    rintro _ ⟨x, hx, rfl⟩ hx'
    have h2 := hct' x hx'
    rw [mem_uIcc] at hx hy
    rcases sg with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · have b1 : y₁ < y ∧ y < y₀ := by
        rcases hy with h | h
        · exact ⟨lt_of_le_of_ne h.1 (Ne.symm g1), lt_of_le_of_ne h.2 g0⟩
        · linarith [h.1, h.2]
      rcases h2 with rfl | rfl <;> rcases hx with h | h <;> linarith [h.1, h.2, b1.1, b1.2]
    · have b1 : y₀ < y ∧ y < y₁ := by
        rcases hy with h | h
        · linarith [h.1, h.2]
        · exact ⟨lt_of_le_of_ne h.1 (Ne.symm g0), lt_of_le_of_ne h.2 g1⟩
      rcases h2 with rfl | rfl <;> rcases hx with h | h <;> linarith [h.1, h.2, b1.1, b1.2]
  have hpm : -p ∈ uIcc y₁ y₀ := by
    rw [mem_uIcc]
    rcases sg with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · exact .inl ⟨a1.le, by linarith⟩
    · exact .inr ⟨by linarith, a3.le⟩
  obtain ⟨q, hq, e⟩ := hseg _ hpm
  obtain ⟨X, rfl⟩ : ∃ X : ℝ, q = realPt X := by
    rcases half_cases hq with h | h | h
    · exact absurd (hm.cht.up h) (by rw [e]; exact real_not _)
    · rw [h, mp, ← real_zero] at e; exact absurd (real_inj e) (by intro h; exact hp0 (by linarith))
    · exact h
  have hX1 : 1 ≤ |X| := by
    by_contra hn
    exact real_not _ (e ▸ hm.cut X (not_le.1 hn))
  refine ⟨m, X, s, y₁, y₀, hm, mp, e, lt_of_le_of_ne hX1 fun h => ?_, hct, hs, rfl, rfl, ms, ms', mr, hseg, hopp⟩
  have h2 : X = s ∨ X = -s := by
    rcases hs with rfl | rfl <;> rcases eq_or_eq_neg_of_abs_eq h.symm with h | h <;> rw [h] <;> norm_num
  have h3 : -p = y₁ ∨ -p = y₀ := h2.imp (fun h => real_inj (by rw [← e, h, ms])) fun h => real_inj (by rw [← e, h, ms'])
  rcases sg with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases h3 with h3 | h3 <;> linarith

end IGBlueprint.Lib.N14_1FinTrcLst
