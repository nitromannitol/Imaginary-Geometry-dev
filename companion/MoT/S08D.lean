import MoT.S08DA
import MoT.S08DB

/-!
# Piece 8d : components and gaps

Text: `paper/parts/11-geometry.tex`, subsection "Two translates in the disk problem", second item of the list ("Between successive
contacts the wall intervals bound Jordan disks projecting conformally and bijectively onto distinct components of the slit. With no
contacts the open region projects to the one slit domain. In the colliding case there are contacts unbounded towards both ends").
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory IGBlueprint
open IGBlueprint.Lib.N29_7Fin (slit)
open InteractingSLE.WangWu (jordanIn)
open LQGMetric.JordanMap (IsJordanCurve)
open scoped Real

namespace MoT.S08D
open MoT.S08C
open IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

section Lift
variable {e : PlaneRay} {l : ℝ → ℂ} (h : N37_4Fin.Ln e) (hl : Continuous l) (he : ∀ t, Complex.exp (l t) = e.η t)
include h hl he

/-- Each lift is a proper line. -/
theorem lift_line : ProperLine l := by
  obtain ⟨n, hn⟩ := lift_eq h hl he
  rw [show l = IGBlueprint.deck n ∘ e.tipLog from funext hn]
  exact N29_2.properLine_deck h.fine.line n

/-- Each lift is below its translate. -/
theorem lift_below : Below l (IGBlueprint.deck 1 ∘ l) := by
  obtain ⟨n, hn⟩ := lift_eq h hl he
  have h1 : l = IGBlueprint.deck n ∘ e.tipLog := funext hn
  have h2 : IGBlueprint.deck 1 ∘ l = IGBlueprint.deck (n + 1) ∘ e.tipLog := by
    funext t; rw [h1, Function.comp_apply, Function.comp_apply, S08C.deck_add, add_comm]; rfl
  rw [h2, h1]; exact below_deck_succ h.fine.line h.below n

omit h hl in
theorem slit_lift : slit e = Slit l := by
  unfold slit Slit
  rw [← range_comp, show Complex.exp ∘ l = e.η from funext he]

/-- A gap of the repeat times means consecutive contact pairs. -/
theorem gap_iff {x y : ℝ × ℝ} (hx : x ∈ contactPairs l) (hy : y ∈ contactPairs l) :
    TimeGap (repeatTimes e.η) (max x.1 x.2) (max y.1 y.2) ↔ x.1 < y.1 ∧ ∀ z ∈ contactPairs l, z.1 ∉ Ioo x.1 y.1 := by
  have hR := range_max h hl he
  constructor
  · intro g
    refine ⟨(max_lt_iff_lt h hl he hx hy).2 g.lt, fun z hz hzI => g.free (max z.1 z.2)
      ⟨max_lt_of_lt h hl he hx hz hzI.1, max_lt_of_lt h hl he hz hy hzI.2⟩ ?_⟩
    rw [← hR]; exact ⟨⟨z, hz⟩, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨max_lt_of_lt h hl he hx hy h1, hR ▸ ⟨⟨x, hx⟩, rfl⟩, hR ▸ ⟨⟨y, hy⟩, rfl⟩, fun v hv hvR => ?_⟩
    rw [← hR] at hvR
    obtain ⟨⟨z, hz⟩, rfl⟩ := hvR
    exact h2 z hz ⟨(max_lt_iff_lt h hl he hx hz).2 hv.1, (max_lt_iff_lt h hl he hz hy).2 hv.2⟩

/-- **The cell of a gap** (library form, for later use). -/
theorem cell_of_gap {x y : ℝ × ℝ} (hx : x ∈ contactPairs l) (hy : y ∈ contactPairs l)
    (g : TimeGap (repeatTimes e.η) (max x.1 x.2) (max y.1 y.2)) : ∃ s₀ s₁ t₀ t₁, CellAt l x y s₀ s₁ t₀ t₁ := by
  have h1 := (gap_iff h hl he hx hy).1 g
  exact exists_cell_of (lift_line h hl he) (lift_below h hl he) hx hy h1.1 h1.2

theorem contacts_early (hR : ∀ m, ∃ v ∈ repeatTimes e.η, v < m) (m : ℝ) : ∃ z ∈ contactPairs l, z.1 < m := by
  obtain ⟨v, hv, hvm⟩ := hR m
  rw [← range_max h hl he] at hv
  obtain ⟨⟨z, hz⟩, rfl⟩ := hv
  exact ⟨z, hz, (le_max_left _ _).trans_lt hvm⟩

theorem contacts_late (hR : ∀ m, ∃ v ∈ repeatTimes e.η, m < v) (m : ℝ) : ∃ z ∈ contactPairs l, m < z.1 := by
  -- a contact pair after the contact pairs of a compact time interval
  by_contra! hn
  obtain ⟨v₀, hv₀, -⟩ := hR 0
  rw [← range_max h hl he] at hv₀
  obtain ⟨⟨z₀, hz₀⟩, -⟩ := hv₀
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := z₀.1) (b := m)).bddAbove_image
    (Complex.continuous_re.comp hl).continuousOn
  have hhi := (lift_line h hl he).hi
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hhi.eventually_gt_atTop b)
  obtain ⟨v, hv, hvm⟩ := hR (max (max m T) (max z₀.1 z₀.2))
  rw [← range_max h hl he] at hv
  obtain ⟨⟨z, hz⟩, rfl⟩ := hv
  have h1 : z₀.1 < z.1 := (max_lt_iff_lt h hl he hz₀ hz).2 ((le_max_right _ _).trans_lt hvm)
  have h2 : z.1 ≤ m := hn z hz
  have h3 : max m T < max z.1 z.2 := (le_max_left _ _).trans_lt hvm
  have h4 : T ≤ z.2 := by
    rcases lt_max_iff.1 h3 with h4 | h4
    · exact absurd ((le_max_left m T).trans_lt h4) (not_lt.2 h2)
    · exact (le_max_right m T).trans h4.le
  have h5 : (l z.1).re = (l z.2).re := by
    rw [show l z.1 = l z.2 + 2 * π * Complex.I from hz]; simp
  have h6 : (l z.1).re ≤ b := hb ⟨z.1, ⟨h1.le, h2⟩, rfl⟩
  have h7 : b < (l z.2).re := hT _ h4
  linarith

end Lift

/-- **8d, components and gaps.** Let `a` be the whole-plane ray `SLE_k(w-2)` from `0` to `∞`, `0 < k < 4`, `w > 0`, and `l` a continuous
lift, `exp ∘ l = a.η`. Write `R` for the repeat times and `𝒫` for the contact pairs of `l`. Almost surely, for each `l`:

If `w < k/2`:
1. `R` is unbounded towards both ends;
2. each gap `(v₀, v₁)` of `R` has pairs `x, y ∈ 𝒫` with maxima `v₀` and `v₁`;
3. for all such pairs `x = (s₀, u₀)`, `y = (s₁, u₁)`: `s₀ < s₁`, `u₀ < u₁`, the curve `l[s₀, s₁] ∪ (l[u₀, u₁] + 2πi)` is Jordan, `exp` is
   injective on its interior `B`, and `exp B` is a component of `ℂ ∖ ({0} ∪ a.η(ℝ))`;
4. each component is obtained from exactly one pair of pairs.

If `w ≥ k/2`: there are no repeats, and `ℂ ∖ ({0} ∪ a.η(ℝ))` is connected and not empty. -/
theorem components_gaps {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∀ᵐ a ∂wpLaw k (w - 2) 0, ∀ l : ℝ → ℂ, Continuous l → (∀ t, Complex.exp (l t) = a.η t) →
      (w < k / 2 →
        (∀ m, (∃ v ∈ repeatTimes a.η, v < m) ∧ ∃ v ∈ repeatTimes a.η, m < v) ∧
        (∀ v₀ v₁, TimeGap (repeatTimes a.η) v₀ v₁ →
          ∃ x ∈ contactPairs l, ∃ y ∈ contactPairs l, max x.1 x.2 = v₀ ∧ max y.1 y.2 = v₁) ∧
        (∀ x ∈ contactPairs l, ∀ y ∈ contactPairs l, TimeGap (repeatTimes a.η) (max x.1 x.2) (max y.1 y.2) →
          x.1 < y.1 ∧ x.2 < y.2 ∧ IsJordanCurve (wallLoop l x y) ∧ InjOn Complex.exp (jordanIn (wallLoop l x y)) ∧
            IsComp (slit a) (Complex.exp '' jordanIn (wallLoop l x y))) ∧
        ∀ U, IsComp (slit a) U → ∃! z : (ℝ × ℝ) × (ℝ × ℝ), z.1 ∈ contactPairs l ∧ z.2 ∈ contactPairs l ∧
          TimeGap (repeatTimes a.η) (max z.1.1 z.1.2) (max z.2.1 z.2.2) ∧ Complex.exp '' jordanIn (wallLoop l z.1 z.2) = U) ∧
      (k / 2 ≤ w → repeatTimes a.η = ∅ ∧ IsConnected (slit a)) := by
  have hp : (⟨k, w - 2, 0⟩ : Seed).good := ⟨hk0, by show -2 < w - 2; linarith⟩
  have hlaw : (⟨k, w - 2, 0⟩ : Seed).rayLaw = wpLaw k (w - 2) 0 := by simp [Seed.rayLaw, Seed.μ]
  have h1 : ∀ᵐ a ∂wpLaw k (w - 2) 0, w < k / 2 →
      (∀ m, ∃ v ∈ repeatTimes a.η, v < m) ∧ ∀ m, ∃ v ∈ repeatTimes a.η, m < v := by
    by_cases hc : w < k / 2
    · have hc' : (⟨k, w - 2, 0⟩ : Seed).ρ < avoid (⟨k, w - 2, 0⟩ : Seed).q := by show w - 2 < k / 2 - 2; linarith
      have e1 := ae_early hp hk hc'
      have e2 := ae_late hp hk hc'
      rw [hlaw] at e1 e2
      filter_upwards [e1, e2] with a a1 a2 _ using ⟨a1, a2⟩
    · exact ae_of_all _ fun _ h => absurd h hc
  have h2 : ∀ᵐ a ∂wpLaw k (w - 2) 0, k / 2 ≤ w → repeatTimes a.η = ∅ := by
    by_cases hc : k / 2 ≤ w
    · have e1 := ae_none hp hk (show k / 2 - 2 ≤ w - 2 by linarith)
      rw [hlaw] at e1
      filter_upwards [e1] with a a1 _ using a1
    · exact ae_of_all _ fun _ h => absurd h hc
  have h3 := ae_ln hp hk
  rw [hlaw] at h3
  filter_upwards [h1, h2, h3] with a h1 h2 h l hl he
  have hL := lift_line h hl he
  have hB := lift_below h hl he
  have hS := slit_lift he
  refine ⟨fun hc => ⟨fun m => ⟨(h1 hc).1 m, (h1 hc).2 m⟩, ?_, ?_, ?_⟩, fun hc => ⟨h2 hc, ?_⟩⟩
  · intro v₀ v₁ g
    have g0 := g.left
    have g1 := g.right
    rw [← range_max h hl he] at g0 g1
    obtain ⟨⟨x, hx⟩, hx'⟩ := g0
    obtain ⟨⟨y, hy⟩, hy'⟩ := g1
    exact ⟨x, hx, y, hy, hx', hy'⟩
  · intro x hx y hy g
    obtain ⟨s₀, s₁, t₀, t₁, c⟩ := cell_of_gap h hl he hx hy g
    have h4 := ((gap_iff h hl he hx hy).1 g).1
    exact ⟨h4, (pair_order h hl he hx hy).1 h4, c.jordan hL, c.injOn hL hB, hS ▸ c.exp_comp hL hB⟩
  · intro U hU
    rw [hS] at hU
    obtain ⟨x, hx, y, hy, s₀, s₁, t₀, t₁, c, hfree, hUe⟩ := exists_cellAt hL hB
      (contacts_early h hl he (h1 hc).1) (contacts_late h hl he (h1 hc).2) hU
    have hxy : x.1 < y.1 := by rw [← c.es0, ← c.es1]; exact lt_strictMono c.s0 c.s1 c.cell.slt
    refine ⟨(x, y), ⟨hx, hy, (gap_iff h hl he hx hy).2 ⟨hxy, hfree⟩, hUe⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨hx', hy', g', hU'⟩
    obtain ⟨_, _, _, _, c'⟩ := cell_of_gap h hl he hx' hy' g'
    obtain ⟨e1, e2⟩ := c'.unique hL hB c (hU'.trans hUe.symm)
    exact Prod.ext e1 e2
  · rw [hS]
    refine connected_of_empty hL hB (eq_empty_of_forall_notMem fun z hz => ?_)
    have h4 : max z.1 z.2 ∈ repeatTimes a.η := by rw [← range_max h hl he]; exact ⟨⟨z, hz⟩, rfl⟩
    rw [h2 hc] at h4; exact h4

end MoT.S08D
