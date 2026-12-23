import IGBlueprint.Lib.N29_15FinPair
import IGBlueprint.Lib.N48_1FinBranch

/-!
# Node 40.4: contacts of the second ray with the right wall of the lenses of the first ray

`fibre_far`: if the right weight is below the threshold, the line of the second ray meets the line of the first ray (on the
same sheet) at points with arbitrarily small and arbitrarily large real part. `fibre_none`: above the threshold, and if the
first ray is injective, it does not meet it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_15Fin IGBlueprint.Lib.N29_5Fin

variable {k l r : ℝ}

/-- Touches the right half line near the origin and far out. -/
def Touch (c : Curve) : Prop := ∀ n : ℕ,
  (∃ t ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ioo (0 : ℝ) (1 / (n + 1)), c.run t = realPt x) ∧
  ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ, (n : ℝ) + 1 < x ∧ c.run t = realPt x

theorem dil_real {s x : ℝ} (hs : 0 < s) {q : Sph} (h : dilation s q = realPt x) : q = realPt (x / s) := by
  refine N61_1.dilation_injective hs.ne' (h.trans ?_)
  show pt _ = pt _
  congr 1; push_cast; rw [mul_div_cancel₀ _ (by exact_mod_cast hs.ne')]

theorem touch_ae (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (h : r < avoid k) : ∀ᵐ c ∂adjLaw k l r, Touch c := by
  have h1 : ∀ n : ℕ, ∀ᵐ c ∂adjLaw k l r, ∃ x ∈ Ioo (0 : ℝ) (1 / (n + 1)), realPt x ∈ c.trace := fun n => by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have a : ∀ᵐ c ∂adjLaw k l r, ∃ x ∈ Ioo (0 : ℝ) 1, realPt x ∈ c.trace := by
      filter_upwards [N15_7Fin.early_ae hk hl hr .right h] with c ⟨t, _, x, hx, hx1, he⟩
      have hx : 0 < 1 * x := hx
      exact ⟨x, ⟨by linarith, (abs_lt.1 hx1).2⟩, he ▸ N9_8.run_mem_trace c t⟩
    filter_upwards [N48_1Fin.adj_dil hk.1 a hn] with c ⟨x, hx, hc⟩
    rw [N6_3Fin.map_trace_of (N61_1.continuous_dilation hn.ne')] at hc
    obtain ⟨q, hq, he⟩ := hc
    exact ⟨x / (n + 1), ⟨div_pos hx.1 hn, (div_lt_div_iff_of_pos_right hn).2 hx.2⟩, dil_real hn he ▸ hq⟩
  have h2 : ∀ n : ℕ, ∀ᵐ c ∂adjLaw k l r, ∃ x : ℝ, (n : ℝ) + 1 < x ∧ realPt x ∈ c.trace := fun n => by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have a : ∀ᵐ c ∂adjLaw k l r, ∃ x : ℝ, 1 < x ∧ realPt x ∈ c.trace := by
      filter_upwards [N15_7Fin.far_ae hk hl hr h] with c ⟨t, _, x, hx, he⟩
      exact ⟨x, hx, he ▸ N9_8.run_mem_trace c t⟩
    filter_upwards [N48_1Fin.adj_dil hk.1 a (inv_pos.2 hn)] with c ⟨x, hx, hc⟩
    rw [N6_3Fin.map_trace_of (N61_1.continuous_dilation (inv_pos.2 hn).ne')] at hc
    obtain ⟨q, hq, he⟩ := hc
    refine ⟨x / ((n : ℝ) + 1)⁻¹, ?_, dil_real (inv_pos.2 hn) he ▸ hq⟩
    rw [div_inv_eq_mul]; nlinarith
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, N3_2.good_adjacent ho hl hr] with c a b hg n
  have key : ∀ x : ℝ, 0 < x → realPt x ∈ c.trace → ∃ t ∈ Ioo (0 : ℝ) 1, c.run t = realPt x := by
    rintro x hx ⟨t, ht, he⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, he⟩
    · rintro rfl
      have h3 : c.run 0 = realPt 0 := hg.2.1
      rw [he] at h3
      exact hx.ne' (by simpa [realPt, pt] using h3)
    · rintro rfl
      have h3 : c.run 1 = pole := hg.2.2.1
      rw [he] at h3
      exact absurd h3 (OnePoint.coe_ne_infty _)
  obtain ⟨x, hx, hx'⟩ := a n
  obtain ⟨y, hy, hy'⟩ := b n
  obtain ⟨t, ht, e⟩ := key x hx.1 hx'
  obtain ⟨u, hu, e'⟩ := key y (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) hy'
  exact ⟨⟨t, ht, x, hx, e⟩, u, hu, y, hy, e'⟩

variable {p : Seed} {θ φ : ℝ} {a b : PlaneRay} {l : Lens}

/-- A touching point of the crossing on the right half line is a contact of the two lines on the ground sheet. -/
theorem touch_right (hP : Pair p θ φ a b) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {x t : ℝ} (hx : 0 < x) (ht : t ∈ Ioo (0 : ℝ) 1) (h : (l.transit p φ b.sequence).run t = realPt x) :
    ∃ s u, b.tipLog u = a.tipLog s ∧ l.liftMap (x : ℂ) = a.tipLog s := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  obtain ⟨-, τ, σ, C⟩ := exists_cellmap hP.old p θ hl
  have h1 := T.trav.lift t ht
  have h2 : (value ∘ (l.traversal (sheets p φ b.sequence 0).packedLine).run) t = (x : ℂ) := by
    rw [Function.comp_apply, show (l.traversal (sheets p φ b.sequence 0).packedLine).run t = realPt x from h]; rfl
  rw [h2, T.pos] at h1
  exact ⟨τ x, lt (χ t), by rw [← h1, C.wall.right x hx], C.wall.right x hx⟩

/-- **Above the threshold**: no contact on the ground sheet. -/
theorem no_contact (hP : Pair p θ φ a b) (ha : Function.Injective a.η)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hd : Disjoint (l.transit p φ b.sequence).realTrace (Side.right.ray)) (s u : ℝ) : b.tipLog u ≠ a.tipLog s := by
  intro h
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap hP.old p θ hl
  have h0 : b.η u = a.η s := by rw [← hP.new.exp, ← hP.old.exp, h]
  have hu := all_times hP ha hl u
  obtain ⟨v, hv, he⟩ := T.chi_surj (T.mem_iff.1 hu)
  have h1 := T.pos_eq hv
  rw [he, lt_il] at h1
  obtain ⟨hz, hzl⟩ := Trip.pos_spec hu
  set z := posIn l b u with hzd
  have hzH : z ∉ H := fun hH => by
    obtain ⟨x, hx, hU⟩ := hl.2.1
    have h2 := (lift_open hl.1 hH).1
    rw [hU] at h2
    have h3 := connectedComponentIn_subset _ _ h2
    rw [gap_sheets hP.old p θ, hzl, h] at h3
    exact (range_notMem_sides hP.old.line s).1 h3.1
  have him : z.im = 0 := le_antisymm (not_lt.1 hzH) (mem_clH.1 hz.1)
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hne : z.re ≠ 0 := fun h0 => hz.2 (by rw [mem_singleton_iff, hzr, h0]; rfl)
  have hmem : z.re ∈ (l.transit p φ b.sequence).realTrace := by
    refine ⟨v, Ioo_subset_Icc_self hv, ?_⟩
    have h2 : (l.traversal (sheets p φ b.sequence 0).packedLine).run v ≠ pole := fun h3 => by
      refine hz.2 ?_
      rw [h1, Function.comp_apply, h3]; rfl
    show (l.traversal (sheets p φ b.sequence 0).packedLine).run v = pt (z.re : ℂ)
    rw [← hzr, h1, Function.comp_apply, N4_5.pt_value' h2]
  rcases lt_or_gt_of_ne hne with h7 | h7
  · have e1 := C.wall.left _ h7
    rw [← hzr, hzl, h] at e1
    have e2 := congrArg Complex.exp e1
    rw [Function.comp_apply, exp_deck', hP.old.exp, hP.old.exp] at e2
    rw [← ha e2] at e1
    exact deck_ne (show (0 : ℤ) ≠ 1 by norm_num) (a.tipLog s) ((congrFun (deck_zero_fun a.tipLog) s).trans e1)
  · exact Set.disjoint_left.1 hd hmem (show 0 < Side.right.sign * z.re by
      show 0 < 1 * z.re; linarith)

end IGBlueprint.Lib.N40_4Fin
