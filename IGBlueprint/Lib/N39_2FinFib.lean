import IGBlueprint.Lib.N29_15FinPair
import IGBlueprint.Lib.N39_2FinPos
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N29_12FinGrid
import IGBlueprint.Lib.N29_1RadialInterior

/-!
# Node 39.2: the contacts of two rays, for a fixed first ray

`fibre_early`: for a small gap the second ray meets the first ray at arbitrarily small times. `fibre_far`: for a large gap on
the other side the second line does not touch the next sheet of the first line.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N39_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_15Fin

variable {p : Seed} {θ φ : ℝ} {a b : PlaneRay} {l : Lens}

/-- A contact of the crossing with the axis before the time `N` of the ray. -/
theorem early_meet (hP : Pair p θ φ a b) (ha : Function.Injective a.η)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), (l.transit p φ b.sequence).run t ∈ Side.right.physicalRay) (N : ℝ) :
    ∃ s, ∃ u < N, b.tipLog u = a.tipLog s := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  obtain ⟨-, τ, σ, C⟩ := exists_cellmap hP.old p θ hl
  obtain ⟨v, hv, hve⟩ := T.chi_surj (T.mem_iff.1 (all_times hP ha hl N))
  obtain ⟨t, ht, x, hx, he⟩ := hc v hv.1
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hx0 : 0 < x := by have : 0 < (1 : ℝ) * x := hx; linarith
  have h1 := T.trav.lift t ht1
  have h2 : (value ∘ (l.traversal (sheets p φ b.sequence 0).packedLine).run) t = (x : ℂ) := by
    rw [Function.comp_apply, show (l.traversal (sheets p φ b.sequence 0).packedLine).run t = realPt x from he.symm]; rfl
  rw [h2, T.pos, C.wall.right x hx0] at h1
  refine ⟨τ x, lt (χ t), ?_, h1.symm⟩
  have h3 := (T.time_lt ht1 hv).2 (ht.2.trans_le (min_le_right _ _))
  rwa [hve, lt_il] at h3

/-- A contact with the next sheet is seen on the left half line. -/
theorem far_touch (hP : Pair p θ φ a b) (ha : Function.Injective a.η)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) {s u : ℝ} (h : b.tipLog u = deck 1 (a.tipLog s)) :
    ∃ x : ℝ, x < 0 ∧ x ∈ (l.transit p φ b.sequence).realTrace := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  obtain ⟨-, τ, σ, C⟩ := exists_cellmap hP.old p θ hl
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
    exact (range_notMem_sides (N29_2.properLine_deck hP.old.line 1) s).2 h3.2
  have him : z.im = 0 := le_antisymm (not_lt.1 hzH) (mem_clH.1 hz.1)
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have h0 : z.re ≠ 0 := fun h0 => hz.2 (by rw [mem_singleton_iff, hzr, h0]; rfl)
  refine ⟨z.re, ?_, v, Ioo_subset_Icc_self hv, ?_⟩
  · refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) h0
    have h2 := C.wall.right z.re hpos
    rw [← hzr, hzl, h] at h2
    have h3 := congrArg Complex.exp h2
    rw [N29_5Fin.exp_deck, hP.old.exp, hP.old.exp] at h3
    rw [ha h3] at h2
    refine N29_5Fin.deck_ne (show (1 : ℤ) ≠ 0 by norm_num) (a.tipLog (τ z.re)) (h2.trans ?_)
    simp [deck]
  · have h2 : (l.traversal (sheets p φ b.sequence 0).packedLine).run v ≠ pole := fun h3 => by
      refine hz.2 ?_
      rw [h1, Function.comp_apply, h3]; rfl
    show (l.traversal (sheets p φ b.sequence 0).packedLine).run v = pt (z.re : ℂ)
    rw [← hzr, h1, Function.comp_apply, N4_5.pt_value' h2]

variable {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {b' : Ω → PlaneRay} {g : Ω → PlaneField}
  {D : ℚ → Ω → PlaneField}

/-- **A small gap**: contacts at arbitrarily small times. -/
theorem fibre_early (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ))
    (F : FibreData κ p θ φ a b' g D) (hs : (φ - θ) * p.σ / lam p.q - 2 < avoid p.q) (ha : Function.Injective a.η) :
    ∀ᵐ x ∂κ, ∀ N : ℝ, ∃ s, ∃ u < N, (b' x).tipLog u = a.tipLog s := by
  obtain ⟨l, hl, h⟩ := exists_crossing hp hk hd F
  have hg := gap_mem hσ hd
  have h3 := N6_2Germ.n6_2_full p.q (coneWord p ((φ - θ) * p.σ)) .right ⟨hp.1, hk.le⟩
    (N5_2.ready_of_legal (N29_8Fib.cone_legal hp hg)) (by
      rw [coneWord, N7_1.cum_adj_right _ _ le_rfl]; exact hs)
  filter_upwards [F.pair, h _ h3] with x hP hc N
  exact early_meet hP ha hl.1 hc N

/-- **A large gap on the other side**: no contact with the next sheet. -/
theorem fibre_far (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ))
    (F : FibreData κ p θ φ a b' g D) (hl' : avoid p.q ≤ (p.r - (φ - θ) * p.σ) / lam p.q - 2) (ha : Function.Injective a.η) :
    ∀ᵐ x ∂κ, ∀ s u, (b' x).tipLog u ≠ deck 1 (a.tipLog s) := by
  obtain ⟨l, hl, h⟩ := exists_crossing hp hk hd F
  have hg := gap_mem hσ hd
  have h4 := N14_1.ae_avoid_full_of_threshold (k := p.q) ⟨hp.1, hk.le⟩ (N29_8Fib.cone_legal hp hg) .left fun r h0 => by
    rw [coneWord, N7_1.cum_adj_left _ _ h0]; exact hl'
  filter_upwards [F.pair, h _ h4] with x hP h6 s u he
  obtain ⟨y, hy, hyt⟩ := far_touch hP ha hl.1 he
  exact Set.disjoint_left.1 h6 hyt (show 0 < Side.left.sign * y by show 0 < -1 * y; linarith)

end IGBlueprint.Lib.N39_2Fin
