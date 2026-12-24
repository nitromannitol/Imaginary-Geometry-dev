import IGBlueprint.Lib.N79_1DlmOrd

/-!
# Node 79.1, line 2 of a grown cut: the order of the points of a line along the inner edge of the grown cut

`edge_later` is `EdgeRead.later_near` (N79_1DlmOrd) above the tip for a path `δ` which starts anywhere on the old inner edge and ends in the tip, for example the segment
from the force mark to the driver, followed by line 1. The proof is the same.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dmf

open IGBlueprint N79_1Dlm
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge
open scoped Real Classical

/-- Above the tip the time of the path falls with the distance from the tip. -/
theorem edge_later {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (E : EdgeRead I J A T Φ Φc) {δ : ℝ → ℂ} {a b : ℝ}
    (δc : ContinuousOn δ (Icc a b)) (δi : InjOn δ (Icc a b)) (δ0 : (δ a).re = 0) (δn : ∀ v ∈ Icc a b, 0 ≤ (δ v).re)
    (tip : δ b = Φc (J.driver * Complex.I)) (off : ∀ v ∈ Icc a b, δ v ∉ Φ '' strip J.modulus) {y y' u u' : ℝ}
    (h1 : J.driver < y) (h2 : y < y') (hu : u ∈ Icc a b) (hu' : u' ∈ Ico a b)
    (e : Φc (y * Complex.I) = δ u) (e' : Φc (y' * Complex.I) = δ u') : u' ≤ u := by
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < b - u' := by linarith [hu'.2]
  have big : Icc u' b ⊆ Icc a b := Icc_subset_Icc hu'.1 le_rfl
  have uT : ∀ s ∈ Icc (0 : ℝ) 1, u' + (b - u') * s ∈ Icc u' b := fun s hs =>
    ⟨by nlinarith [mul_nonneg hT.le hs.1], by nlinarith [mul_le_mul_of_nonneg_left hs.2 hT.le]⟩
  set β : ℝ → ℂ := fun s => δ (u' + (b - u') * s) with hβ
  have im : β '' Icc 0 1 ⊆ δ '' Icc u' b := by
    rintro _ ⟨s, hs, rfl⟩; exact ⟨_, uT s hs, rfl⟩
  obtain ⟨U, Ub, hS, hin⟩ := arc_pinch E.read (h1.trans h2) (φ := fun s => Φc (s * Complex.I)) (fun s _ => E.lim s) (fun s _ => E.notimg s)
    (β := β) (δc.comp (by fun_prop) fun s hs => big (uT s hs))
    (fun p hp q hq h => by
      have := δi (big (uT p hp)) (big (uT q hq)) h
      exact mul_left_cancel₀ hT.ne' (add_left_cancel this))
    (by simp only [hβ, mul_zero, add_zero]; exact e'.symm)
    (by simp only [hβ, mul_one, add_sub_cancel]; exact tip)
    (fun s hs => off _ (big (uT s hs)))
  have hin' : δ u ∉ β '' Icc 0 1 → δ u ∈ U := fun h => by
    have := hin y ⟨h1, h2⟩ (by rw [e]; exact h)
    rwa [e] at this
  -- the path up to `u` is joined to the outside
  set L : Set ℂ := {w | w.re < 0} with hL
  have Lc : IsPreconnected L := ((convex_Iio (0 : ℝ)).linear_preimage reLm).isPreconnected
  have sep : ∀ v ∈ Icc a u, δ v ∉ δ '' Icc u' b := by
    rintro v hv ⟨w, hw, ew⟩
    have := δi (big hw) ⟨hv.1, hv.2.trans hu.2⟩ ew
    linarith [hw.1, hv.2]
  have c1 : IsPreconnected (L ∪ δ '' Icc a u) := by
    have c2 : IsPreconnected (L ∪ {δ a}) := by
      refine Lc.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.2 ?_))
      rw [hL, Complex.closure_setOfPred_re_lt]
      exact δ0.le
    have m0 : δ a ∈ δ '' Icc a u := ⟨a, ⟨le_rfl, hu.1⟩, rfl⟩
    have e1 : L ∪ δ '' Icc a u = (L ∪ {δ a}) ∪ δ '' Icc a u := by
      rw [union_assoc, union_eq_self_of_subset_left (singleton_subset_iff.2 m0)]
    rw [e1]
    exact c2.union (δ a) (Or.inr rfl) m0 (isPreconnected_Icc.image _ (δc.mono (Icc_subset_Icc le_rfl hu.2)))
  have sub := hS _ c1 (disjoint_left.2 ?_) (disjoint_left.2 ?_)
    ⟨δ u, Or.inr ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩, hin' fun h => sep u ⟨hu.1, le_rfl⟩ (im h)⟩
  · obtain ⟨M, hM⟩ := Ub.exists_norm_le
    have h1 := hM _ (sub (Or.inl (show ((-(|M| + 1) : ℝ) : ℂ).re < 0 by rw [ofReal_re]; linarith [abs_nonneg M])))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self M]
  · rintro z (hz | ⟨v, hv, rfl⟩) hz'
    · obtain ⟨w, hw, rfl⟩ := im hz'
      exact absurd hz (not_lt.2 (δn w (big hw)))
    · exact sep v hv (im hz')
  · rintro z (hz | ⟨v, hv, rfl⟩) hz'
    · obtain ⟨w, hw, rfl⟩ := hz'
      exact lt_asymm (E.maps hw).1 hz
    · exact off v ⟨hv.1, hv.2.trans hu.2⟩ hz'

end IGBlueprint.Lib.N79_1Dmf
