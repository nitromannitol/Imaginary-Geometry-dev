import IGBlueprint.Lib.N14_1FinTrcChnArcCut
import IGBlueprint.Lib.N14_1FinTrcTrfLowS

/-!
# The bank along the slit

`Slt.att'`: if the point `c` of a ray goes to `S u₀`, then the points of the ray up to `c` go to all points `S u`, `u₀ ≤ u < 1`.
`Slt.out`: beyond a free point the bank goes to the free points beyond.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed)

local notation "I" => unitInterval

variable {Z : SphereMap} {S : ℝ → Sph} {j : Side}

theorem ray_zero : (realPt 0 : Sph) = pt 0 := by simp [realPt]

theorem Slt.att' (h : Slt Z S) {c u₀ u : ℝ} (hc : c ∈ j.ray) (hu₀ : u₀ ∈ I) (e : Z (realPt c) = S u₀) (hu : u ∈ Ico u₀ 1) :
    ∃ x ∈ j.ray, |x| ≤ |c| ∧ Z (realPt x) = S u := by
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  by_contra hn
  push Not at hn
  have hZr : Continuous fun x : ℝ => (realPt x : Sph) := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hJc : IsPreconnected (uIcc (0 : ℝ) c) := isPreconnected_uIcc
  have hKc := (hJc.image _ hZr.continuousOn).image Z (h.zp.cont.mono (by rintro _ ⟨x', _, rfl⟩; exact real_closed x'))
  have hI : ∀ {α β : ℝ}, 0 ≤ α → β ≤ 1 → IsClosed (S '' Icc α β) := fun ha hb =>
    (isCompact_Icc.image_of_continuousOn (h.scont.mono (Icc_subset_Icc ha hb))).isClosed
  have hval : ∀ x ∈ uIcc 0 c, ∃ v ∈ Icc u₀ 1, v ≠ u ∧ Z (realPt x) = S v := fun x hx => by
    rcases N14_1FinTrcFwd.uIcc_ray hc hx with rfl | ⟨h1, h2⟩
    · exact ⟨1, ⟨hu₀.2, le_rfl⟩, hu.2.ne', by rw [ray_zero, h.tip]⟩
    · obtain ⟨v, hv, e'⟩ := h.ord j c x hc h1 h2 u₀ hu₀ e
      exact ⟨v, hv, fun e2 => hn x h1 h2 (e2 ▸ e'), e'⟩
  obtain ⟨p, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ⟨v₁, h1, e1⟩, ⟨v₂, h2, e2⟩⟩ := isPreconnected_closed_iff.1 hKc (S '' Icc u₀ u) (S '' Icc u 1) (hI hu₀.1 hu.2.le)
    (hI (hu₀.1.trans hu.1) le_rfl) (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨v, hv, -, e'⟩ := hval x hx
      rcases le_total v u with h3 | h3
      · exact .inl ⟨v, ⟨hv.1, h3⟩, e'.symm⟩
      · exact .inr ⟨v, ⟨h3, hv.2⟩, e'.symm⟩)
    ⟨_, ⟨_, ⟨c, right_mem_uIcc, rfl⟩, rfl⟩, u₀, ⟨le_rfl, hu.1⟩, e.symm⟩
    ⟨_, ⟨_, ⟨0, left_mem_uIcc, rfl⟩, rfl⟩, 1, ⟨hu.2.le, le_rfl⟩, by show S 1 = Z (realPt 0); rw [ray_zero, h.tip]⟩
  obtain ⟨v, hv, hne, e'⟩ := hval x hx
  have hvI : v ∈ I := ⟨hu₀.1.trans hv.1, hv.2⟩
  have a1 := h.sinj ⟨hu₀.1.trans h1.1, h1.2.trans hu.2.le⟩ hvI (e1.trans e')
  have a2 := h.sinj ⟨hu₀.1.trans (hu.1.trans h2.1), h2.2⟩ hvI (e2.trans e')
  exact hne (le_antisymm (a1 ▸ h1.2) (a2 ▸ h2.1))

/-- The free points of a bank keep their order, both ways. -/
theorem Slt.free_iff (h : Slt Z S) {x x' y y' : ℝ} (hx : x ∈ j.ray) (hx' : x' ∈ j.ray) (e : Z (realPt x) = realPt y) (hy : realPt y ∉ S '' I)
    (e' : Z (realPt x') = realPt y') (hy' : realPt y' ∉ S '' I) : |x| < |x'| ↔ |y| < |y'| := by
  have key : ∀ {x x' y y' : ℝ}, x ∈ j.ray → x' ∈ j.ray → Z (realPt x) = realPt y → realPt y ∉ S '' I → Z (realPt x') = realPt y' →
      |x| < |x'| → |y| < |y'| := fun hx hx' e hy e' hl => by
    obtain ⟨y'', -, h1, -, h2⟩ := h.mono j _ _ hx hx' hl _ e hy
    rwa [N7_3Fin.realPt_inj (e'.symm.trans h1)]
  refine ⟨key hx hx' e hy e', fun hl => ?_⟩
  rcases lt_trichotomy |x| |x'| with h1 | h1 | h1
  · exact h1
  · have := ray_abs hx hx' h1
    subst this
    rw [N7_3Fin.realPt_inj (e.symm.trans e')] at hl; exact absurd hl (lt_irrefl _)
  · exact absurd (key hx' hx e' hy' e h1) hl.le.not_gt

/-- A point of the bank which goes to the slit is nearer than one which goes to a free point. -/
theorem Slt.slit_lt (h : Slt Z S) {x x' : ℝ} (hx : x ∈ j.ray) (hx' : x' ∈ j.ray) (hs : Z (realPt x) ∈ S '' I) (hs' : Z (realPt x') ∉ S '' I) :
    |x| < |x'| := by
  by_contra hl
  obtain ⟨u, hu, e⟩ := hs
  obtain ⟨u', hu', e'⟩ := h.ord j x x' hx hx' (not_lt.1 hl) u hu e.symm
  exact hs' (by rw [e']; exact ⟨u', ⟨hu.1.trans hu'.1, hu'.2⟩, rfl⟩)

/-- The order along the slit, both ways. -/
theorem Slt.slit_iff (h : Slt Z S) {x x' u u' : ℝ} (hx : x ∈ j.ray) (hx' : x' ∈ j.ray) (hu : u ∈ I) (hu' : u' ∈ I) (e : Z (realPt x) = S u)
    (e' : Z (realPt x') = S u') : |x| < |x'| ↔ u' < u := by
  have key : ∀ {x x' u u' : ℝ}, x ∈ j.ray → x' ∈ j.ray → u ∈ I → u' ∈ I → Z (realPt x) = S u → Z (realPt x') = S u' → |x| ≤ |x'| → u' ≤ u :=
    fun hx hx' hu hu' e e' hl => by
      obtain ⟨v, hv, e1⟩ := h.ord j _ _ hx' hx hl _ hu' e'
      rw [h.sinj hu ⟨hu'.1.trans hv.1, hv.2⟩ (e.symm.trans e1)]; exact hv.1
  constructor
  · intro hl
    refine lt_of_le_of_ne (key hx hx' hu hu' e e' hl.le) fun h1 => ?_
    subst h1
    rw [h.inj j x x' hx hx' (e.trans e'.symm)] at hl; exact lt_irrefl _ hl
  · intro hl
    by_contra h1
    exact absurd (key hx' hx hu' hu e' e (not_lt.1 h1)) (not_le.2 hl)

end IGBlueprint.Lib.N14_1FinTrc
