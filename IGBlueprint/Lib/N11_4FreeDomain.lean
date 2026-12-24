import IGBlueprint.Lib.N11_4Invariance
import IGBlueprint.Lib.N11_4Front
import IGBlueprint.Lib.N11_4FreeModel

/-!
# Node 11.4: the domain of the model of the walk-free departure

The alternative chord of `FreeModel` lives in one component of the complement of a closed
connected set `K`: the lower side, the levels beyond `12L`, the segment `w*` through the launch
point of the fixed domain, and a path from it to the last visit of a central arc `c` to the part
`2 ≤ re ≤ 9/2`, `|im| ≤ 7/4` of the box, followed by `c` up to the levels beyond `12L`.
-/

noncomputable section

open Set Filter Topology Complex Metric
open scoped unitInterval

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

namespace Dom

/-- The part of the box which the central arc leaves for the last time. -/
def Q : Set ℂ := {z | (2 ≤ z.re ∧ z.re ≤ 9 / 2) ∧ |z.im| ≤ 7 / 4}

/-- From `(r,0)` to the right, up or down to the height of `z`, and along it to `z`. -/
def path (r : ℝ) (z : ℂ) : Set ℂ :=
  segment ℝ ⟨r, 0⟩ ⟨9 / 2, 0⟩ ∪ segment ℝ ⟨9 / 2, 0⟩ ⟨9 / 2, z.im⟩ ∪ segment ℝ ⟨9 / 2, z.im⟩ z

/-- The segment through the launch point of the fixed domain. -/
def wall (r : ℝ) : Set ℂ := segment ℝ ⟨r, -(3 / 2)⟩ ⟨r, 3 / 2⟩

/-- The side of the wall which the domain sees. -/
def D (r : ℝ) : Set ℂ := {z | z ∈ EndBox.frame ∧ z.re < r ∧ |z.im| < 7 / 4}

theorem mem_frame {z : ℂ} (h1 : -4 ≤ z.re) (h2 : z.re ≤ 5) (h3 : |z.im| ≤ 4) :
    z ∈ EndBox.frame := ⟨⟨h1, h2⟩, h3⟩

theorem Q_frame : Q ⊆ EndBox.frame := fun z hz =>
  mem_frame (by linarith [hz.1.1]) (by linarith [hz.1.2]) (by linarith [hz.2])

theorem frame_compact : IsCompact EndBox.frame := by
  have : EndBox.frame = (Icc (-4) 5 : Set ℝ) ×ℂ Icc (-4) 4 := by
    ext z
    simp only [EndBox.frame, mem_setOf_eq, mem_reProdIm, mem_Icc, abs_le]
  rw [this]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem Q_compact : IsCompact Q := by
  have : Q = (Icc 2 (9 / 2) : Set ℝ) ×ℂ Icc (-(7 / 4)) (7 / 4) := by
    ext z
    simp only [Q, mem_setOf_eq, mem_reProdIm, mem_Icc, abs_le]
  rw [this]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem Q_convex : Convex ℝ Q := by
  have : Q = (Icc 2 (9 / 2) : Set ℝ) ×ℂ Icc (-(7 / 4)) (7 / 4) := by
    ext z
    simp only [Q, mem_setOf_eq, mem_reProdIm, mem_Icc, abs_le]
  rw [this]
  exact (convex_Icc _ _).reProdIm (convex_Icc _ _)

theorem D_convex (r : ℝ) : Convex ℝ (D r) := by
  have : D r = ((Icc (-4) 5 ∩ Iio r : Set ℝ) ×ℂ (Ioo (-(7 / 4)) (7 / 4))) := by
    ext z
    simp only [D, EndBox.frame, mem_setOf_eq, mem_reProdIm, mem_inter_iff, mem_Icc, mem_Iio,
      mem_Ioo, ← abs_lt]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by linarith⟩, h2, h3⟩
  rw [this]
  exact ((convex_Icc _ _).inter (convex_Iio _)).reProdIm (convex_Ioo _ _)

variable {r : ℝ} {z : ℂ}

theorem path_compact (r : ℝ) (z : ℂ) : IsCompact (path r z) := by
  have h : ∀ a b : ℂ, IsCompact (segment ℝ a b) := fun a b => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  exact ((h _ _).union (h _ _)).union (h _ _)

theorem wall_compact (r : ℝ) : IsCompact (wall r) := by
  rw [wall, segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem path_connected (r : ℝ) (z : ℂ) : IsPreconnected (path r z) := by
  refine IsPreconnected.union ⟨9 / 2, z.im⟩ (Or.inr (right_mem_segment _ _ _))
    (left_mem_segment _ _ _) ?_ (convex_segment _ _).isPreconnected
  exact IsPreconnected.union ⟨9 / 2, 0⟩ (right_mem_segment _ _ _) (left_mem_segment _ _ _)
    (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected

theorem path_Q (hr : r ∈ Ioo (5 / 2 : ℝ) 4) (hz : z ∈ Q) : path r z ⊆ Q := by
  have h0 : |(0 : ℝ)| ≤ 7 / 4 := by norm_num
  have h1 : (⟨r, 0⟩ : ℂ) ∈ Q := ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, h0⟩
  have h2 : (⟨9 / 2, 0⟩ : ℂ) ∈ Q := ⟨⟨by norm_num, le_rfl⟩, h0⟩
  have h3 : (⟨9 / 2, z.im⟩ : ℂ) ∈ Q := ⟨⟨by norm_num, le_rfl⟩, hz.2⟩
  exact union_subset (union_subset (Q_convex.segment_subset h1 h2) (Q_convex.segment_subset h2 h3))
    (Q_convex.segment_subset h3 hz)

theorem wall_Q (hr : r ∈ Ioo (5 / 2 : ℝ) 4) : wall r ⊆ Q := by
  have h : ∀ y : ℝ, |y| ≤ 7 / 4 → (⟨r, y⟩ : ℂ) ∈ Q := fun y hy =>
    ⟨⟨by show 2 ≤ r; linarith [hr.1], by show r ≤ 9 / 2; linarith [hr.2]⟩, hy⟩
  exact Q_convex.segment_subset (h _ (by norm_num [abs_of_nonpos])) (h _ (by norm_num [abs_of_nonneg]))

/-- The path stays off the side of the wall which the domain sees, when `z` is on the far part of
the boundary of `Q`. -/
theorem path_off (hr : r ∈ Ioo (5 / 2 : ℝ) 4) (hz : z.re = 9 / 2 ∨ |z.im| = 7 / 4) {u : ℂ}
    (hu : u ∈ path r z) : r ≤ u.re ∨ |u.im| = 7 / 4 := by
  have hr9 : r ≤ 9 / 2 := by linarith [hr.2]
  have hge : Convex ℝ {u : ℂ | r ≤ u.re} := convex_halfSpace_re_ge r
  rcases hu with (hu | hu) | hu
  · exact Or.inl (hge.segment_subset (show r ≤ r from le_rfl) hr9 hu)
  · exact Or.inl (hge.segment_subset (show r ≤ 9 / 2 from hr9) (show r ≤ 9 / 2 from hr9) hu)
  rcases hz with hz | hz
  · exact Or.inl (hge.segment_subset (show r ≤ 9 / 2 from hr9) (show r ≤ z.re by rw [hz]; exact hr9) hu)
  · rw [segment_eq_image] at hu
    obtain ⟨t, -, rfl⟩ := hu
    refine Or.inr ?_
    have : ((1 - t) • (⟨9 / 2, z.im⟩ : ℂ) + t • z).im = z.im := by
      simp only [add_im, smul_im, smul_eq_mul]
      ring
    rw [this, hz]

theorem path_D (hr : r ∈ Ioo (5 / 2 : ℝ) 4) (hz : z.re = 9 / 2 ∨ |z.im| = 7 / 4) :
    Disjoint (D r) (path r z) := by
  refine disjoint_left.2 fun u hu h => ?_
  rcases path_off hr hz h with h1 | h1
  · exact absurd hu.2.1 (not_lt.2 h1)
  · exact absurd hu.2.2 (by rw [h1]; exact lt_irrefl _)

theorem wall_D (r : ℝ) : Disjoint (D r) (wall r) := by
  refine disjoint_left.2 fun u hu h => ?_
  have : u.re = r := by
    rw [wall, segment_eq_image] at h
    obtain ⟨t, -, rfl⟩ := h
    simp only [add_re, smul_re, smul_eq_mul]
    ring
  exact absurd hu.2.1 (by rw [this]; exact lt_irrefl _)

/-! ### The last visit -/

/-- What the construction uses of the central arc. -/
structure Arc (B : EndBox) (c : Curve) : Prop where
  straight : Straight B c
  start : c.start ∈ B.v
  finish : c.finish ∉ B.area

variable {B : EndBox} {c : Curve}

/-- The last visit of the arc to `Q`, at `B.F z`; `z` is on the far part of the boundary of `Q`,
and after the visit the arc is also off the part of the box where the fronts begin. -/
theorem last_visit (hB : B.valid) (h : Arc B c) :
    ∃ u ∈ unitInterval, ∃ z ∈ Q, c.run u = B.F z ∧ (z.re = 9 / 2 ∨ |z.im| = 7 / 4) ∧
      (∀ v ∈ unitInterval, u < v → c.run v ∉ B.F '' Q) ∧
      ∀ v ∈ unitInterval, u ≤ v → c.run v ∉ B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2} := by
  have hz := N11_3Fin.run_cont c
  have hcl : ∀ A : Set ℂ, IsCompact A → A ⊆ EndBox.frame → IsClosed (B.F '' A) :=
    fun A hA hAf => (hA.image_of_continuousOn (hB.1.mono hAf)).isClosed
  set S : Set ℝ := {t ∈ unitInterval | c.run t ∈ B.F '' Q} with hS
  have hSc : IsClosed S :=
    hz.preimage_isClosed_of_isClosed isCompact_Icc.isClosed (hcl Q Q_compact Q_frame)
  obtain ⟨u4, hu4, h4, hbefore⟩ := h.straight.1
  have h4S : u4 ∈ S := by
    obtain ⟨x, ⟨-, hx⟩, he⟩ := h4
    obtain ⟨y, ⟨hy, hy1⟩, hye⟩ := hbefore u4 ⟨hu4.1, le_rfl⟩
    obtain rfl := hB.2.1 hy (by assumption) (hye.trans he.symm)
    refine ⟨hu4, y, ⟨⟨by rw [hx]; norm_num, by rw [hx]; norm_num⟩, ?_⟩, he⟩
    linarith
  have hSb : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have huS : sSup S ∈ S := hSc.csSup_mem ⟨u4, h4S⟩ hSb
  set u := sSup S with hu
  have h4u : u4 ≤ u := le_csSup hSb h4S
  obtain ⟨huI, z, hzQ, hze⟩ := huS
  have hafter : ∀ v ∈ unitInterval, u < v → c.run v ∉ B.F '' Q := fun v hv huv hmem =>
    absurd (le_csSup hSb (show v ∈ S from ⟨hv, hmem⟩)) (not_le.2 huv)
  -- a time before `u4` on the line `9/4`
  have h94 : ∃ s ∈ Icc 0 u4, c.run s ∈ B.line (9 / 4) := by
    set A1 : Set ℂ := EndBox.frame ∩ {z | z.re ≤ 9 / 4} with hA1
    set A2 : Set ℂ := EndBox.frame ∩ {z | 9 / 4 ≤ z.re} with hA2
    have hI : Icc 0 u4 ⊆ unitInterval := Icc_subset_Icc le_rfl hu4.2
    have hcon : IsPreconnected (c.run '' Icc 0 u4) := isPreconnected_Icc.image _ (hz.mono hI)
    have hsub : c.run '' Icc 0 u4 ⊆ B.F '' A1 ∪ B.F '' A2 := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨y, ⟨hy, -⟩, hye⟩ := hbefore t ht
      rcases le_total y.re (9 / 4) with h1 | h1
      · exact Or.inl ⟨y, ⟨hy, h1⟩, hye⟩
      · exact Or.inr ⟨y, ⟨hy, h1⟩, hye⟩
    have hne1 : (c.run '' Icc 0 u4 ∩ B.F '' A1).Nonempty := by
      refine ⟨c.run 0, mem_image_of_mem _ ⟨le_rfl, hu4.1⟩, ?_⟩
      obtain ⟨y, ⟨hy, hy0⟩, hye⟩ := h.start
      have h00 : c.run 0 = c.start := rfl
      exact h00 ▸ ⟨y, ⟨hy, show y.re ≤ 9 / 4 by rw [hy0]; norm_num⟩, hye⟩
    have hne2 : (c.run '' Icc 0 u4 ∩ B.F '' A2).Nonempty := by
      refine ⟨c.run u4, mem_image_of_mem _ ⟨hu4.1, le_rfl⟩, ?_⟩
      obtain ⟨y, ⟨hy, hy4⟩, hye⟩ := h4
      exact ⟨y, ⟨hy, show 9 / 4 ≤ y.re by rw [hy4]; norm_num⟩, hye⟩
    have h1c : IsCompact A1 := frame_compact.inter_right
      (isClosed_le continuous_re continuous_const)
    have h2c : IsCompact A2 := frame_compact.inter_right
      (isClosed_le continuous_const continuous_re)
    obtain ⟨q, ⟨s, hs, rfl⟩, ⟨y1, hy1, e1⟩, ⟨y2, hy2, e2⟩⟩ :=
      isPreconnected_closed_iff.1 hcon _ _ (hcl _ h1c inter_subset_left)
        (hcl _ h2c inter_subset_left) hsub hne1 hne2
    obtain rfl := hB.2.1 hy1.1 hy2.1 (e1.trans e2.symm)
    exact ⟨s, hs, y1, ⟨hy1.1, le_antisymm hy1.2 hy2.2⟩, e1⟩
  obtain ⟨s, hs, hsl⟩ := h94
  have hoff : ∀ v ∈ unitInterval, u ≤ v →
      c.run v ∉ B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2} := fun v hv huv =>
    h.straight.2 s ⟨hs.1, hs.2.trans hu4.2⟩ v hv (hs.2.trans (h4u.trans huv)) hsl
  refine ⟨u, huI, z, hzQ, hze.symm, ?_, hafter, hoff⟩
  -- the visit is not at an inner point of `Q`
  have hu1 : u < 1 := by
    refine lt_of_le_of_ne huI.2 fun h1 => h.finish ?_
    have : c.run 1 = c.finish := rfl
    rw [← this, ← h1, ← hze]
    exact image_mono Q_frame (mem_image_of_mem _ hzQ)
  have hz2 : z.re ≠ 2 := by
    intro h2
    exact hoff u huI le_rfl ⟨z, ⟨Q_frame hzQ, h2.le, hzQ.2.trans (by norm_num)⟩, hze⟩
  by_contra hcon
  rw [not_or] at hcon
  have h1 : 2 < z.re := lt_of_le_of_ne hzQ.1.1 (Ne.symm hz2)
  have h2 : z.re < 9 / 2 := lt_of_le_of_ne hzQ.1.2 hcon.1
  have h3 : |z.im| < 7 / 4 := lt_of_le_of_ne hzQ.2 hcon.2
  set ρ := min (min (z.re - 2) (9 / 2 - z.re)) (7 / 4 - |z.im|) / 2 with hρ
  have hρ0 : 0 < ρ := by
    have := lt_min (lt_min (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 h3)
    positivity
  have hball : closedBall z ρ ⊆ Q := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have hre := abs_le.1 ((abs_re_le_norm (y - z)).trans hy)
    have him := (abs_im_le_norm (y - z)).trans hy
    rw [sub_re] at hre
    rw [sub_im] at him
    have m1 : ρ ≤ (z.re - 2) / 2 := by
      have := (min_le_left (min (z.re - 2) (9 / 2 - z.re)) (7 / 4 - |z.im|)).trans (min_le_left _ _)
      linarith
    have m2 : ρ ≤ (9 / 2 - z.re) / 2 := by
      have := (min_le_left (min (z.re - 2) (9 / 2 - z.re)) (7 / 4 - |z.im|)).trans (min_le_right _ _)
      linarith
    have m3 : ρ ≤ (7 / 4 - |z.im|) / 2 := by
      have := min_le_right (min (z.re - 2) (9 / 2 - z.re)) (7 / 4 - |z.im|)
      linarith
    refine ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, ?_⟩
    have := abs_sub_abs_le_abs_sub y.im z.im
    linarith
  have hnh : B.F '' closedBall z ρ ∈ 𝓝 (c.run u) := by
    rw [← hze]
    exact box_mem_nhds hB hρ0 (hball.trans Q_frame)
  have hcw : Tendsto c.run (𝓝[Ioc u 1] u) (𝓝 (c.run u)) :=
    (hz u huI).mono (fun t ht => ⟨huI.1.trans ht.1.le, ht.2⟩)
  have : (𝓝[Ioc u 1] u).NeBot := left_nhdsWithin_Ioc_neBot hu1
  obtain ⟨v, hv1, hv2⟩ := ((hcw.eventually_mem hnh).and self_mem_nhdsWithin).exists
  exact hafter v ⟨huI.1.trans hv2.1.le, hv2.2⟩ hv2.1 (image_mono hball hv1)

end Dom
end Lib.N11_4F
end IGBlueprint
