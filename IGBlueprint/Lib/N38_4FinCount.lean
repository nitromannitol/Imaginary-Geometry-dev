import IGBlueprint.Lib.N38_4FinDefs

/-!
# Node 38.4: the repeated points are countable

Let `x`, `y` be repeated points of one shore, `x` nearer to the source, and `v` a rational point between them, visited
at the single time `T`. Every visit of `x` is followed by one of `v`, so it is at most `T`. Every visit of `y` comes
after one of `v`, so it is at least `T`. So the intervals between two visits of the repeated points are disjoint.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_4Fin

open IGBlueprint IGBlueprint.Lib

/-- A rational point between two points of a shore. -/
theorem rat_between {s : Side} {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) (h : |x| < |y|) :
    ∃ q : ℚ, (q : ℝ) ≠ 0 ∧ (q : ℝ) ∈ s.ray ∧ |x| < |(q : ℝ)| ∧ |(q : ℝ)| < |y| := by
  cases s with
  | right =>
    have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
    have hy' : 0 < y := by simpa [Side.ray, Side.sign] using hy
    rw [abs_of_pos hx', abs_of_pos hy'] at h
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    have hq : (0 : ℝ) < q := hx'.trans h1
    exact ⟨q, hq.ne', by simpa [Side.ray, Side.sign] using hq, by rwa [abs_of_pos hx', abs_of_pos hq],
      by rwa [abs_of_pos hy', abs_of_pos hq]⟩
  | left =>
    have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
    have hy' : y < 0 := by simpa [Side.ray, Side.sign] using hy
    rw [abs_of_neg hx', abs_of_neg hy'] at h
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show y < x by linarith)
    have hq : (q : ℝ) < 0 := h2.trans hx'
    exact ⟨q, hq.ne, by simpa [Side.ray, Side.sign] using hq, by rw [abs_of_neg hx', abs_of_neg hq]; linarith,
      by rw [abs_of_neg hy', abs_of_neg hq]; linarith⟩

/-- All visits of the nearer point come before all visits of the farther point. -/
theorem visits_sep {c : Curve} (h1 : Front c) (h2 : Back c) (h3 : Once c) {s : Side} {x y : ℝ} (hx : x ∈ s.ray)
    (hy : y ∈ s.ray) (h : |x| < |y|) {t u : unitInterval} (ht : c.rep t = realPt x) (hu : c.rep u = realPt y) :
    t ≤ u := by
  obtain ⟨q, q0, qs, q1, q2⟩ := rat_between hx hy h
  obtain ⟨a, a1, a2⟩ := h2 s x hx q qs q1 t ht
  obtain ⟨b, b1, b2⟩ := h1 s q qs y hy q2 u hu
  exact (show t ≤ a from a1).trans ((h3 q q0 a b a2 b2).le.trans b1)

/-- Two times of visit of a repeated point. -/
theorem two_times {c : Curve} {z : Sph} (h : z ∈ c.multiple) : ∃ t u : unitInterval, t < u ∧ c.rep t = z ∧ c.rep u = z := by
  obtain ⟨a, b, ⟨a1, a2⟩, ⟨b1, b2⟩, hab⟩ := one_lt_encard_iff.1 h
  have ea : c.rep ⟨a, a1⟩ = z := (N17_2Chart.run_coe c ⟨a, a1⟩).symm.trans a2
  have eb : c.rep ⟨b, b1⟩ = z := (N17_2Chart.run_coe c ⟨b, b1⟩).symm.trans b2
  rcases lt_or_gt_of_ne hab with h1 | h1
  · exact ⟨⟨a, a1⟩, ⟨b, b1⟩, h1, ea, eb⟩
  · exact ⟨⟨b, b1⟩, ⟨a, a1⟩, h1, eb, ea⟩

theorem ray_inj {s : Side} {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) (h : |x| = |y|) : x = y := by
  cases s with
  | right =>
    have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
    have hy' : 0 < y := by simpa [Side.ray, Side.sign] using hy
    rwa [abs_of_pos hx', abs_of_pos hy'] at h
  | left =>
    have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
    have hy' : y < 0 := by simpa [Side.ray, Side.sign] using hy
    rw [abs_of_neg hx', abs_of_neg hy'] at h
    linarith

/-- **The repeated points are countable.** -/
theorem countStep : CountStep := by
  intro c h1 h2 h3 e
  have hex : ∀ z : Sph, ∃ p : unitInterval × unitInterval, z ∈ c.multiple → p.1 < p.2 ∧ c.rep p.1 = z ∧ c.rep p.2 = z :=
    fun z => by
      by_cases hz : z ∈ c.multiple
      · obtain ⟨t, u, h⟩ := two_times hz
        exact ⟨(t, u), fun _ => h⟩
      · exact ⟨(0, 0), fun h => absurd h hz⟩
  choose p hp using hex
  refine PairwiseDisjoint.countable_of_isOpen (s := fun z => Ioo ((p z).1 : ℝ) (p z).2) ?_ (fun _ _ => isOpen_Ioo)
    fun z hz => nonempty_Ioo.2 (hp z hz.2).1
  have key : ∀ x ∈ e.ray, ∀ y ∈ e.ray, |x| < |y| → realPt x ∈ c.multiple → realPt y ∈ c.multiple →
      Disjoint (Ioo ((p (realPt x)).1 : ℝ) (p (realPt x)).2) (Ioo ((p (realPt y)).1 : ℝ) (p (realPt y)).2) :=
    fun x hx y hy h mx my => by
      have h4 : ((p (realPt x)).2 : ℝ) ≤ (p (realPt y)).1 :=
        visits_sep h1 h2 h3 hx hy h (hp _ mx).2.2 (hp _ my).2.1
      exact disjoint_left.2 fun r r1 r2 => by linarith [r1.2, r2.1]
  rintro _ ⟨⟨x, hx, rfl⟩, mx⟩ _ ⟨⟨y, hy, rfl⟩, my⟩ hne
  rcases lt_trichotomy |x| |y| with h | h | h
  · exact key x hx y hy h mx my
  · exact absurd (congrArg realPt (ray_inj hx hy h)) hne
  · exact (key y hy x hx h my mx).symm

end IGBlueprint.Lib.N38_4Fin
