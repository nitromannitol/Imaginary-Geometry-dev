import IGBlueprint.Lib.N6_4Marks
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N37_3MC

/-! Node 6.4, the auxiliary chord misses the zero-weight interval. On an open
interval of one side with cumulative weight zero the chord does not touch the
real line by 5.1, and it misses the two end marks. A curve missing a compact
real interval misses a whole closed rectangle around it, by compactness of the
trace; missing a compact set is a measurable event. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

/-- **The chord misses a closed zero-weight interval of the left side.** -/
theorem ae_miss_Icc {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.legal) (hvr : v.ready) {a b : ℝ}
    (hab : a < b) (hb0 : b < 0) (ha : a ∈ v.marks) (hb : b ∈ v.marks)
    (hcum : ∀ x ∈ Ioo a b, v.cum .left |x| = 0) :
    ∀ᵐ c ∂chordal k v, Disjoint c.realTrace (Icc a b) := by
  have hJ : OpenReading v .left (Ioo a b) 0 :=
    ⟨isOpen_Ioo, isConnected_Ioo hab, fun x hx => show (0 : ℝ) < -1 * x by linarith [hx.2], hcum⟩
  have hr : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have h1 := N5_1Full.n5_1_full k v .left (Ioo a b) 0 hk hvr hJ hr
  have h2 := ae_miss_marks hk hv
  filter_upwards [h1, h2] with c h1 h2
  rw [Set.disjoint_left]
  intro x hx hxI
  by_cases hxa : x = a
  · rw [hxa] at hx
    exact h2 a ha (by linarith) hx
  by_cases hxb : x = b
  · rw [hxb] at hx
    exact h2 b hb (by linarith) hx
  exact Set.disjoint_left.1 h1 hx ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩

/-- The closed rectangle around a real interval. -/
def rect (p q h : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Icc p q ∧ z.im ∈ Icc (-h) h}

theorem isCompact_rect (p q h : ℝ) : IsCompact (rect p q h) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |p| + |q| + |h|)).subset ?_
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    have h2 : |z.re| ≤ |p| + |q| := by
      rw [abs_le]
      constructor <;> cases abs_cases p <;> cases abs_cases q <;> linarith [hz.1.1, hz.1.2]
    have h3 : |z.im| ≤ |h| := by
      rw [abs_le]
      constructor <;> cases abs_cases h <;> linarith [hz.2.1, hz.2.2]
    linarith

/-- The shrinking rectangles around `[a, b]`. -/
def rectN (a b : ℝ) (n : ℕ) : Set ℂ := rect (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1))

theorem rectN_succ (a b : ℝ) (n : ℕ) : rectN a b (n + 1) ⊆ rectN a b n := by
  have h : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  intro z hz
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

theorem mem_iInter_rectN {a b : ℝ} {z : ℂ} (hz : ∀ n, z ∈ rectN a b n) :
    z.im = 0 ∧ z.re ∈ Icc a b := by
  have key : ∀ e : ℝ, 0 < e → ∃ n : ℕ, 1 / ((n : ℝ) + 1) < e := fun e he => exists_nat_one_div_lt he
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    obtain ⟨n, hn⟩ := key |z.im| (abs_pos.2 hne)
    have := (hz n).2
    have : |z.im| ≤ 1 / ((n : ℝ) + 1) := abs_le.2 ⟨this.1, this.2⟩
    linarith
  · by_contra hlt
    push_neg at hlt
    obtain ⟨n, hn⟩ := key (a - z.re) (by linarith)
    linarith [(hz n).1.1]
  · by_contra hlt
    push_neg at hlt
    obtain ⟨n, hn⟩ := key (z.re - b) (by linarith)
    linarith [(hz n).1.2]

/-- **A curve missing a compact real interval misses a closed rectangle
around it.** -/
theorem exists_disjoint_rectN {c : Curve} {a b : ℝ} (hc : Disjoint c.realTrace (Icc a b)) :
    ∃ n : ℕ, Disjoint c.trace ((fun z : ℂ => pt z) '' rectN a b n) := by
  by_contra hno
  push_neg at hno
  set t : ℕ → Set Sph := fun n => c.trace ∩ (fun z : ℂ => pt z) '' rectN a b n with ht
  have hcl : ∀ n, IsClosed (t n) := fun n =>
    (N37_3.isCompact_trace c).isClosed.inter
      ((isCompact_rect _ _ _).image OnePoint.continuous_coe).isClosed
  have hne : ∀ n, (t n).Nonempty := fun n => Set.not_disjoint_iff_nonempty_inter.1 (hno n)
  have hdec : ∀ n, t (n + 1) ⊆ t n := fun n y hy =>
    ⟨hy.1, image_mono (rectN_succ a b n) hy.2⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hdec hne
    ((N37_3.isCompact_trace c).inter_right ((isCompact_rect _ _ _).image OnePoint.continuous_coe).isClosed)
    hcl
  rw [mem_iInter] at hy
  obtain ⟨z, -, rfl⟩ := (hy 0).2
  have hz : ∀ n, z ∈ rectN a b n := fun n => by
    obtain ⟨z', hz', he⟩ := (hy n).2
    rw [OnePoint.coe_injective he] at hz'
    exact hz'
  obtain ⟨him, hre⟩ := mem_iInter_rectN hz
  have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hmem : z.re ∈ c.realTrace := by
    show realPt z.re ∈ c.trace
    have := (hy 0).1
    rw [hzr] at this
    exact this
  exact Set.disjoint_left.1 hc hmem hre

theorem measurableSet_miss_rectN (a b : ℝ) (n : ℕ) :
    MeasurableSet {c : Curve | Disjoint c.trace ((fun z : ℂ => pt z) '' rectN a b n)} :=
  N4_1.measurableSet_disjoint_trace ((isCompact_rect _ _ _).image OnePoint.continuous_coe)

end IGBlueprint.Lib.N6_4
