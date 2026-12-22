import IGBlueprint.Lib.N42_1FinFit
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N5_2FinL

/-!
# Node 42.1: the readings of the outgoing word

For the chart, the word and the angle of `Fit`, and an angle `θ` of the plan:

* `Fit.crit`: every reading of the outgoing word off its root exceeds `crit k`;
* `Fit.visible`: a point that is no mark and reads less than `avoid k` is visible;
* `Fit.heights`: the frozen reading of the heights.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

theorem turnW_ordered {k : ℝ} {w : Word} (hw : w.ordered) (δ : ℝ) : (turnW k w δ).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · refine Fin.cases (motive := fun i : Fin (w.left.length + 1) => ∀ j : Fin (w.left.length + 1), i ≤ j →
      (turnW k w δ).xL j ≤ (turnW k w δ).xL i) (fun j _ => ?_) (fun i j hij => ?_) i j hij
    · refine Fin.cases (motive := fun j : Fin (w.left.length + 1) =>
        (turnW k w δ).xL j ≤ (turnW k w δ).xL (0 : Fin (w.left.length + 1))) le_rfl (fun j => ?_) j
      exact h2 j
    · refine Fin.cases (motive := fun j : Fin (w.left.length + 1) => i.succ ≤ j →
        (turnW k w δ).xL j ≤ (turnW k w δ).xL i.succ) (fun h => ?_) (fun j h => ?_) j hij
      · exact absurd h (not_le.2 (Fin.succ_pos i))
      · exact h1 (Fin.succ_le_succ_iff.1 h)
  · exact Fin.cases (motive := fun i : Fin (w.left.length + 1) => (turnW k w δ).xL i ≤ 0) le_rfl
      (fun i => h2 i) i
  · refine Fin.cases (motive := fun i : Fin (w.right.length + 1) => ∀ j : Fin (w.right.length + 1),
      i ≤ j → (turnW k w δ).xR i ≤ (turnW k w δ).xR j) (fun j _ => ?_) (fun i j hij => ?_) i j hij
    · refine Fin.cases (motive := fun j : Fin (w.right.length + 1) =>
        (turnW k w δ).xR (0 : Fin (w.right.length + 1)) ≤ (turnW k w δ).xR j) le_rfl (fun j => ?_) j
      exact h4 j
    · refine Fin.cases (motive := fun j : Fin (w.right.length + 1) => i.succ ≤ j →
        (turnW k w δ).xR i.succ ≤ (turnW k w δ).xR j) (fun h => ?_) (fun j h => ?_) j hij
      · exact absurd h (not_le.2 (Fin.succ_pos i))
      · exact h3 (Fin.succ_le_succ_iff.1 h)
  · exact Fin.cases (motive := fun i : Fin (w.right.length + 1) => 0 ≤ (turnW k w δ).xR i) le_rfl
      (fun i => h4 i) i

/-- The heights off the marks in terms of the cumulative. -/
theorem heights_cum {k : ℝ} {w : Word} (hw : w.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hm : x ∉ w.marks) : w.heights k x = s.sign * lam k * (1 + w.cum s |x|) := by
  rw [N14_1.heights_of_unmarked_cum hw k hm]
  have h : 0 < s.sign * x := hx
  cases s <;> simp only [Side.sign] at h ⊢
  · rw [ite_eq_left (by linarith)]
    ring
  · rw [ite_eq_right (by linarith)]
    ring

theorem cum_heights {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hm : x ∉ w.marks) : w.cum s |x| = -1 + s.sign * w.heights k x / lam k := by
  rw [heights_cum hw hx hm]
  have h0 := (lam_pos hk).ne'
  have h1 := N7_3Fin.sign_sq s
  field_simp
  linear_combination (-(1 + w.cum s |x|)) * h1

/-- The cumulative is continuous from outside. -/
theorem cum_right (w : Word) (s : Side) (ρ : ℝ) : ∀ᶠ r in 𝓝[>] ρ, w.cum s r = w.cum s ρ := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ r in 𝓝[>] ρ,
      (|((w.atSide s).get i).1| ≤ r ↔ |((w.atSide s).get i).1| ≤ ρ) := fun i => by
    by_cases hi : |((w.atSide s).get i).1| ≤ ρ
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨fun _ => hi, fun _ => hi.trans (le_of_lt hr)⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 hi))] with r hr
      exact ⟨fun h' => absurd h' (not_le.2 hr), fun h' => absurd h' hi⟩
  filter_upwards [eventually_all.2 h] with r hr
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => by simp only [hr i]

theorem avoid_finite {S : Set ℝ} (hS : S.Finite) (ρ : ℝ) : ∀ᶠ r in 𝓝[>] ρ, r ∉ S := by
  have h := (hS.subset (sdiff_subset (t := {ρ}))).isClosed.isOpen_compl.mem_nhds
    (show ρ ∈ (S \ {ρ})ᶜ from fun h => h.2 rfl)
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with r h1 h2 h3
  exact h1 ⟨h3, ne_of_gt h2⟩

/-- Near every point of a ray there are generic points further out with the same cumulative. -/
theorem exists_generic (w : Word) {s : Side} {x : ℝ} (hx : x ∈ s.ray) {S : Set ℝ} (hS : S.Finite) :
    ∃ x' ∈ s.ray, s.sign * x < s.sign * x' ∧ x' ∉ S ∧ w.cum s |x'| = w.cum s |x| := by
  have h1 : ((fun r => s.sign * r) ⁻¹' S).Finite := hS.preimage fun a _ b _ h => by
    cases s <;> simpa [Side.sign] using h
  obtain ⟨r, h2, h3, h4⟩ := ((cum_right w s |x|).and ((avoid_finite h1 |x|).and
    (self_mem_nhdsWithin (s := Ioi |x|)))).exists
  have h5 : s.sign * (s.sign * r) = r := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have h6 : s.sign * r ∈ s.ray := by
    show 0 < s.sign * (s.sign * r)
    rw [h5]
    exact (abs_nonneg x).trans_lt h4
  refine ⟨s.sign * r, h6, ?_, h3, ?_⟩
  · rw [h5, ← abs_ray hx]
    exact h4
  · rw [abs_ray h6, h5, h2]

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {f : SphereMap} {q : Curve} {w : Word} {l : ℝ}

/-- **The readings of the outgoing word exceed `crit k`.** -/
theorem Fit.crit (hk : 0 < k) (h : Fit k b u f q w l) (ha : b.permits k u) {i : BoundaryTurn}
    (hi : i ∈ u) {s : Side} {x : ℝ} (hx : x ∈ s.ray) :
    crit k < (turnW k w (i.θ - l)).cum s |x| := by
  obtain ⟨S, hS, h1⟩ := h.vis
  obtain ⟨S', hS', h2⟩ := h.flank
  obtain ⟨x', hx', -, hn, he⟩ := exists_generic (turnW k w (i.θ - l)) hx
    (((hS.union hS').union (N7_1H.finite_marks w)).union
      (h.geo.finite_vis b.changes.finite_toSet))
  have hm : x' ∉ (turnW k w (i.θ - l)).marks := by
    rw [turnW_marks]
    exact fun h' => hn (Or.inl (Or.inr h'))
  rw [← he, cum_heights hk (turnW_ordered h.ord _) hx' hm, turnW_heights hk _ _ (ray_ne hx')]
  by_cases hq : f (realPt x') ∈ q.trace
  · have h3 := h2 s x' hx' (fun h' => hn (Or.inl (Or.inl (Or.inr h')))) hq i hi
    have h4 : IGBlueprint.crit k < avoid k := by unfold IGBlueprint.crit avoid; linarith
    exact h4.trans_le h3
  · rcases h.geo.bd s x' hx' with h3 | ⟨y, hy, h3⟩
    · exact absurd h3 hq
    · rw [h3] at hq
      have h4 := h1 s x' hx' (fun h' => hn (Or.inl (Or.inl (Or.inl h')))) y h3 hq
      have h5 := ha i hi s y hy fun h' => hn (Or.inr ⟨⟨s, hx'⟩, y, h', h3, hq⟩)
      unfold Steps.reading at h5
      rw [← h4] at h5
      unfold IGBlueprint.crit
      unfold avoid at h5
      have h6 : w.heights k x' - l * chi k + i.θ * chi k = w.heights k x' + (i.θ - l) * chi k := by ring
      rw [h6] at h5
      linarith

/-- The heights are constant near a point that is no mark. -/
theorem heights_near (k : ℝ) (w : Word) {x : ℝ} (hx : x ∉ w.marks) :
    ∀ᶠ z in 𝓝 x, w.heights k z = w.heights k x :=
  N7_1H.stepsOf_valid k w x fun h => hx (by rw [← N7_1H.coe_marksF]; exact h)

/-- Generic points near `x`, further in or further out. -/
theorem exists_near {s : Side} {x : ℝ} (hx : x ∈ s.ray) {S : Set ℝ} (hS : S.Finite) {p : ℝ → Prop}
    (hp : ∀ᶠ z in 𝓝 x, p z) : (∃ z ∈ s.ray, s.sign * z < s.sign * x ∧ z ∉ S ∧ p z) ∧
      ∃ z ∈ s.ray, s.sign * x < s.sign * z ∧ z ∉ S ∧ p z := by
  have h1 : ∀ᶠ z in 𝓝 x, z ∈ s.ray :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
  have h2 : ∀ᶠ z in 𝓝 x, z ∉ S \ {x} :=
    (hS.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have h3 := hp.and (h1.and h2)
  obtain ⟨z, h4, h5⟩ := ((h3.filter_mono (nhdsWithin_le_nhds (s := Iio x))).and
    (self_mem_nhdsWithin (s := Iio x))).exists
  obtain ⟨z', h4', h5'⟩ := ((h3.filter_mono (nhdsWithin_le_nhds (s := Ioi x))).and
    (self_mem_nhdsWithin (s := Ioi x))).exists
  have h6 : z ∉ S := fun h => h4.2.2 ⟨h, ne_of_lt h5⟩
  have h6' : z' ∉ S := fun h => h4'.2.2 ⟨h, ne_of_gt h5'⟩
  have h7 : z < x := h5
  have h7' : x < z' := h5'
  cases s
  · exact ⟨⟨z', h4'.2.1, by simp only [Side.sign]; linarith, h6', h4'.1⟩,
      ⟨z, h4.2.1, by simp only [Side.sign]; linarith, h6, h4.1⟩⟩
  · exact ⟨⟨z, h4.2.1, by simp only [Side.sign]; linarith, h6, h4.1⟩,
      ⟨z', h4'.2.1, by simp only [Side.sign]; linarith, h6', h4'.1⟩⟩

/-- **The frozen flank reading.** -/
theorem Fit.hidden (hk : 0 < k) (h : Fit k b u f q w l) {i : BoundaryTurn}
    (hi : i ∈ u) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hm : x ∉ w.marks)
    (hq : f (realPt x) ∈ q.trace) : avoid k ≤ (turnW k w (i.θ - l)).cum s |x| := by
  obtain ⟨S, hS, h1⟩ := h.flank
  obtain ⟨⟨x', hx', hlt, hn, h2⟩, -⟩ := exists_near hx hS (heights_near k w hm)
  have hv := turnW_ordered (k := k) h.ord (i.θ - l)
  have hq' : f (realPt x') ∈ q.trace := by
    rcases h.geo.bd s x' hx' with h4 | ⟨y, -, h4⟩
    · exact h4
    · by_contra h5
      rw [h4] at h5
      obtain ⟨y', h6, h7, -⟩ := h.geo.mono s x' hx' x hlt y h4 h5
      exact h7 (h6 ▸ hq)
  have h4 := h1 s x' hx' hn hq' i hi
  rw [cum_heights hk hv hx (by rw [turnW_marks]; exact hm), turnW_heights hk _ _ (ray_ne hx), ← h2]
  exact h4

/-- **The frozen reading at visible points.** -/
theorem Fit.shown (hb : b.valid) (h : Fit k b u f q w l) {x y : ℝ} (hm : x ∉ w.marks)
    (hy : y ∉ b.changes) (he : f (realPt x) = realPt y) (hq : realPt y ∉ q.trace) :
    w.heights k x - l * chi k = b.value y := by
  obtain ⟨S, hS, h1⟩ := h.vis
  have hx0 : x ≠ 0 := fun h' => hm ((N7_1H.mem_marks w x).2 (Or.inl h'))
  obtain ⟨s, hx⟩ := exists_side hx0
  set g : ℝ → ℝ := fun z => (value (f (realPt z))).re with hg
  have hgx : g x = y := by simp only [hg, he]; rfl
  have hc : Tendsto g (𝓝 x) (𝓝 (g x)) := by
    have h2 : Tendsto realPt (𝓝 x) (𝓝[closure half] (realPt x)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto x,
        Eventually.of_forall fun z => realPt_mem z⟩
    have h3 := (h.geo.cont _ (realPt_mem x)).tendsto.comp h2
    have h4 : f (realPt x) ≠ pole := by rw [he]; exact realPt_ne_pole y
    exact (Complex.continuous_re.tendsto _).comp ((N4_5.continuousAt_value h4).tendsto.comp h3)
  rw [hgx] at hc
  obtain ⟨-, x', hx', hlt, hn, h2, h3⟩ := exists_near hx hS ((heights_near k w hm).and
    (hc.eventually (hb y hy)))
  obtain ⟨y', h4, h5, -⟩ := h.geo.mono s x hx x' hlt y he hq
  have h6 := h1 s x' hx' hn y' h4 h5
  have h7 : g x' = y' := by simp only [hg, h4]; rfl
  rw [h7] at h3
  rw [← h2, h6, h3]

end IGBlueprint.Lib.N42_1Fin
