import IGBlueprint.Lib.N14_1FinOvlDefs
import IGBlueprint.Lib.N77_3FinFirstStp
import IGBlueprint.Lib.N11_2FinSca

/-!
# Node 14.1, the overlap: curves which follow the same small disks are close

`strict_div`: a division with weakly increasing times can be replaced by a strict one, with larger disks. `fd_follow`: two curves which follow the
same list of small disks are close to each other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {c c' : Curve} {n : ℕ} {a : ℕ → ℝ} {p : ℕ → Sph} {r R ε : ℝ}

theorem lt_of_step (h : ∀ i < n, a i < a (i + 1)) : ∀ j ≤ n, ∀ i < j, a i < a j := by
  intro j
  induction j with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ j ih =>
    intro hj i hi
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | h1
    · exact h i hj
    · exact (ih (by omega) i h1).trans (h j hj)

/-- **A strict division.** -/
theorem strict_div (hn : 0 < n) (a0 : a 0 = 0) (a1 : a n = 1) (hI : ∀ i ≤ n, a i ∈ unitInterval) (ha : ∀ i < n, a i ≤ a (i + 1)) (hrR : r < R)
    (h : ∀ i < n, ∀ t ∈ Icc (a i) (a (i + 1)), c.run t ∈ ball (p i) r) :
    ∃ b : ℕ → ℝ, b 0 = 0 ∧ b n = 1 ∧ (∀ i < n, b i < b (i + 1)) ∧ ∀ i < n, ∀ t ∈ Icc (b i) (b (i + 1)), c.run t ∈ ball (p i) R := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (N17_2Window.continuous_run c).continuousOn (s := Icc (0 : ℝ) 1)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 hu (R - r) (by linarith)
  set η := min (1 / 2) (δ / 2) with hη
  have η0 : 0 < η := lt_min (by norm_num) (by linarith)
  have η1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ηδ : η < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hq : ∀ i ≤ n, (i : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, (div_le_one hn').2 (Nat.cast_le.2 hi)⟩
  have hd : ∀ i ≤ n, |(1 - η) * a i + η * (i / n) - a i| ≤ η := fun i hi => by
    have e : (1 - η) * a i + η * (i / n) - a i = η * (i / n - a i) := by ring
    rw [e, abs_mul, abs_of_pos η0]
    have h2 : |(i : ℝ) / n - a i| ≤ 1 := abs_le.2 ⟨by linarith [(hq i hi).1, (hI i hi).2], by linarith [(hq i hi).2, (hI i hi).1]⟩
    nlinarith
  have hbI : ∀ i ≤ n, (1 - η) * a i + η * (i / n) ∈ Icc (0 : ℝ) 1 := fun i hi => by
    have h2 := hq i hi
    have h3 := hI i hi
    exact ⟨by have := mul_nonneg (by linarith : 0 ≤ 1 - η) h3.1; have := mul_nonneg η0.le h2.1; linarith,
      by nlinarith [h2.2, h3.2]⟩
  refine ⟨fun i => (1 - η) * a i + η * (i / n), by simp [a0], by simp [a1, hn'.ne'], fun i hi => ?_, fun i hi t ht => ?_⟩
  · have h2 : (i : ℝ) / n < ((i + 1 : ℕ) : ℝ) / n := div_lt_div_of_pos_right (by push_cast; linarith) hn'
    have h3 := mul_le_mul_of_nonneg_left (ha i hi) (by linarith : 0 ≤ 1 - η)
    have h4 := mul_lt_mul_of_pos_left h2 η0
    show (1 - η) * a i + η * (i / n) < (1 - η) * a (i + 1) + η * (((i + 1 : ℕ) : ℝ) / n)
    linarith
  · have h2 := abs_le.1 (hd i hi.le)
    have h3 := abs_le.1 (hd (i + 1) hi)
    have ht1 : (1 - η) * a i + η * (i / n) ≤ t := ht.1
    have ht2 : t ≤ (1 - η) * a (i + 1) + η * (((i + 1 : ℕ) : ℝ) / n) := ht.2
    set s := max (a i) (min t (a (i + 1))) with hs
    have s1 : s ∈ Icc (a i) (a (i + 1)) := ⟨le_max_left _ _, max_le (ha i hi) (min_le_right _ _)⟩
    have s2 : |t - s| ≤ η := by
      rw [hs]
      rcases le_total t (a (i + 1)) with h4 | h4
      · rw [min_eq_left h4]
        rcases le_total (a i) t with h5 | h5
        · rw [max_eq_right h5, sub_self, abs_zero]; exact η0.le
        · rw [max_eq_left h5]; exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [min_eq_right h4, max_eq_right (ha i hi)]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have h6 := h1 t ⟨(hbI i hi.le).1.trans ht1, ht2.trans (hbI (i + 1) hi).2⟩ s ⟨(hI i hi.le).1.trans s1.1, s1.2.trans (hI (i + 1) hi).2⟩
      (by rw [Real.dist_eq]; exact s2.trans_lt ηδ)
    have h7 := mem_ball.1 (h i hi s s1)
    exact mem_ball.2 (by linarith [dist_triangle (c.run t) (c.run s) (p i)])

/-- The data of a strict division. -/
theorem div_data {b : ℕ → ℝ} (b0 : b 0 = 0) (b1 : b n = 1) (hb : ∀ i < n, b i < b (i + 1)) :
    N17_2Glue.Data {i | i < n} b (fun i => b (i + 1)) := by
  have hm := lt_of_step hb
  have lo : ∀ i ≤ n, 0 ≤ b i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact b0.ge
    · rw [← b0]; exact (hm i hi 0 h).le
  have up : ∀ i ≤ n, b i ≤ 1 := fun i hi => by
    rcases hi.eq_or_lt with rfl | h
    · exact b1.le
    · rw [← b1]; exact (hm n le_rfl i h).le
  have mono : ∀ j ≤ n, ∀ i ≤ j, b i ≤ b j := fun j hj i hi => by
    rcases hi.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hm j hj i h).le
  refine ⟨fun i hi => ⟨lo i (le_of_lt hi), hb i hi, up (i + 1) hi⟩, fun i hi j hj hij => ?_, fun u v h0 huv h1 => ?_⟩
  · rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact Or.inl (mono j (le_of_lt hj) (i + 1) h)
    · exact Or.inr (mono i (le_of_lt hi) (j + 1) h)
  · set m := (u + v) / 2 with hmdef
    classical
    have hex : ∃ i, i ≤ n ∧ m < b i := ⟨n, le_rfl, by rw [b1]; linarith⟩
    set i := Nat.find hex
    obtain ⟨h2, h3⟩ := Nat.find_spec hex
    have hi0 : i ≠ 0 := fun e => by
      have h3' : m < b i := h3
      rw [e, b0] at h3'; linarith
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have h2' : i ≤ n := h2
    have h3' : m < b (j + 1) := by have : m < b i := h3; rwa [hj] at this
    have h4 : b j ≤ m := by
      by_contra h5
      exact Nat.find_min hex (show j < Nat.find hex by show j < i; omega) ⟨by omega, not_le.1 h5⟩
    have h6 : max u (b j) < min v (b (j + 1)) :=
      (max_le (show u ≤ m by linarith) h4).trans_lt (lt_min (by linarith) h3')
    obtain ⟨x, x1, x2⟩ := exists_between h6
    exact ⟨j, by show j < n; omega, x, ⟨(le_max_left _ _).trans_lt x1, x2.trans_le (min_le_left _ _)⟩,
      (le_max_right _ _).trans_lt x1, x2.trans_le (min_le_right _ _)⟩

/-- **Two curves which follow the same small disks are close.** -/
theorem fd_follow {a' : ℕ → ℝ} (hn : 0 < n) (hε : 0 < ε) (hr : r < ε / π) (a0 : a 0 = 0) (a1 : a n = 1)
    (hI : ∀ i ≤ n, a i ∈ unitInterval) (ha : ∀ i < n, a i ≤ a (i + 1)) (a0' : a' 0 = 0) (a1' : a' n = 1)
    (hI' : ∀ i ≤ n, a' i ∈ unitInterval) (ha' : ∀ i < n, a' i ≤ a' (i + 1))
    (h : ∀ i < n, ∀ t ∈ Icc (a i) (a (i + 1)), c.run t ∈ ball (p i) r)
    (h' : ∀ i < n, ∀ t ∈ Icc (a' i) (a' (i + 1)), c'.run t ∈ ball (p i) r) : c.fd c' ≤ ε := by
  obtain ⟨b, b0, b1, b2, b3⟩ := strict_div hn a0 a1 hI ha hr h
  obtain ⟨d, d0, d1, d2, d3⟩ := strict_div hn a0' a1' hI' ha' hr h'
  have hb := div_data b0 b1 b2
  have hd := div_data d0 d1 d2
  have cmp : ∀ {b : ℕ → ℝ}, (∀ i < n, b i < b (i + 1)) → ∀ i < n, ∀ j < n, (b (i + 1) ≤ b j ↔ i + 1 ≤ j) := fun {b} hb i hi j hj => by
    have hm := lt_of_step hb
    constructor
    · intro h1
      by_contra h2
      exact absurd (hm (i + 1) hi j (by omega)) (not_lt.2 h1)
    · intro h1
      rcases h1.eq_or_lt with e | h2
      · rw [e]
      · exact (hm j hj.le _ h2).le
  refine N17_2Glue.fd_le_of_pieces hb hd (fun i hi j hj _ => (cmp b2 i hi j hj).trans (cmp d2 i hi j hj).symm) fun i hi => ?_
  refine N77_3Fin.Sup.fd_ball hε (p i) subset_rfl ?_ ?_
  · rw [N15_1.trace_part c (hb.1 i hi).1 (hb.1 i hi).2.1.le (hb.1 i hi).2.2]
    rintro _ ⟨t, ht, rfl⟩; exact b3 i hi t ht
  · rw [N15_1.trace_part c' (hd.1 i hi).1 (hd.1 i hi).2.1.le (hd.1 i hi).2.2]
    rintro _ ⟨t, ht, rfl⟩; exact d3 i hi t ht

/-- A curve follows small disks along itself. -/
theorem exists_disks (c : Curve) (hr : 0 < r) : ∃ n : ℕ, 0 < n ∧ ∀ i < n, ∀ t ∈ Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n),
    c.run t ∈ ball (c.run ((i : ℝ) / n)) r := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (N17_2Window.continuous_run c).continuousOn (s := Icc (0 : ℝ) 1)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 hu r hr
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  refine ⟨m + 1, Nat.succ_pos m, fun i hi t ht => ?_⟩
  have h2 : ((i + 1 : ℕ) : ℝ) / (m + 1 : ℕ) = (i : ℝ) / (m + 1 : ℕ) + 1 / ((m : ℝ) + 1) := by push_cast; ring
  have h3 : ((i + 1 : ℕ) : ℝ) / (m + 1 : ℕ) ≤ 1 := (div_le_one hn).2 (Nat.cast_le.2 hi)
  have h4 : 0 ≤ (i : ℝ) / (m + 1 : ℕ) := by positivity
  rw [h2] at ht h3
  refine mem_ball.2 (h1 t ⟨h4.trans ht.1, ht.2.trans h3⟩ _ ⟨h4, (ht.1.trans ht.2).trans h3⟩ ?_)
  rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
  linarith [ht.2]

end IGBlueprint.Lib.N14_1FinOvl
