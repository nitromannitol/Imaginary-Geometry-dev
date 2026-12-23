import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Node 48.4: the position of a path which runs through the gaps of a closed set of contacts

One-dimensional and self-contained. `lam` is a simple arc, `Z` a closed set of parameters (the contacts) without intervals. The path `S`
is at the contacts except during disjoint intervals `(α i, β i)` (the tiles); a tile runs from the contact `w i` to the contact `u i`, the
two ends of a component `(u i, w i)` of the complement of `Z`, and each component has one time interval.
`Tiles.exists_pos`: there is a strictly decreasing position of the path, which gives the contact at the time `s` whenever `S s` is a contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N48_4Fin

/-- The continuous inverse of a simple arc. -/
theorem arc_inv {X : Type*} [MetricSpace X] {lam : ℝ → X} (hc : ContinuousOn lam (Icc 0 1)) (hi : InjOn lam (Icc 0 1)) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ z ∈ Icc (0:ℝ) 1, dist (lam z) (lam y) < δ → |z - y| < ε := by
  have hK : IsCompact (Icc (0:ℝ) 1 ∩ {z | ε ≤ |z - y|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hI := (hK.image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  have hn : lam y ∉ lam '' (Icc (0:ℝ) 1 ∩ {z | ε ≤ |z - y|}) := by
    rintro ⟨z, ⟨hz, hz'⟩, e⟩
    have := hi hz hy e
    rw [this] at hz'
    simp at hz'
    linarith
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hI.isOpen_compl _ hn
  refine ⟨δ, hδ, fun z hz hd => ?_⟩
  by_contra h'
  exact h hd ⟨z, ⟨hz, not_lt.1 h'⟩, rfl⟩

/-- The tiles with ends in the contacts. The tile `i` runs from the contact `p i` to the contact `q i`. -/
structure Ends {X ι : Type*} [MetricSpace X] (lam S : ℝ → X) (Z : Set ℝ) (α β p q : ι → ℝ) : Prop where
  cl : ContinuousOn lam (Icc 0 1)
  il : InjOn lam (Icc 0 1)
  cS : ContinuousOn S (Icc 0 1)
  Zs : Z ⊆ Icc 0 1
  lo : ∀ i, 0 ≤ α i
  lt : ∀ i, α i < β i
  hi : ∀ i, β i ≤ 1
  pZ : ∀ i, p i ∈ Z
  qZ : ∀ i, q i ∈ Z
  at0 : ∀ i, S (α i) = lam (p i)
  at1 : ∀ i, S (β i) = lam (q i)
  cover : ∀ s ∈ Icc (0:ℝ) 1, (∃ i, s ∈ Ioo (α i) (β i)) ∨ ∃ y ∈ Z, S s = lam y
  off : ∀ i, ∀ s ∈ Ioo (α i) (β i), ∀ y ∈ Z, S s ≠ lam y
  disj : ∀ i j, (Ioo (α i) (β i) ∩ Ioo (α j) (β j)).Nonempty → α i = α j ∧ β i = β j ∧ p i = p j ∧ q i = q j

namespace Ends

variable {X ι : Type*} [MetricSpace X] {lam S : ℝ → X} {Z : Set ℝ} {α β p q : ι → ℝ}

/-- The point of a tile. -/
def aff (α β p q : ι → ℝ) (i : ι) (s : ℝ) : ℝ := p i + (s - α i) / (β i - α i) * (q i - p i)

open Classical in
/-- The position. -/
def pos (lam S : ℝ → X) (Z : Set ℝ) (α β p q : ι → ℝ) (s : ℝ) : ℝ :=
  if h : ∃ i, s ∈ Ioo (α i) (β i) then aff α β p q h.choose s else Classical.epsilon fun y => y ∈ Z ∧ S s = lam y

variable (H : Ends lam S Z α β p q)
include H

theorem not_tile {s : ℝ} {y : ℝ} (hy : y ∈ Z) (h : S s = lam y) : ¬ ∃ i, s ∈ Ioo (α i) (β i) :=
  fun ⟨i, hi⟩ => H.off i s hi y hy h

theorem pos_contact {s y : ℝ} (hy : y ∈ Z) (h : S s = lam y) : pos lam S Z α β p q s = y := by
  have hn := H.not_tile hy h
  have h1 : pos lam S Z α β p q s = Classical.epsilon fun y => y ∈ Z ∧ S s = lam y := dite_eq_right hn
  have h2 := Classical.epsilon_spec (p := fun y => y ∈ Z ∧ S s = lam y) ⟨y, hy, h⟩
  rw [h1]
  exact H.il (H.Zs h2.1) (H.Zs hy) (h2.2.symm.trans h)

theorem pos_tile {i : ι} {s : ℝ} (hs : s ∈ Icc (α i) (β i)) : pos lam S Z α β p q s = aff α β p q i s := by
  have hb : 0 < β i - α i := sub_pos.2 (H.lt i)
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, H.pos_contact (H.pZ i) (H.at0 i)]; simp [aff]
  rcases hs.2.eq_or_lt with h' | h'
  · rw [h', H.pos_contact (H.qZ i) (H.at1 i), aff, div_self hb.ne']; ring
  have hex : ∃ i, s ∈ Ioo (α i) (β i) := ⟨i, h, h'⟩
  have h1 : pos lam S Z α β p q s = aff α β p q hex.choose s := dite_eq_left hex
  obtain ⟨e1, e2, e3, e4⟩ := H.disj hex.choose i ⟨s, hex.choose_spec, h, h'⟩
  rw [h1, aff, e1, e2, e3, e4, aff]

theorem pos_mem {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (h : ¬ ∃ i, s ∈ Ioo (α i) (β i)) :
    pos lam S Z α β p q s ∈ Z ∧ S s = lam (pos lam S Z α β p q s) := by
  obtain ⟨y, hy, e⟩ := (H.cover s hs).resolve_left h
  rw [H.pos_contact hy e]; exact ⟨hy, e⟩

/-- A tile stays between its ends. -/
theorem aff_near {i : ι} {s y ε : ℝ} (hs : s ∈ Icc (α i) (β i)) (h1 : |p i - y| < ε) (h2 : |q i - y| < ε) :
    |aff α β p q i s - y| < ε := by
  have hb : 0 < β i - α i := sub_pos.2 (H.lt i)
  set r := (s - α i) / (β i - α i) with hr
  have r0 : 0 ≤ r := div_nonneg (by linarith [hs.1]) hb.le
  have r1 : r ≤ 1 := (div_le_one hb).2 (by linarith [hs.2])
  have e : aff α β p q i s - y = (1 - r) * (p i - y) + r * (q i - y) := by rw [aff, ← hr]; ring
  rw [e]
  have h3 := abs_add_le ((1 - r) * (p i - y)) (r * (q i - y))
  rw [abs_mul, abs_mul, abs_of_nonneg r0, abs_of_nonneg (by linarith : 0 ≤ 1 - r)] at h3
  have h4 : (1 - r) * |p i - y| ≤ (1 - r) * max |p i - y| |q i - y| := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have h5 : r * |q i - y| ≤ r * max |p i - y| |q i - y| := mul_le_mul_of_nonneg_left (le_max_right _ _) r0
  have h6 : max |p i - y| |q i - y| < ε := max_lt h1 h2
  linarith

theorem right {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ContinuousWithinAt (pos lam S Z α β p q) (Icc s 1) s := by
  by_cases ht : ∃ i, α i ≤ s ∧ s < β i
  · obtain ⟨i, h1, h2⟩ := ht
    have hc : ContinuousWithinAt (aff α β p q i) (Icc s 1) s := by
      unfold aff; exact Continuous.continuousWithinAt (by fun_prop)
    refine hc.congr_of_eventuallyEq ?_ (H.pos_tile ⟨h1, h2.le⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2)] with t ht ht'
    exact H.pos_tile ⟨h1.trans ht.1, le_of_lt ht'⟩
  push Not at ht
  have hts' := ht
  have hn : ¬ ∃ i, s ∈ Ioo (α i) (β i) := fun ⟨i, hi⟩ => absurd (ht i hi.1.le) (not_le.2 hi.2)
  obtain ⟨hy, e⟩ := H.pos_mem hs hn
  set y := pos lam S Z α β p q s with hyd
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := arc_inv H.cl H.il (H.Zs hy) hε
  obtain ⟨η, hη, h2⟩ := Metric.continuousWithinAt_iff.1 (H.cS s hs) δ hδ
  have key : ∀ t ∈ Icc (0:ℝ) 1, |t - s| < η → ∀ z ∈ Z, S t = lam z → |z - y| < ε := fun t ht hts z hz ez =>
    h1 z (H.Zs hz) (by rw [← ez, ← e]; exact h2 ht hts)
  -- a tile which starts soon and is long
  obtain ⟨η', hη', hle, h3⟩ : ∃ η' > 0, η' ≤ η ∧ ∀ i, s < α i → α i < s + η' → β i < s + η := by
    by_cases hlong : ∃ i, s < α i ∧ α i < s + η ∧ s + η ≤ β i
    · obtain ⟨i, a1, a2, a3⟩ := hlong
      refine ⟨α i - s, by linarith, by linarith, fun j b1 b2 => ?_⟩
      by_contra b3
      have b3 := not_lt.1 b3
      have := H.disj j i ⟨(α i + (s+η))/2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      linarith [this.1]
    · push Not at hlong
      exact ⟨η, hη, le_rfl, hlong⟩
  refine ⟨η', hη', fun {t} ht htd => ?_⟩
  have ht01 : t ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans ht.1, ht.2⟩
  rw [Real.dist_eq] at htd ⊢
  have hts : t < s + η' := by linarith [le_abs_self (t - s)]
  by_cases htt : ∃ i, t ∈ Ioo (α i) (β i)
  · obtain ⟨i, hi⟩ := htt
    have a1 : s ≤ α i := by
      by_contra h
      exact absurd (hts' i (not_le.1 h).le) (not_le.2 (ht.1.trans_lt hi.2))
    have a1' : s < α i := lt_of_le_of_ne a1 fun h => absurd (hts' i h.symm.le) (not_le.2 (h ▸ H.lt i))
    have a2 := h3 i a1' (hi.1.trans hts)
    rw [H.pos_tile (Ioo_subset_Icc_self hi)]
    refine H.aff_near (Ioo_subset_Icc_self hi) ?_ ?_
    · exact key (α i) ⟨H.lo i, (H.lt i).le.trans (H.hi i)⟩ (by rw [abs_lt]; constructor <;> linarith [hi.1]) _ (H.pZ i) (H.at0 i)
    · exact key (β i) ⟨(H.lo i).trans (H.lt i).le, H.hi i⟩ (by rw [abs_lt]; constructor <;> linarith [H.lt i]) _ (H.qZ i) (H.at1 i)
  · obtain ⟨b1, b2⟩ := H.pos_mem ht01 htt
    exact key t ht01 (htd.trans_le hle) _ b1 b2

/-- The path run backwards. -/
theorem flip : Ends lam (fun s => S (1 - s)) Z (fun i => 1 - β i) (fun i => 1 - α i) q p where
  cl := H.cl
  il := H.il
  cS := H.cS.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  Zs := H.Zs
  lo i := by linarith [H.hi i]
  lt i := by linarith [H.lt i]
  hi i := by linarith [H.lo i]
  pZ := H.qZ
  qZ := H.pZ
  at0 i := by show S (1 - (1 - β i)) = _; rw [sub_sub_cancel]; exact H.at1 i
  at1 i := by show S (1 - (1 - α i)) = _; rw [sub_sub_cancel]; exact H.at0 i
  cover s hs := by
    rcases H.cover (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ with ⟨i, hi⟩ | h
    · exact .inl ⟨i, by linarith [hi.2], by linarith [hi.1]⟩
    · exact .inr h
  off i s hs := H.off i (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  disj i j := by
    rintro ⟨s, h1, h2⟩
    obtain ⟨a, b, c, d⟩ := H.disj i j ⟨1 - s, ⟨by linarith [h1.2], by linarith [h1.1]⟩, ⟨by linarith [h2.2], by linarith [h2.1]⟩⟩
    exact ⟨by rw [b], by rw [a], d, c⟩

theorem pos_flip {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    pos lam (fun s => S (1 - s)) Z (fun i => 1 - β i) (fun i => 1 - α i) q p (1 - s) = pos lam S Z α β p q s := by
  have hs' : 1 - s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  by_cases h : ∃ i, s ∈ Ioo (α i) (β i)
  · obtain ⟨i, hi⟩ := h
    have hb : 0 < β i - α i := sub_pos.2 (H.lt i)
    rw [H.pos_tile (Ioo_subset_Icc_self hi), H.flip.pos_tile (i := i) ⟨by linarith [hi.2], by linarith [hi.1]⟩, aff, aff]
    have e1 : 1 - α i - (1 - β i) = β i - α i := by ring
    have e2 : 1 - s - (1 - β i) = β i - s := by ring
    rw [e1, e2]
    field_simp
    ring
  · obtain ⟨a, b⟩ := H.pos_mem hs h
    exact H.flip.pos_contact a (by show S (1 - (1 - s)) = _; rw [sub_sub_cancel]; exact b)

/-- **The position is continuous.** -/
theorem continuousOn_pos : ContinuousOn (pos lam S Z α β p q) (Icc 0 1) := by
  intro s hs
  have h1 := H.right hs
  have hs' : 1 - s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2 := H.flip.right hs'
  have h3 : ContinuousWithinAt (pos lam S Z α β p q) (Icc 0 s) s := by
    have h4 : ContinuousWithinAt (fun t => pos lam (fun s => S (1 - s)) Z (fun i => 1 - β i) (fun i => 1 - α i) q p (1 - t)) (Icc 0 s) s :=
      ContinuousWithinAt.comp (t := Icc (1 - s) 1) h2 (Continuous.continuousWithinAt (by fun_prop))
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine h4.congr (fun t ht => ?_) ?_
    · exact (H.pos_flip ⟨ht.1, ht.2.trans hs.2⟩).symm
    · exact (H.pos_flip hs).symm
  have := h3.union h1
  rwa [Icc_union_Icc_eq_Icc hs.1 hs.2] at this

end Ends

/-- **The tiles of a path.** The contacts contain no interval, and each component of the complement has one time interval. -/
structure Tiles {X ι : Type*} [MetricSpace X] (lam S : ℝ → X) (Z : Set ℝ) (α β u w : ι → ℝ) : Prop extends
    Ends lam S Z α β w u where
  uw : ∀ i, u i < w i
  free : ∀ i, ∀ y ∈ Ioo (u i) (w i), y ∉ Z
  gap : ∀ y ∈ Icc (0:ℝ) 1, y ∉ Z → ∃ i, y ∈ Ioo (u i) (w i)
  thin : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ y ∈ Ioo a b, y ∉ Z
  uni : ∀ i j, u i = u j → w i = w j → α i = α j ∧ β i = β j
  dense : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ i, (Ioo s t ∩ Ioo (α i) (β i)).Nonempty

namespace Tiles

variable {X ι : Type*} [MetricSpace X] {lam S : ℝ → X} {Z : Set ℝ} {α β u w : ι → ℝ} (H : Tiles lam S Z α β u w)
include H

/-- Two components of the complement of the contacts are equal or disjoint. -/
theorem same {i j : ι} {y : ℝ} (hi : y ∈ Ioo (u i) (w i)) (hj : y ∈ Ioo (u j) (w j)) : u i = u j ∧ w i = w j := by
  constructor
  · rcases lt_trichotomy (u i) (u j) with h | h | h
    · exact absurd (H.qZ j) (H.free i _ ⟨h, hj.1.trans hi.2⟩)
    · exact h
    · exact absurd (H.qZ i) (H.free j _ ⟨h, hi.1.trans hj.2⟩)
  · rcases lt_trichotomy (w i) (w j) with h | h | h
    · exact absurd (H.pZ i) (H.free j _ ⟨hj.1.trans hi.2, h⟩)
    · exact h
    · exact absurd (H.pZ j) (H.free i _ ⟨hi.1.trans hj.2, h⟩)

theorem aff_anti (i : ι) {s t : ℝ} (h : s < t) : Ends.aff α β w u i t < Ends.aff α β w u i s := by
  have hb : 0 < β i - α i := sub_pos.2 (H.lt i)
  have h1 : (s - α i) / (β i - α i) < (t - α i) / (β i - α i) := by gcongr
  unfold Ends.aff
  nlinarith [H.uw i]

theorem aff_mem {i : ι} {s : ℝ} (hs : s ∈ Ioo (α i) (β i)) : Ends.aff α β w u i s ∈ Ioo (u i) (w i) := by
  have hb : 0 < β i - α i := sub_pos.2 (H.lt i)
  have e0 : Ends.aff α β w u i (α i) = w i := by simp [Ends.aff]
  have e1 : Ends.aff α β w u i (β i) = u i := by rw [Ends.aff, div_self hb.ne']; ring
  exact ⟨e1 ▸ H.aff_anti i hs.2, e0 ▸ H.aff_anti i hs.1⟩

/-- **The position.** -/
theorem exists_pos : ∃ P : ℝ → ℝ, StrictAntiOn P (Icc 0 1) ∧ ContinuousOn P (Icc 0 1) ∧
    (∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ Z, S s = lam y ↔ P s = y) ∧ (∀ i, P (α i) = w i ∧ P (β i) = u i) ∧
    ∀ i, ∀ s ∈ Icc (0:ℝ) 1, P s ∈ Ioo (u i) (w i) → s ∈ Ioo (α i) (β i) := by
  set P := Ends.pos lam S Z α β w u with hP
  have hE := H.toEnds
  have cP : ContinuousOn P (Icc 0 1) := hE.continuousOn_pos
  have hin : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, P s ∈ Ioo (u i) (w i) → s ∈ Ioo (α i) (β i) := fun i s hs hsP => by
    by_cases h : ∃ j, s ∈ Ioo (α j) (β j)
    · obtain ⟨j, hj⟩ := h
      have h1 := H.aff_mem hj
      rw [← hE.pos_tile (Ioo_subset_Icc_self hj)] at h1
      obtain ⟨a, b⟩ := H.same h1 hsP
      obtain ⟨c, d⟩ := H.uni j i a b
      rwa [← c, ← d]
    · exact absurd (hE.pos_mem hs h).1 (H.free i _ hsP)
  have h01 : ∀ i, α i ∈ Icc (0:ℝ) 1 := fun i => ⟨H.lo i, (H.lt i).le.trans (H.hi i)⟩
  have hPα : ∀ i, P (α i) = w i := fun i => hE.pos_contact (H.pZ i) (H.at0 i)
  have hPt : ∀ i, ∀ s ∈ Icc (α i) (β i), P s = Ends.aff α β w u i s := fun i s hs => hE.pos_tile hs
  have hPI : ∀ s ∈ Icc (0:ℝ) 1, P s ∈ Icc (0:ℝ) 1 := fun s hs => by
    by_cases h : ∃ j, s ∈ Ioo (α j) (β j)
    · obtain ⟨j, hj⟩ := h
      rw [hPt j s (Ioo_subset_Icc_self hj)]
      have h1 := H.aff_mem hj
      exact ⟨(H.Zs (H.qZ j)).1.trans h1.1.le, h1.2.le.trans (H.Zs (H.pZ j)).2⟩
    · exact H.Zs (hE.pos_mem hs h).1
  have hmono : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s < t → P t ≤ P s := by
    intro s hs t ht hst
    by_contra hn
    have hn := not_le.1 hn
    obtain ⟨y, hy, hyZ⟩ := H.thin _ _ (hPI s hs).1 hn (hPI t ht).2
    obtain ⟨i, hi⟩ := H.gap y ⟨(hPI s hs).1.trans hy.1.le, hy.2.le.trans (hPI t ht).2⟩ hyZ
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc hst.le (cP.mono (Icc_subset_Icc hs.1 ht.2)) ⟨hy.1.le, hy.2.le⟩
    have hτi := hin i τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩ (e ▸ hi)
    rcases le_or_gt s (α i) with h | h
    · obtain ⟨τ', hτ', e'⟩ := intermediate_value_Icc h (cP.mono (Icc_subset_Icc hs.1 (h01 i).2)) ⟨hy.1.le, by rw [hPα]; exact hi.2.le⟩
      exact absurd (hin i τ' ⟨hs.1.trans hτ'.1, hτ'.2.trans (h01 i).2⟩ (e' ▸ hi)).1 (not_lt.2 hτ'.2)
    · have h1 : s < τ := lt_of_le_of_ne hτ.1 fun h' => hy.1.ne (by rw [h', e])
      have h2 := H.aff_anti i h1
      rw [← hPt i s ⟨h.le, (h1.trans hτi.2).le⟩, ← hPt i τ (Ioo_subset_Icc_self hτi), e] at h2
      exact absurd hy.1 (not_lt.2 h2.le)
  have hsm : StrictAntiOn P (Icc 0 1) := by
    intro s hs t ht hst
    refine lt_of_le_of_ne (hmono s hs t ht hst) fun e => ?_
    obtain ⟨i, x, ⟨x1, x2⟩, x3⟩ := H.dense s t hs.1 hst ht.2
    obtain ⟨x', x4, x5⟩ := exists_between (lt_min x2 x3.2)
    have x6 := x5.trans_le (min_le_left _ _)
    have x7 := x5.trans_le (min_le_right _ _)
    have h1 := H.aff_anti i x4
    rw [← hPt i x (Ioo_subset_Icc_self x3), ← hPt i x' ⟨(x3.1.trans x4).le, x7.le⟩] at h1
    have hx : x ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans x1.le, x2.le.trans ht.2⟩
    have hx' : x' ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans (x1.trans x4).le, x6.le.trans ht.2⟩
    have h2 := hmono s hs x hx x1
    have h3 := hmono x' hx' t ht x6
    linarith
  refine ⟨P, hsm, cP, fun s hs y hy => ⟨fun h => hE.pos_contact hy h, fun h => ?_⟩, fun i => ⟨hPα i, hE.pos_contact (H.qZ i) (H.at1 i)⟩, hin⟩
  have hn : ¬ ∃ i, s ∈ Ioo (α i) (β i) := fun ⟨i, hi⟩ => by
    have h1 := H.aff_mem hi
    rw [← hPt i s (Ioo_subset_Icc_self hi), h] at h1
    exact H.free i y h1 hy
  rw [(hE.pos_mem hs hn).2]; exact congrArg lam h

end Tiles

end IGBlueprint.Lib.N48_4Fin
