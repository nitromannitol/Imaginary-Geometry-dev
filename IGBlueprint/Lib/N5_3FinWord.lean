import IGBlueprint.Lib.N5_3FinLift
import IGBlueprint.Lib.N5_3
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N37_3

/-! Words with prescribed cumulatives: strictly sorted versions of a word, and the word read by a
pocket whose holder bank carries a constant cumulative. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint

/-! ### Lists of marks -/

theorem cum_list (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun m => if |m.1| ≤ r then m.2 else 0).sum := by
  unfold Word.cum
  exact Fin.sum_univ_fun_getElem (w.atSide s) (fun m : ℝ × ℝ => if |m.1| ≤ r then m.2 else 0)

/-- Marks on the side `σ` at the distances `a i` with the weights `ρ i`, strictly sorted. -/
def marksOf {n : ℕ} (σ : Side) (a ρ : Fin n → ℝ) : Marks :=
  ((insert 0 (Finset.univ.image a)).sort (· ≤ ·)).map
    fun s => (σ.sign * s, ∑ i, if a i = s then ρ i else 0)

theorem sum_marksOf {n : ℕ} (σ : Side) {a : Fin n → ℝ} (ρ : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (r : ℝ) :
    ((marksOf σ a ρ).map fun m => if |m.1| ≤ r then m.2 else 0).sum =
      ∑ i, if a i ≤ r then ρ i else 0 := by
  have hs : ∀ s : ℝ, |σ.sign * s| = |s| := fun s => by cases σ <;> simp [Side.sign]
  have e : ((marksOf σ a ρ).map fun m => if |m.1| ≤ r then m.2 else 0).sum =
      ∑ s ∈ insert 0 (Finset.univ.image a), if |s| ≤ r then ∑ i, if a i = s then ρ i else 0 else 0 := by
    rw [marksOf, List.map_map, Finset.sum_eq_multiset_sum,
      ← Finset.sort_eq (insert 0 (Finset.univ.image a)) (· ≤ ·), Multiset.map_coe, Multiset.sum_coe]
    simp only [Function.comp_def, hs]
  rw [e]
  simp only [← Finset.sum_filter]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i => if a i ≤ r then {a i} else ∅)]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · intro s i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩
      rw [abs_of_nonneg (ha i)] at h
      simp [h]
    · rintro ⟨h, -⟩
      split_ifs at h with h1
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨⟨Or.inr ⟨i, rfl⟩, by rwa [abs_of_nonneg (ha i)]⟩, rfl⟩
      · simp at h

theorem mem_marksOf {n : ℕ} {σ : Side} {a ρ : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) {m : ℝ × ℝ}
    (hm : m ∈ marksOf σ a ρ) : 0 ≤ σ.sign * m.1 ∧ (m.1 = 0 ∨ ∃ i, m.1 = σ.sign * a i) := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
  rw [Finset.mem_sort, Finset.mem_insert, Finset.mem_image] at hs
  have h0 : 0 ≤ s := by
    rcases hs with rfl | ⟨i, -, rfl⟩
    exacts [le_rfl, ha i]
  refine ⟨?_, ?_⟩
  · show 0 ≤ σ.sign * (σ.sign * s)
    rw [← mul_assoc, N6_6.sign_mul_self, one_mul]
    exact h0
  · rcases hs with rfl | ⟨i, -, rfl⟩
    · exact Or.inl (mul_zero _)
    · exact Or.inr ⟨i, rfl⟩

theorem sorted_marksOf {n : ℕ} (σ : Side) (a ρ : Fin n → ℝ) :
    (marksOf σ a ρ).Pairwise fun m m' => σ.sign * m.1 < σ.sign * m'.1 := by
  refine List.Pairwise.map _ (fun s t h => ?_) (Finset.sortedLT_sort _).pairwise
  show σ.sign * (σ.sign * s) < σ.sign * (σ.sign * t)
  rw [← mul_assoc, ← mul_assoc, N6_6.sign_mul_self, one_mul, one_mul]
  exact h

theorem ordered_of_sorted {v : Word}
    (h : ∀ s, (v.atSide s).Pairwise fun m m' => s.sign * m.1 < s.sign * m'.1)
    (h0 : ∀ s, ∀ m ∈ v.atSide s, 0 ≤ s.sign * m.1) : v.ordered := by
  have hl := List.pairwise_iff_get.1 (h .left)
  have hr := List.pairwise_iff_get.1 (h .right)
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · rcases hij.lt_or_eq with h1 | rfl
    · have := hl i j h1
      change -1 * (v.left.get i).1 < -1 * (v.left.get j).1 at this
      show (v.left.get j).1 ≤ (v.left.get i).1
      linarith
    · exact le_rfl
  · have := h0 .left _ (List.get_mem v.left i)
    change 0 ≤ -1 * (v.left.get i).1 at this
    show (v.left.get i).1 ≤ 0
    linarith
  · rcases hij.lt_or_eq with h1 | rfl
    · have := hr i j h1
      change 1 * (v.right.get i).1 < 1 * (v.right.get j).1 at this
      show (v.right.get i).1 ≤ (v.right.get j).1
      linarith
    · exact le_rfl
  · have := h0 .right _ (List.get_mem v.right i)
    change 0 ≤ 1 * (v.right.get i).1 at this
    show 0 ≤ (v.right.get i).1
    linarith

/-- A strictly sorted word with given families of marks on its two sides. -/
theorem exists_word {n : Side → ℕ} (a ρ : (s : Side) → Fin (n s) → ℝ) (ha : ∀ s i, 0 ≤ a s i) :
    ∃ v : Word, v.ordered ∧ v.left.Pairwise (fun a b => b.1 < a.1) ∧
      v.right.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ s r, v.cum s r = ∑ i, if a s i ≤ r then ρ s i else 0) ∧
      ∀ x ∈ v.marks, x = 0 ∨ ∃ s i, x = s.sign * a s i := by
  let v : Word := ⟨marksOf .left (a .left) (ρ .left), marksOf .right (a .right) (ρ .right)⟩
  have hv : ∀ s, v.atSide s = marksOf s (a s) (ρ s) := fun s => by cases s <;> rfl
  refine ⟨v, ordered_of_sorted (fun s => ?_) (fun s m hm => ?_), ?_, ?_, fun s r => ?_, ?_⟩
  · rw [hv]; exact sorted_marksOf _ _ _
  · rw [hv] at hm; exact (mem_marksOf (ha s) hm).1
  · refine (sorted_marksOf .left (a .left) (ρ .left)).imp fun {m m'} h => ?_
    change -1 * m.1 < -1 * m'.1 at h
    linarith
  · refine (sorted_marksOf .right (a .right) (ρ .right)).imp fun {m m'} h => ?_
    change 1 * m.1 < 1 * m'.1 at h
    linarith
  · rw [cum_list, hv, sum_marksOf _ _ (ha s)]
  · rintro x (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact (mem_marksOf (ha .left) (List.get_mem v.left i)).2.imp id fun ⟨j, hj⟩ => ⟨.left, j, hj⟩
    · exact (mem_marksOf (ha .right) (List.get_mem v.right i)).2.imp id fun ⟨j, hj⟩ => ⟨.right, j, hj⟩

/-- **A strictly sorted word with the same cumulatives.** -/
theorem exists_strict (w : Word) : ∃ v : Word, v.ordered ∧
    v.left.Pairwise (fun a b => b.1 < a.1) ∧ v.right.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ s r, v.cum s r = w.cum s r := by
  obtain ⟨v, h1, h2, h3, h4, -⟩ := exists_word (n := fun s => (w.atSide s).length)
    (fun s i => |((w.atSide s).get i).1|) (fun s i => ((w.atSide s).get i).2) fun _ _ => abs_nonneg _
  exact ⟨v, h1, h2, h3, h4⟩

/-! ### Heights through cumulatives, on either side -/

theorem heights_ray {w : Word} (hw : w.ordered) (k : ℝ) {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hm : x ∉ w.marks) : w.heights k x = s.sign * lam k * (1 + w.cum s |x|) := by
  cases s
  · have h : x < 0 := by change 0 < -1 * x at hx; linarith
    rw [N5_3.heights_left hw k h fun i hi => hm (Or.inr (Or.inl ⟨i, hi⟩))]
    simp [Side.sign]
  · have h : 0 < x := by change 0 < 1 * x at hx; linarith
    rw [N5_3.heights_right hw k h.le, abs_of_pos h]
    simp [Side.sign]

theorem cum_right_limit (w : Word) (s : Side) {P : ℝ → Prop}
    (h : ∀ r, 0 < r → P (w.cum s r)) : P (w.cum s 0) := by
  obtain ⟨r, he, hr⟩ := ((N5_3.eventually_cum w s 0).and self_mem_nhdsWithin).exists
  exact he ▸ h r hr

/-! ### The word of a pocket -/

variable {c : Curve} {p : Pocket}

theorem atReal_cont (hp : p.ofChord c) : ContinuousOn p.atReal p.side.ray := fun x hx => by
  obtain ⟨d, -, hd, -⟩ := N6_6.realDerivatives hp hx (coord_base hp hx).1
  exact hd.continuousAt.continuousWithinAt

/-- The distance from the origin of the base point at the distance `r`. -/
def reach (p : Pocket) (r : ℝ) : ℝ := |p.atReal (p.side.sign * r)|

theorem sign_ray (s : Side) {r : ℝ} (hr : 0 < r) : s.sign * r ∈ s.ray := by
  show 0 < s.sign * (s.sign * r)
  rw [← mul_assoc, N6_6.sign_mul_self, one_mul]
  exact hr

theorem ray_eq (s : Side) {x : ℝ} (hx : x ∈ s.ray) : x = s.sign * |x| ∧ 0 < |x| := by
  have h0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
  refine ⟨?_, abs_pos.2 h0⟩
  cases s
  · have h : x < 0 := by change 0 < -1 * x at hx; linarith
    rw [abs_of_neg h]; simp [Side.sign]
  · have h : 0 < x := by change 0 < 1 * x at hx; linarith
    rw [abs_of_pos h]; simp [Side.sign]

theorem reach_mono (hp : p.ofChord c) : StrictMonoOn (reach p) (Ioi 0) := fun _ hr _ _ h =>
  atReal_outward hp hr h

theorem reach_cont (hp : p.ofChord c) : ContinuousOn (reach p) (Ioi 0) :=
  ((atReal_cont hp).comp (continuous_const.mul continuous_id).continuousOn
    fun _ hr => sign_ray _ hr).abs

/-- The distance at which a mark at the distance `a` is read. -/
def entryAt (p : Pocket) (a : ℝ) : ℝ := sInf {r | 0 < r ∧ a ≤ reach p r}

theorem entryAt_nonneg (p : Pocket) (a : ℝ) : 0 ≤ entryAt p a :=
  Real.sInf_nonneg fun _ h => h.1.le

theorem entryAt_le (hp : p.ofChord c) {a r : ℝ} (hr : 0 < r) (h : ∃ t, 0 < t ∧ a ≤ reach p t) :
    entryAt p a ≤ r ↔ a ≤ reach p r := by
  have hb : BddBelow {t | 0 < t ∧ a ≤ reach p t} := ⟨0, fun _ h => h.1.le⟩
  constructor
  · intro hle
    have h1 : ∀ᶠ t in 𝓝[>] r, a ≤ reach p t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt h (hle.trans_lt ht)
      exact hs.2.trans ((reach_mono hp).monotoneOn hs.1 (hr.trans ht) hst.le)
    have h2 : Tendsto (reach p) (𝓝[>] r) (𝓝 (reach p r)) :=
      ((reach_cont hp).continuousAt (Ioi_mem_nhds hr)).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h2 h1
  · exact fun hle => csInf_le hb ⟨hr, hle⟩

/-- **The word read by a pocket**: the holder bank carries the constant cumulative `b`. -/
theorem pocket_word (hp : p.ofChord c) {w : Word} (hw : w.legal) {b : ℝ} (hb : -2 < b) :
    ∃ v : Word, v.legal ∧ p.readsWord w v b := by
  let l := w.atSide p.side
  let V : Fin l.length → Prop := fun i => ∃ t, 0 < t ∧ |(l.get i).1| ≤ reach p t
  let A : (s : Side) → Fin (l.length + 1) → ℝ := fun s =>
    Fin.cases 0 fun i => if s = p.side then entryAt p |(l.get i).1| else 0
  let R : (s : Side) → Fin (l.length + 1) → ℝ := fun s =>
    Fin.cases (if s = p.side then 0 else b) fun i => if s = p.side ∧ V i then (l.get i).2 else 0
  have hA : ∀ s i, 0 ≤ A s i := fun s i => by
    refine Fin.cases le_rfl (fun j => ?_) i
    show 0 ≤ if s = p.side then entryAt p |(l.get j).1| else 0
    split_ifs
    exacts [entryAt_nonneg _ _, le_rfl]
  obtain ⟨v, hv, -, -, hcum, -⟩ := exists_word (n := fun _ => l.length + 1) A R hA
  have hopp : p.side.opp ≠ p.side := by cases p.side <;> simp [Side.opp]
  have h1 : ∀ r, 0 ≤ r → v.cum p.side.opp r = b := fun r hr => by
    rw [hcum, Fin.sum_univ_succ]
    simp only [A, R, Fin.cases_zero, Fin.cases_succ, hopp, ite_false, false_and, ite_self,
      Finset.sum_const_zero, add_zero]
    exact ite_eq_left hr
  have h2 : ∀ r, 0 < r → v.cum p.side r = w.cum p.side (reach p r) := fun r hr => by
    rw [hcum, Fin.sum_univ_succ]
    simp only [A, R, Fin.cases_zero, Fin.cases_succ, ite_true, true_and, ite_self, zero_add]
    show _ = ∑ i : Fin l.length, if |(l.get i).1| ≤ reach p r then (l.get i).2 else 0
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : V i
    · rw [ite_eq_left hi]
      exact if_congr (entryAt_le hp hr hi) rfl rfl
    · rw [ite_eq_right hi, ite_self, ite_eq_right fun h => hi ⟨r, hr, h⟩]
  refine ⟨v, ⟨hv, fun s r hr => ?_⟩, hv, h1, fun x hx => ?_⟩
  · by_cases hs : s = p.side
    · subst hs
      rcases hr.lt_or_eq with h | rfl
      · rw [h2 r h]
        exact hw.2 _ _ (abs_nonneg _)
      · refine cum_right_limit v _ (P := fun t => -2 < t) fun r hr => ?_
        rw [h2 r hr]
        exact hw.2 _ _ (abs_nonneg _)
    · have : s = p.side.opp := by
        cases s <;> cases h : p.side <;> simp_all [Side.opp]
      rw [this, h1 r hr]
      exact hb
  · obtain ⟨he, h0⟩ := ray_eq _ hx
    rw [h2 _ h0, reach, ← he]
    rfl

/-- The heights of a word read by a pocket, off its marks. -/
theorem read_heights (hp : p.ofChord c) {w v : Word} (hw : w.ordered) {b k : ℝ}
    (hv : p.readsWord w v b) {x : ℝ} (hx : x ∉ v.marks) (hx' : x ∉ p.changes w) :
    v.heights k x = if x ∈ p.side.ray then w.heights k (p.atReal x)
      else -(p.side.sign * lam k * (1 + b)) := by
  have h0 : x ≠ 0 := fun h => hx' (h ▸ mem_insert _ _)
  split_ifs with h
  · rw [heights_ray hv.1 k h hx, hv.2.2 x h,
      heights_ray hw k (coord_base hp h).2.2 fun hm => hx' (Or.inr ⟨h, hm⟩)]
    rfl
  · have h' : x ∈ p.side.opp.ray := by
      cases hs : p.side
      · rw [hs] at h
        change ¬ 0 < -1 * x at h
        change 0 < 1 * x
        have : x ≠ 0 := h0
        rcases this.lt_or_gt with h1 | h1 <;> linarith
      · rw [hs] at h
        change ¬ 0 < 1 * x at h
        change 0 < -1 * x
        have : x ≠ 0 := h0
        rcases this.lt_or_gt with h1 | h1 <;> linarith
    rw [heights_ray hv.1 k h' hx, hv.2.1 _ (abs_nonneg _)]
    cases p.side <;> simp [Side.sign, Side.opp]

/-- The two cumulative clauses read by a pocket determine the word up to its cumulatives. -/
theorem read_unique {w w' v v' : Word} {b : ℝ} (hv : p.readsWord w v b) (hv' : p.readsWord w' v' b)
    (hw : ∀ r, 0 ≤ r → w.cum p.side r = w'.cum p.side r) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    v.cum s r = v'.cum s r := by
  have hpos : ∀ r, 0 < r → v.cum p.side r = v'.cum p.side r := fun r hr => by
    have h := hv.2.2 _ (sign_ray p.side hr)
    have h' := hv'.2.2 _ (sign_ray p.side hr)
    have e : |p.side.sign * r| = r := by
      rw [abs_mul, abs_of_pos hr]; cases p.side <;> simp [Side.sign]
    rw [e] at h h'
    rw [h, h', Pocket.read, Pocket.read, hw _ (abs_nonneg _)]
  by_cases hs : s = p.side
  · subst hs
    rcases hr.lt_or_eq with h | rfl
    · exact hpos r h
    · obtain ⟨t, ⟨h1, h2⟩, h3⟩ := (((N5_3.eventually_cum v p.side 0).and
        (N5_3.eventually_cum v' p.side 0)).and self_mem_nhdsWithin).exists
      rw [← h1, ← h2]
      exact hpos t h3
  · have : s = p.side.opp := by
      cases s <;> cases h : p.side <;> simp_all [Side.opp]
    rw [this, hv.2.1 r hr, hv'.2.1 r hr]

end IGBlueprint.Lib.N5_3Fin
