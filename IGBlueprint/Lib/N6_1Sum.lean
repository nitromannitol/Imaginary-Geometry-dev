import IGBlueprint.Ends

/-!
# Node 6.1: weighted sums over marks that agree off a union of intervals

For two lists of marks with nonnegative positions whose cumulative weights agree at `0` and at
every positive point off a finite union of disjoint closed intervals `[α b, β b]` (`0 < α b`),
the weighted sums `Σ ρ ψ(x)` agree for every `ψ` that is constant on the positions of each
interval (`msum_eq_of_cum`). This is the bookkeeping of the printed proof (IG.tex 2256–2311):
changed marks of a ball are either active together (then only the ball's own terms differ) or
swallowed together (then the ball contributes its total weight, which is the same for both words).
-/

set_option autoImplicit false
noncomputable section

open Set Finset

namespace IGBlueprint.Lib.N6_1

open IGBlueprint

/-- The weighted sum `Σ ρ f(x)` over a list of marks. -/
def msum (l : Marks) (f : ℝ → ℝ) : ℝ := ∑ i : Fin l.length, (l.get i).2 * f (l.get i).1

/-- The cumulative weight up to distance `y`. -/
def ccum (l : Marks) (y : ℝ) : ℝ :=
  ∑ i : Fin l.length, if |(l.get i).1| ≤ y then (l.get i).2 else 0

theorem cum_eq_ccum (w : Word) (s : Side) (y : ℝ) : w.cum s y = ccum (w.atSide s) y := rfl

theorem msum_congr {l : Marks} {f g : ℝ → ℝ} (h : ∀ p ∈ l, f p.1 = g p.1) :
    msum l f = msum l g := by
  unfold msum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h _ (List.get_mem l i)]

theorem msum_sub (l : Marks) (f g : ℝ → ℝ) :
    msum l (fun x => f x - g x) = msum l f - msum l g := by
  unfold msum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem msum_mul_const (l : Marks) (f : ℝ → ℝ) (c : ℝ) :
    msum l (fun x => c * f x) = c * msum l f := by
  unfold msum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem msum_sum {ι : Type*} (l : Marks) (S : Finset ι) (f : ι → ℝ → ℝ) :
    msum l (fun x => ∑ k ∈ S, f k x) = ∑ k ∈ S, msum l (f k) := by
  unfold msum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-- With nonnegative positions, the cumulative weight is the sum of the indicator of `[0, y]`. -/
theorem msum_le_eq_ccum {l : Marks} (hl : ∀ p ∈ l, 0 ≤ p.1) (y : ℝ) :
    msum l (fun x => if x ≤ y then 1 else 0) = ccum l y := by
  unfold msum ccum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg (hl _ (List.get_mem l i))]
  by_cases h : (l.get i).1 ≤ y
  · simp [h]
  · simp [h]

/-- The positions of a list. -/
def posSet (l : Marks) : Finset ℝ := (l.map Prod.fst).toFinset

theorem mem_posSet {l : Marks} {p : ℝ × ℝ} (hp : p ∈ l) : p.1 ∈ posSet l := by
  unfold posSet
  rw [List.mem_toFinset]
  exact List.mem_map_of_mem hp

/-- The weight at a position. -/
def mass (l : Marks) (p : ℝ) : ℝ := msum l (fun x => if x = p then 1 else 0)

/-- Fiberwise form of the weighted sum. -/
theorem msum_eq_sum_mass {l : Marks} {P : Finset ℝ} (hP : ∀ p ∈ l, p.1 ∈ P) (f : ℝ → ℝ) :
    msum l f = ∑ p ∈ P, f p * mass l p := by
  unfold mass
  have e : ∀ p ∈ P, f p * msum l (fun x => if x = p then 1 else 0) =
      msum l (fun x => f p * if x = p then 1 else 0) := fun p _ => (msum_mul_const l _ (f p)).symm
  rw [Finset.sum_congr rfl e, ← msum_sum]
  refine msum_congr fun q hq => ?_
  rw [Finset.sum_eq_single q.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (hP q hq) h

/-! ### The bookkeeping lemma -/

section Main

variable {ι : Type*} {S : Finset ι} {α β : ι → ℝ}

/-- A point just below a positive point `p` off a closed set `U`: positive, off `U`, and with no
point of the finite set `Q` in between. -/
theorem exists_below {U : Set ℝ} {p : ℝ} (hp : 0 < p) (Q : Finset ℝ) (hgap : ∃ ε > 0, ∀ y ∈ Ioo (p - ε) p, y ∉ U) :
    ∃ y', 0 < y' ∧ y' < p ∧ y' ∉ U ∧ ∀ q ∈ Q, q < p → q ≤ y' := by
  obtain ⟨ε, hε, hεU⟩ := hgap
  set M : ℝ := ((insert 0 Q).filter (· < p)).max' ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hp⟩⟩
    with hM
  have hMp : M < p := by
    have := Finset.max'_mem ((insert 0 Q).filter (· < p))
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hp⟩⟩
    exact (Finset.mem_filter.1 this).2
  have hM0 : 0 ≤ M := Finset.le_max' _ 0 (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hp⟩)
  set y' := (max M (p - ε) + p) / 2 with hy'
  have h1 : max M (p - ε) < p := max_lt hMp (by linarith)
  refine ⟨y', ?_, ?_, ?_, fun q hq hqp => ?_⟩
  · have : M ≤ max M (p - ε) := le_max_left _ _
    rw [hy']; linarith
  · rw [hy']; linarith
  · refine hεU y' ⟨?_, ?_⟩
    · have : p - ε ≤ max M (p - ε) := le_max_right _ _
      rw [hy']; linarith
    · rw [hy']; linarith
  · have hqM : q ≤ M := Finset.le_max' _ q (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hq, hqp⟩)
    have : M ≤ max M (p - ε) := le_max_left _ _
    rw [hy']; linarith

/-- A point just above `p` off a closed set `U`, with no point of `Q` in between. -/
theorem exists_above {U : Set ℝ} {p : ℝ} (Q : Finset ℝ) (hgap : ∃ ε > 0, ∀ y ∈ Ioo p (p + ε), y ∉ U) :
    ∃ y', p < y' ∧ y' ∉ U ∧ ∀ q ∈ Q, p < q → y' < q := by
  obtain ⟨ε, hε, hεU⟩ := hgap
  set Q' := Q.filter (p < ·)
  by_cases hQ : Q'.Nonempty
  · set m := Q'.min' hQ
    have hm : p < m := (Finset.mem_filter.1 (Finset.min'_mem Q' hQ)).2
    have h1 : p < min m (p + ε) := lt_min hm (by linarith)
    have h2 : min m (p + ε) ≤ p + ε := min_le_right _ _
    have h3 : min m (p + ε) ≤ m := min_le_left _ _
    refine ⟨(p + min m (p + ε)) / 2, by linarith, hεU _ ⟨by linarith, by linarith⟩,
      fun q hq hpq => ?_⟩
    have hmq : m ≤ q := Finset.min'_le _ q (Finset.mem_filter.2 ⟨hq, hpq⟩)
    linarith
  · refine ⟨p + ε / 2, by linarith, hεU _ ⟨by linarith, by linarith⟩, fun q hq hpq => ?_⟩
    exact absurd ⟨q, Finset.mem_filter.2 ⟨hq, hpq⟩⟩ hQ


/-- The weighted sum of a difference of indicators of `[0, y]` and `[0, y']`. -/
theorem msum_Ioc {l : Marks} (hl : ∀ p ∈ l, 0 ≤ p.1) (y y' : ℝ) :
    msum l (fun x => (if x ≤ y then 1 else 0) - (if x ≤ y' then 1 else 0)) = ccum l y - ccum l y' := by
  rw [msum_sub, msum_le_eq_ccum hl, msum_le_eq_ccum hl]

theorem mem_posSet_union {l₁ l₂ : Marks} {p : ℝ × ℝ} (hp : p ∈ l₁ ∨ p ∈ l₂) :
    p.1 ∈ posSet l₁ ∪ posSet l₂ := by
  rcases hp with hp | hp
  · exact Finset.mem_union_left _ (mem_posSet hp)
  · exact Finset.mem_union_right _ (mem_posSet hp)

open Classical in
/-- **Sums that agree off a union of intervals.** -/
theorem msum_eq_of_cum {l₁ l₂ : Marks} (hl₁ : ∀ p ∈ l₁, 0 ≤ p.1) (hl₂ : ∀ p ∈ l₂, 0 ≤ p.1)
    (hα : ∀ b ∈ S, 0 < α b)
    (hdisj : ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' → Disjoint (Icc (α b) (β b)) (Icc (α b') (β b')))
    (h0 : ccum l₁ 0 = ccum l₂ 0)
    (hO : ∀ y, 0 < y → (∀ b ∈ S, y ∉ Icc (α b) (β b)) → ccum l₁ y = ccum l₂ y)
    {ψ : ℝ → ℝ} (hψ : ∀ b ∈ S, ∀ x ∈ posSet l₁ ∪ posSet l₂, ∀ x' ∈ posSet l₁ ∪ posSet l₂,
      x ∈ Icc (α b) (β b) → x' ∈ Icc (α b) (β b) → ψ x = ψ x') :
    msum l₁ ψ = msum l₂ ψ := by
  set P := posSet l₁ ∪ posSet l₂ with hP
  set U : Set ℝ := ⋃ b ∈ S, Icc (α b) (β b) with hU
  have hUc : IsClosed U := isClosed_biUnion_finset fun b _ => isClosed_Icc
  have hP₁ : ∀ p ∈ l₁, p.1 ∈ P := fun p hp => mem_posSet_union (Or.inl hp)
  have hP₂ : ∀ p ∈ l₂, p.1 ∈ P := fun p hp => mem_posSet_union (Or.inr hp)
  have hPnn : ∀ x ∈ P, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact hl₁ q hq
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact hl₂ q hq
  -- the weight of an interval `(y', y]` read on `P`
  have hint : ∀ (y y' : ℝ) (E : ℝ → ℝ), (∀ x ∈ P, E x = (if x ≤ y then 1 else 0) -
      (if x ≤ y' then 1 else 0)) → (0 < y ∨ y = 0) → (0 < y' ∨ y' = 0) →
      (y ∉ U) → (y' ∉ U) → msum l₁ E = msum l₂ E := by
    intro y y' E hE hy hy' hyU hy'U
    have e₁ : msum l₁ E = ccum l₁ y - ccum l₁ y' :=
      (msum_congr fun p hp => hE p.1 (hP₁ p hp)).trans (msum_Ioc hl₁ y y')
    have e₂ : msum l₂ E = ccum l₂ y - ccum l₂ y' :=
      (msum_congr fun p hp => hE p.1 (hP₂ p hp)).trans (msum_Ioc hl₂ y y')
    have hc : ∀ z, (0 < z ∨ z = 0) → z ∉ U → ccum l₁ z = ccum l₂ z := by
      rintro z (hz | rfl) hzU
      · exact hO z hz fun b hb hzb => hzU (Set.mem_biUnion hb hzb)
      · exact h0
    rw [e₁, e₂, hc y hy hyU, hc y' hy' hy'U]
  -- masses off the union agree
  have hK1 : ∀ p ∈ P, p ∉ U → mass l₁ p = mass l₂ p := by
    intro p hpP hpU
    rcases eq_or_lt_of_le (hPnn p hpP) with h0p | hp
    · subst h0p
      have e : ∀ {l : Marks}, (∀ q ∈ l, 0 ≤ q.1) → mass l 0 = ccum l 0 := by
        intro l hl
        rw [mass, ← msum_le_eq_ccum hl]
        refine msum_congr fun q hq => ?_
        have := hl q hq
        by_cases h : q.1 = 0
        · simp [h]
        · have h' : ¬ q.1 ≤ 0 := fun h'' => h (le_antisymm h'' this)
          simp [h, h']
      rw [e hl₁, e hl₂, h0]
    · have hgap : ∃ ε > 0, ∀ y ∈ Ioo (p - ε) p, y ∉ U := by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUc.isOpen_compl p hpU
        refine ⟨ε, hε, fun y hy => hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hy.2])]
        linarith [hy.1]
      obtain ⟨y', hy'0, hy'p, hy'U, hy'Q⟩ := exists_below hp P hgap
      refine hint p y' _ (fun x hx => ?_) (Or.inl hp) (Or.inl hy'0) hpU hy'U
      by_cases hxp : x = p
      · subst hxp
        have : ¬ x ≤ y' := not_le.2 hy'p
        simp [this]
      · rcases lt_or_gt_of_ne hxp with hlt | hgt
        · have h1 : x ≤ y' := hy'Q x hx hlt
          simp [hxp, hlt.le, h1]
        · have h1 : ¬ x ≤ p := not_le.2 hgt
          have h2 : ¬ x ≤ y' := fun h => h1 (h.trans hy'p.le)
          simp [hxp, h1, h2]
  -- total masses of the intervals agree
  have hK2 : ∀ b ∈ S, ∑ p ∈ P.filter (· ∈ Icc (α b) (β b)), mass l₁ p =
      ∑ p ∈ P.filter (· ∈ Icc (α b) (β b)), mass l₂ p := by
    intro b hb
    by_cases hαβ : α b ≤ β b
    · -- the other intervals form a closed set missing both ends
      set U' : Set ℝ := ⋃ b' ∈ S.erase b, Icc (α b') (β b') with hU'
      have hU'c : IsClosed U' := isClosed_biUnion_finset fun b' _ => isClosed_Icc
      have hnot : ∀ x ∈ Icc (α b) (β b), x ∉ U' := by
        intro x hx hx'
        obtain ⟨b', hb', hxb'⟩ := Set.mem_iUnion₂.1 hx'
        obtain ⟨hne, hb'S⟩ := Finset.mem_erase.1 hb'
        exact Set.disjoint_left.1 (hdisj b hb b' hb'S (Ne.symm hne)) hx hxb'
      have hsplit : ∀ y, y ∉ Icc (α b) (β b) → y ∉ U' → y ∉ U := by
        intro y h1 h2 hy
        obtain ⟨b', hb', hyb'⟩ := Set.mem_iUnion₂.1 hy
        by_cases hbb : b' = b
        · subst hbb; exact h1 hyb'
        · exact h2 (Set.mem_biUnion (Finset.mem_erase.2 ⟨hbb, hb'⟩) hyb')
      have hαU' : α b ∉ U' := hnot _ ⟨le_rfl, hαβ⟩
      have hβU' : β b ∉ U' := hnot _ ⟨hαβ, le_rfl⟩
      obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hU'c.isOpen_compl (α b) hαU'
      obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 hU'c.isOpen_compl (β b) hβU'
      have hgap₁ : ∃ ε > 0, ∀ y ∈ Ioo (α b - ε) (α b), y ∉ U := by
        refine ⟨ε₁, hε₁, fun y hy => hsplit y (fun h => absurd h.1 (not_le.2 hy.2)) (hb₁ ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hy.2])]
        linarith [hy.1]
      have hgap₂ : ∃ ε > 0, ∀ y ∈ Ioo (β b) (β b + ε), y ∉ U := by
        refine ⟨ε₂, hε₂, fun y hy => hsplit y (fun h => absurd h.2 (not_le.2 hy.1)) (hb₂ ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hy.1])]
        linarith [hy.2]
      obtain ⟨y', hy'0, hy'α, hy'U, hy'Q⟩ := exists_below (hα b hb) P hgap₁
      obtain ⟨y, hβy, hyU, hyQ⟩ := exists_above P hgap₂
      have hy0 : 0 < y := by linarith [hα b hb]
      have hE : ∀ x ∈ P, (if x ∈ Icc (α b) (β b) then (1 : ℝ) else 0) =
          (if x ≤ y then 1 else 0) - (if x ≤ y' then 1 else 0) := by
        intro x hx
        by_cases hxI : x ∈ Icc (α b) (β b)
        · have h1 : x ≤ y := hxI.2.trans hβy.le
          have h2 : ¬ x ≤ y' := not_le.2 (hy'α.trans_le hxI.1)
          simp [hxI, h1, h2]
        · rcases not_and_or.1 hxI with h | h
          · have h1 : x ≤ y' := hy'Q x hx (not_le.1 h)
            have h2 : x ≤ y := h1.trans (by linarith)
            simp [hxI, h1, h2]
          · have h1 : ¬ x ≤ y := fun hxy => (not_lt.2 hxy) (hyQ x hx (not_le.1 h))
            have h2 : ¬ x ≤ y' := fun hxy => h1 (hxy.trans (by linarith))
            simp [hxI, h1, h2]
      have hsum : ∀ {l : Marks}, (∀ q ∈ l, q.1 ∈ P) →
          ∑ p ∈ P.filter (· ∈ Icc (α b) (β b)), mass l p =
            msum l (fun x => if x ∈ Icc (α b) (β b) then 1 else 0) := by
        intro l hl
        rw [msum_eq_sum_mass hl, Finset.sum_filter]
        exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      rw [hsum hP₁, hsum hP₂]
      exact hint y y' _ hE (Or.inl hy0) (Or.inl hy'0) hyU hy'U
    · have e : P.filter (· ∈ Icc (α b) (β b)) = ∅ :=
        Finset.filter_false_of_mem fun x _ hx => hαβ (hx.1.trans hx.2)
      rw [e, Finset.sum_empty, Finset.sum_empty]
  -- assembly
  have hfib : ∀ {l : Marks}, (∀ q ∈ l, q.1 ∈ P) → msum l ψ =
      ∑ p ∈ P.filter (· ∉ U), ψ p * mass l p +
        ∑ b ∈ S, ∑ p ∈ P.filter (· ∈ Icc (α b) (β b)), ψ p * mass l p := by
    intro l hl
    rw [msum_eq_sum_mass hl, ← Finset.sum_filter_not_add_sum_filter P (· ∈ U)]
    congr 1
    · have e : P.filter (· ∈ U) = S.biUnion fun b => P.filter (· ∈ Icc (α b) (β b)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion, hU, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨hx, b, hb, hxb⟩; exact ⟨b, hb, hx, hxb⟩
        · rintro ⟨b, hb, hx, hxb⟩; exact ⟨hx, b, hb, hxb⟩
      rw [e, Finset.sum_biUnion]
      intro b hb b' hb' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro x _ hx hx'
      exact Set.disjoint_left.1 (hdisj b hb b' hb' hne) hx hx'
  rw [hfib hP₁, hfib hP₂]
  congr 1
  · exact Finset.sum_congr rfl fun p hp => by
      rw [hK1 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2]
  · refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hne : (P.filter (· ∈ Icc (α b) (β b))).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hc : ∀ p ∈ P.filter (· ∈ Icc (α b) (β b)), ψ p = ψ p₀ := fun p hp =>
        hψ b hb p (Finset.mem_filter.1 hp).1 p₀ (Finset.mem_filter.1 hp₀).1
          (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hp₀).2
      have e₁ : ∑ p ∈ P.filter (· ∈ Icc (α b) (β b)), ψ p * mass l₁ p =
          ψ p₀ * ∑ p ∈ P.filter (· ∈ Icc (α b) (β b)), mass l₁ p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp => by rw [hc p hp]
      have e₂ : ∑ p ∈ P.filter (· ∈ Icc (α b) (β b)), ψ p * mass l₂ p =
          ψ p₀ * ∑ p ∈ P.filter (· ∈ Icc (α b) (β b)), mass l₂ p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp => by rw [hc p hp]
      rw [e₁, e₂, hK2 b hb]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, Finset.sum_empty]

end Main

end IGBlueprint.Lib.N6_1
