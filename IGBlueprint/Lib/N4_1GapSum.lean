import IGBlueprint.Lib.N4_1GapBranch
import IGBlueprint.Lib.N4_1LaunchBanks
import IGBlueprint.Lib.N4_1RemoteJump
import IGBlueprint.Lib.N4_1Vanish

/-! # Node 4.1, fact 6 (h): the marks over the collar

`Pair.left_sum`, `Pair.right_sum`: over the collar the weighted sums of the arguments seen from
the marks of the two stages differ by a multiple of the height. The marks in the seen interval are
compared through the transition map, the others are at a positive distance. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper (fwdMap fwdHull logDerivFwd)

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Image

/-- Two values for a point which can be a mark of one word only. -/
theorem choice {ι κ : Type} {X : ι → ℝ} {Y : κ → ℝ} {u v D : ℝ} {P : ι → ℝ} {Q : κ → ℝ}
    (hP : ∀ i i', X i = u → X i' = u → P i = P i') (hQ : ∀ j j', Y j = v → Y j' = v → Q j = Q j')
    (hD : 0 ≤ D) (h : ∀ i j, X i = u → Y j = v → |P i - Q j| ≤ D) :
    ∃ p p' : ℝ, (∀ i, X i = u → P i = p) ∧ (∀ j, Y j = v → Q j = p') ∧ |p - p'| ≤ D := by
  by_cases h1 : ∃ i, X i = u
  · obtain ⟨i, hi⟩ := h1
    by_cases h2 : ∃ j, Y j = v
    · obtain ⟨j, hj⟩ := h2
      exact ⟨P i, Q j, fun k hk => hP k i hk hi, fun k hk => hQ k j hk hj, h i j hi hj⟩
    · exact ⟨P i, P i, fun k hk => hP k i hk hi, fun k hk => absurd ⟨k, hk⟩ h2, by simpa⟩
  · by_cases h2 : ∃ j, Y j = v
    · obtain ⟨j, hj⟩ := h2
      exact ⟨Q j, Q j, fun k hk => absurd ⟨k, hk⟩ h1, fun k hk => hQ k j hk hj, by simpa⟩
    · exact ⟨0, 0, fun k hk => absurd ⟨k, hk⟩ h1, fun k hk => absurd ⟨k, hk⟩ h2, by simpa⟩

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

/-- The distance `m` of the marks out of the seen interval, for both stages. -/
structure Far (A B : Launch) (l r : ℝ) (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0) (m : ℝ) : Prop where
  pos : 0 < m
  la : ∀ i, A.word.xL i < A.wall l → ∀ t ≤ S,
    a.toDrive.left A.word i t + m ≤ (flow a t (A.wall l)).re
  ra : ∀ i, A.wall r < A.word.xR i → ∀ t ≤ S,
    (flow a t (A.wall r)).re + m ≤ a.toDrive.right A.word i t
  lb : ∀ i, B.word.xL i < B.wall l → ∀ t ≤ S,
    b.toDrive.left B.word i (s t) + m ≤ (flow b (s t) (B.wall l)).re
  rb : ∀ i, B.wall r < B.word.xR i → ∀ t ≤ S,
    (flow b (s t) (B.wall r)).re + m ≤ b.toDrive.right B.word i (s t)

section
variable (P : Pair N A B l r K a b S s f)
include P

theorem Pair.lr_mem : l ∈ Icc l r ∧ r ∈ Icc l r := by
  have h := (P.zero_mem.1.trans P.zero_mem.2).le
  exact ⟨⟨le_rfl, h⟩, ⟨h, le_rfl⟩⟩

theorem Pair.far : ∃ m, Far A B l r a b S s m := by
  have hl := P.wall_neg P.lr_mem.1 P.zero_mem.1
  have hr := P.wall_pos P.lr_mem.2 P.zero_mem.2
  have el := P.chart.ends l (Or.inl rfl)
  have er := P.chart.ends r (Or.inr rfl)
  obtain ⟨m₁, h₁, k₁⟩ := far_left P.ta P.hA.1.1 hl.1 P.chart.life el.1
  obtain ⟨m₂, h₂, k₂⟩ := far_right P.ta P.hA.1.1 hr.1 P.chart.life er.1
  obtain ⟨m₃, h₃, k₃⟩ := far_left P.tb P.hB.1.1 hl.2 P.chart.life' el.2.1
  obtain ⟨m₄, h₄, k₄⟩ := far_right P.tb P.hB.1.1 hr.2 P.chart.life' er.2.1
  have hs : ∀ t ≤ S, s t ≤ s S := fun t ht =>
    P.chart.mono.monotoneOn ht (mem_Iic.2 le_rfl) ht
  have e₁ : min (min m₁ m₂) (min m₃ m₄) ≤ m₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e₂ : min (min m₁ m₂) (min m₃ m₄) ≤ m₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e₃ : min (min m₁ m₂) (min m₃ m₄) ≤ m₃ := (min_le_right _ _).trans (min_le_left _ _)
  have e₄ : min (min m₁ m₂) (min m₃ m₄) ≤ m₄ := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨min (min m₁ m₂) (min m₃ m₄), lt_min (lt_min h₁ h₂) (lt_min h₃ h₄),
    fun i hi t ht => by linarith [k₁ i hi t ht], fun i hi t ht => by linarith [k₂ i hi t ht],
    fun i hi t ht => by linarith [k₃ i hi _ (hs t ht)],
    fun i hi t ht => by linarith [k₄ i hi _ (hs t ht)]⟩

/-! ### The labels -/

omit P in
theorem mark_param {D : Launch} (hN : N.valid) (hD : D.valid N) (hsub : Icc l r ⊆ Ioo N.outer.l N.outer.r)
    (h0 : (0 : ℝ) ∈ Ioo l r) {y : ℝ} :
    (D.wall l ≤ y → y ≤ 0 → ∃ x ∈ Icc l 0, D.wall x = y) ∧
    (0 ≤ y → y ≤ D.wall r → ∃ x ∈ Icc 0 r, D.wall x = y) := by
  have hc := wall_contOn hN hD hsub
  have hz := wall_origin hD
  exact ⟨fun h1 h2 => intermediate_value_Icc h0.1.le
      (hc.mono (Icc_subset_Icc_right h0.2.le)) ⟨h1, by rwa [hz]⟩,
    fun h1 h2 => intermediate_value_Icc h0.2.le
      (hc.mono (Icc_subset_Icc_left h0.1.le)) ⟨by rwa [hz], h2⟩⟩

omit P in
theorem mem_marks (w : Word) : (∀ i, w.xL i ∈ w.marks) ∧ ∀ i, w.xR i ∈ w.marks :=
  ⟨fun i => Or.inr (Or.inl ⟨i, rfl⟩), fun i => Or.inr (Or.inr ⟨i, rfl⟩)⟩

/-- A finite set of parameters which carries all the marks near the seen interval. -/
theorem Pair.labels {q : ℝ} (hAB : A.matchesOn N q B)
    (hmk : ∀ x ∈ Ioo N.outer.l N.outer.r, A.wall x ∈ A.word.marks → x ∈ Ioo l r) :
    ∃ T : Finset ℝ, (∀ x ∈ T, x ∈ Ioo l r) ∧
      ∀ x ∈ Icc l r, A.wall x ∈ A.word.marks ∨ B.wall x ∈ B.word.marks → x ∈ T := by
  have hsub : ∀ x ∈ Icc l r, x ∈ Ioo N.outer.l N.outer.r := fun x hx => P.mem_outer hx
  have hfin : {x | x ∈ Ioo l r ∧ A.wall x ∈ A.word.marks}.Finite :=
    Set.Finite.of_injOn (f := A.wall) (t := A.word.marks) (fun x hx => hx.2)
      (fun x hx y hy h => P.hA.2.2.2.2.2.2.2.2.1.injOn
        (Ioo_subset_Icc_self (hsub x (Ioo_subset_Icc_self hx.1)))
        (Ioo_subset_Icc_self (hsub y (Ioo_subset_Icc_self hy.1))) h) (marks_finite _)
  refine ⟨hfin.toFinset, fun x hx => (hfin.mem_toFinset.1 hx).1, fun x hx h => ?_⟩
  have hA : A.wall x ∈ A.word.marks := h.elim id fun h => (hAB x (hsub x hx)).1.2 h
  exact hfin.mem_toFinset.2 ⟨hmk x (hsub x hx) hA, hA⟩

end

/-! ### The two banks -/

section Banks

variable (P : Pair N A B l r K a b S s f) {q : ℝ} (hq : 0 < q) (hAB : A.matchesOn N q B)
  (hmk : ∀ x ∈ Ioo N.outer.l N.outer.r, A.wall x ∈ A.word.marks → x ∈ Ioo l r)
  {m : ℝ} (hF : Far A B l r a b S s m) {t : ℝ≥0} (ht : t ≤ S) {O : Set ℂ} {ε C : ℝ}
  (T : Strip (f t) (flow a t (A.wall l)).re (flow a t (A.wall r)).re O ε C) (hC : 0 < C)
  {y : ℂ} (hre : y.re ∈ Icc (flow a t (A.wall l)).re (flow a t (A.wall r)).re)
  (h0 : 0 < y.im) (h1 : y.im ≤ ε) (h2 : C * y.im ≤ m / 2)

/-- The constant of the marks. -/
def bankC (C m : ℝ) : ℝ := C + m⁻¹ + (m / 2)⁻¹ * C

include hF hC in
theorem bankC_le : C ≤ bankC C m ∧ m⁻¹ ≤ bankC C m ∧ (m / 2)⁻¹ * C ≤ bankC C m := by
  have h1 : 0 < m⁻¹ := inv_pos.2 hF.pos
  have h2 : 0 < (m / 2)⁻¹ * C := mul_pos (inv_pos.2 (half_pos hF.pos)) hC
  unfold bankC
  exact ⟨by linarith, by linarith, by linarith⟩

include P T ht hre h0 h1 in
theorem Pair.image_over :
    (flow b (s t) (B.wall l)).re - C * y.im ≤ (f t y).re ∧
    (f t y).re ≤ (flow b (s t) (B.wall r)).re + C * y.im ∧
    0 < (f t y).im ∧ (f t y).im ≤ C * y.im := by
  obtain ⟨e1, e2⟩ := P.ends_exposed ht
  have k1 := (P.chart.ends l (Or.inl rfl)).2.2 t ht
  have k2 := (P.chart.ends r (Or.inr rfl)).2.2 t ht
  rw [P.flow_real e1] at k1
  rw [P.flow_real e2] at k2
  have h := T.over hre h0 h1
  rw [k1, k2] at h
  exact ⟨h.1, h.2.1, T.up y (T.mem y hre (by rw [abs_of_pos h0]; exact h1)) h0, h.2.2⟩

include P hq hAB hmk hF ht T hC hre h0 h1 h2

theorem Pair.left_sum :
    |(∑ i, A.word.ρL i * Complex.arg (y - (a.toDrive.left A.word i t : ℂ))) -
      ∑ i, B.word.ρL i * Complex.arg (f t y - (b.toDrive.left B.word i (s t) : ℂ))| ≤
    (2 * (∑ i, |A.word.ρL i|) + ∑ i, |B.word.ρL i|) * (bankC C m * y.im) := by
  classical
  obtain ⟨M, hM, hMm⟩ := P.labels hAB hmk
  obtain ⟨c1, c2, c3⟩ := bankC_le hF hC
  have hO : Icc l r ⊆ Ioo N.outer.l N.outer.r := fun x hx => P.mem_outer hx
  have hbc : 0 < bankC C m := hC.trans_le c1
  have hD : 0 ≤ bankC C m * y.im := (mul_pos hbc h0).le
  have himg := P.image_over ht T hre h0 h1
  have h0m := P.zero_mem
  have hSm : ∀ x ∈ M.filter (· ≤ 0), x ∈ Ioo l r ∧ x ≤ 0 := fun x hx =>
    ⟨hM x (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  have hch : ∀ x, ∃ p p' : ℝ, x ∈ M.filter (· ≤ 0) →
      (∀ i, A.word.xL i = A.wall x → Complex.arg (y - (a.toDrive.left A.word i t : ℂ)) = p) ∧
      (∀ j, B.word.xL j = B.wall x →
        Complex.arg (f t y - (b.toDrive.left B.word j (s t) : ℂ)) = p') ∧
      |p - p'| ≤ bankC C m * y.im := by
    intro x
    by_cases hx : x ∈ M.filter (· ≤ 0)
    swap
    · exact ⟨0, 0, fun h => absurd h hx⟩
    obtain ⟨hx1, hx2⟩ := hSm x hx
    have hh := choice (X := A.word.xL) (Y := B.word.xL) (u := A.wall x) (v := B.wall x)
      (P := fun i => Complex.arg (y - (a.toDrive.left A.word i t : ℂ)))
      (Q := fun j => Complex.arg (f t y - (b.toDrive.left B.word j (s t) : ℂ)))
      (fun i i' hi hi' => by
        simp only [left_img P.ta P.hA.1.1 (P.life_le ht).1, hi, hi'])
      (fun j j' hj hj' => by
        simp only [left_img P.tb P.hB.1.1 (P.life_le ht).2, hj, hj']) hD (fun i j hi hj => ?_)
    · obtain ⟨p, p', h⟩ := hh
      exact ⟨p, p', fun _ => h⟩
    · obtain ⟨k1, k2⟩ := P.left_mark ht ⟨hx1.1, hx2⟩ hi
      have := T.mark hre h0 h1 k1
      rw [k2 j hj, abs_sub_comm] at this
      exact this.trans (mul_le_mul_of_nonneg_right c1 h0.le)
  choose p p' hp using hch
  refine left_bank_bound (S := M.filter (· ≤ 0)) hq P.hN P.hA P.hB hAB
    (fun x hx => hO (Ioo_subset_Icc_self (hSm x hx).1)) (fun x hx => (hSm x hx).2) _ _ p p' hD
    (fun x hx => (hp x hx).1) (fun x hx => (hp x hx).2.1) (fun x hx => (hp x hx).2.2)
    (fun i hi => ?_) (fun i hi => ?_)
  · have hlt : A.word.xL i < A.wall l := by
      by_contra hle
      obtain ⟨x, hx, he⟩ := (mark_param P.hN P.hA hO h0m).1 (not_lt.1 hle) (P.hA.1.1.2.1 i)
      exact hi (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hMm x ⟨hx.1, hx.2.trans h0m.2.le⟩
        (Or.inl (he ▸ (mem_marks _).1 i)), hx.2⟩, he⟩)
    have := remote_left_bound (z := y) (x := a.toDrive.left A.word i t) hF.pos
      ((hF.la i hlt t ht).trans hre.1)
    rw [abs_of_pos h0] at this
    exact this.trans (mul_le_mul_of_nonneg_right c2 h0.le)
  · have hlt : B.word.xL i < B.wall l := by
      by_contra hle
      obtain ⟨x, hx, he⟩ := (mark_param P.hN P.hB hO h0m).1 (not_lt.1 hle) (P.hB.1.1.2.1 i)
      exact hi (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hMm x ⟨hx.1, hx.2.trans h0m.2.le⟩
        (Or.inr (he ▸ (mem_marks _).1 i)), hx.2⟩, he⟩)
    have := remote_left_bound (z := f t y) (x := b.toDrive.left B.word i (s t)) (half_pos hF.pos)
      (by linarith [hF.lb i hlt t ht, himg.1])
    rw [abs_of_pos himg.2.2.1] at this
    refine this.trans ?_
    calc (m / 2)⁻¹ * (f t y).im ≤ (m / 2)⁻¹ * (C * y.im) :=
          mul_le_mul_of_nonneg_left himg.2.2.2 (inv_pos.2 (half_pos hF.pos)).le
      _ = (m / 2)⁻¹ * C * y.im := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c3 h0.le

theorem Pair.right_sum :
    |(∑ i, A.word.ρR i * (π - Complex.arg (y - (a.toDrive.right A.word i t : ℂ)))) -
      ∑ i, B.word.ρR i * (π - Complex.arg (f t y - (b.toDrive.right B.word i (s t) : ℂ)))| ≤
    (2 * (∑ i, |A.word.ρR i|) + ∑ i, |B.word.ρR i|) * (bankC C m * y.im) := by
  classical
  obtain ⟨M, hM, hMm⟩ := P.labels hAB hmk
  obtain ⟨c1, c2, c3⟩ := bankC_le hF hC
  have hO : Icc l r ⊆ Ioo N.outer.l N.outer.r := fun x hx => P.mem_outer hx
  have hbc : 0 < bankC C m := hC.trans_le c1
  have hD : 0 ≤ bankC C m * y.im := (mul_pos hbc h0).le
  have himg := P.image_over ht T hre h0 h1
  have h0m := P.zero_mem
  have hSm : ∀ x ∈ M.filter (0 ≤ ·), x ∈ Ioo l r ∧ 0 ≤ x := fun x hx =>
    ⟨hM x (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  have hch : ∀ x, ∃ p p' : ℝ, x ∈ M.filter (0 ≤ ·) →
      (∀ i, A.word.xR i = A.wall x → π - Complex.arg (y - (a.toDrive.right A.word i t : ℂ)) = p) ∧
      (∀ j, B.word.xR j = B.wall x →
        π - Complex.arg (f t y - (b.toDrive.right B.word j (s t) : ℂ)) = p') ∧
      |p - p'| ≤ bankC C m * y.im := by
    intro x
    by_cases hx : x ∈ M.filter (0 ≤ ·)
    swap
    · exact ⟨0, 0, fun h => absurd h hx⟩
    obtain ⟨hx1, hx2⟩ := hSm x hx
    have hh := choice (X := A.word.xR) (Y := B.word.xR) (u := A.wall x) (v := B.wall x)
      (P := fun i => π - Complex.arg (y - (a.toDrive.right A.word i t : ℂ)))
      (Q := fun j => π - Complex.arg (f t y - (b.toDrive.right B.word j (s t) : ℂ)))
      (fun i i' hi hi' => by
        simp only [right_img P.ta P.hA.1.1 (P.life_le ht).1, hi, hi'])
      (fun j j' hj hj' => by
        simp only [right_img P.tb P.hB.1.1 (P.life_le ht).2, hj, hj']) hD (fun i j hi hj => ?_)
    · obtain ⟨p, p', h⟩ := hh
      exact ⟨p, p', fun _ => h⟩
    · obtain ⟨k1, k2⟩ := P.right_mark ht ⟨hx2, hx1.2⟩ hi
      have := T.mark hre h0 h1 k1
      rw [k2 j hj] at this
      rw [sub_sub_sub_cancel_left]
      exact this.trans (mul_le_mul_of_nonneg_right c1 h0.le)
  choose p p' hp using hch
  refine right_bank_bound (S := M.filter (0 ≤ ·)) hq P.hN P.hA P.hB hAB
    (fun x hx => hO (Ioo_subset_Icc_self (hSm x hx).1)) (fun x hx => (hSm x hx).2) _ _ p p' hD
    (fun x hx => (hp x hx).1) (fun x hx => (hp x hx).2.1) (fun x hx => (hp x hx).2.2)
    (fun i hi => ?_) (fun i hi => ?_)
  · have hlt : A.wall r < A.word.xR i := by
      by_contra hle
      obtain ⟨x, hx, he⟩ := (mark_param P.hN P.hA hO h0m).2 (P.hA.1.1.2.2.2 i) (not_lt.1 hle)
      exact hi (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hMm x ⟨h0m.1.le.trans hx.1, hx.2⟩
        (Or.inl (he ▸ (mem_marks _).2 i)), hx.1⟩, he⟩)
    have := remote_right_bound (z := y) (x := a.toDrive.right A.word i t) hF.pos
      (by linarith [hF.ra i hlt t ht, hre.2]) h0
    rw [abs_of_pos h0] at this
    exact this.trans (mul_le_mul_of_nonneg_right c2 h0.le)
  · have hlt : B.wall r < B.word.xR i := by
      by_contra hle
      obtain ⟨x, hx, he⟩ := (mark_param P.hN P.hB hO h0m).2 (P.hB.1.1.2.2.2 i) (not_lt.1 hle)
      exact hi (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hMm x ⟨h0m.1.le.trans hx.1, hx.2⟩
        (Or.inr (he ▸ (mem_marks _).2 i)), hx.1⟩, he⟩)
    have := remote_right_bound (z := f t y) (x := b.toDrive.right B.word i (s t))
      (half_pos hF.pos) (by linarith [hF.rb i hlt t ht, himg.2.1]) himg.2.2.1
    rw [abs_of_pos himg.2.2.1] at this
    refine this.trans ?_
    calc (m / 2)⁻¹ * (f t y).im ≤ (m / 2)⁻¹ * (C * y.im) :=
          mul_le_mul_of_nonneg_left himg.2.2.2 (inv_pos.2 (half_pos hF.pos)).le
      _ = (m / 2)⁻¹ * C * y.im := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c3 h0.le

end Banks

end IGBlueprint.Lib.N4_1Gap
