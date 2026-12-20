import IGBlueprint.Lib.N4_1WallLimits
import IGBlueprint.Lib.N4_3Filters

/-! The height on either side of a common point determines the sum of
the force weights there. At the origin the two banks must be read
separately, since either one may carry several initial marks. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Finset
open scoped Classical
namespace IGBlueprint.Lib.N4_1

private theorem sums_of_readings {L : Filter ℝ} [L.NeBot] {F G : ℝ → ℝ} {a s t : ℝ}
    (ha : a ≠ 0) (h : ∀ᶠ x in L, F x = G x)
    (hF : ∀ᶠ x in L, a * (1 + s) = F x) (hG : ∀ᶠ x in L, a * (1 + t) = G x) :
    s = t := by
  obtain ⟨x,hx,h1,h2⟩ := (h.and (hF.and hG)).exists
  exact add_left_cancel (mul_left_cancel₀ ha (h1.trans (hx.trans h2.symm)))

private theorem wall_mono {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) :
    (x ≤ 0 → A.wall x ≤ 0) ∧ (0 ≤ x → 0 ≤ A.wall x) ∧
    (x < 0 → A.wall x < 0) ∧ (0 < x → 0 < A.wall x) := by
  have hm := hA.2.2.2.2.2.2.2.2.1
  have h0 : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩
  have he := wall_origin hA
  have hx' : x ∈ N.outer.flat := Ioo_subset_Icc_self hx
  exact ⟨fun h => (hm.monotoneOn hx' h0 h).trans_eq he,
    fun h => he.symm.trans_le (hm.monotoneOn h0 hx' h),
    fun h => (hm hx' h0 h).trans_eq he,fun h => he.symm.trans_lt (hm h0 hx' h)⟩

variable {N : Nest} {A B : Launch} {q : ℝ}

theorem matched_right_sums (hq : 0 < q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hAB : A.matchesOn N q B) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) (hx0 : 0 ≤ x) :
    (∑ i ∈ univ.filter (fun i => A.word.xR i ≤ A.wall x), A.word.ρR i) =
      (∑ i ∈ univ.filter (fun i => B.word.xR i ≤ B.wall x), B.word.ρR i) ∧
    (∑ i ∈ univ.filter (fun i => A.word.xR i < A.wall x), A.word.ρR i) =
      (∑ i ∈ univ.filter (fun i => B.word.xR i < B.wall x), B.word.ρR i) := by
  have ha := wall_mono hN hA hx
  have hb := wall_mono hN hB hx
  have h := wall_readings hA hAB hx
  have H := (N4_3.lam_pos hq).ne'
  constructor
  · exact sums_of_readings H (h.filter_mono (nhdsGT_le_nhdsNE x))
      ((wall_sides hN hA hx).2.eventually (N4_3.wall_right_inclusive A.word q (ha.2.1 hx0)))
      ((wall_sides hN hB hx).2.eventually (N4_3.wall_right_inclusive B.word q (hb.2.1 hx0)))
  · rcases hx0.eq_or_lt with h0|h0
    · subst x
      rw [wall_origin hA,wall_origin hB]
      have hnA (i) : ¬ A.word.xR i < 0 := not_lt.mpr (hA.1.1.2.2.2 i)
      have hnB (i) : ¬ B.word.xR i < 0 := not_lt.mpr (hB.1.1.2.2.2 i)
      simp [hnA,hnB]
    exact sums_of_readings H (h.filter_mono (nhdsLT_le_nhdsNE x))
      ((wall_sides hN hA hx).1.eventually (N4_3.wall_right_exclusive A.word q (ha.2.2.2 h0)))
      ((wall_sides hN hB hx).1.eventually (N4_3.wall_right_exclusive B.word q (hb.2.2.2 h0)))

theorem matched_left_sums (hq : 0 < q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hAB : A.matchesOn N q B) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) (hx0 : x ≤ 0) :
    (∑ i ∈ univ.filter (fun i => A.wall x ≤ A.word.xL i), A.word.ρL i) =
      (∑ i ∈ univ.filter (fun i => B.wall x ≤ B.word.xL i), B.word.ρL i) ∧
    (∑ i ∈ univ.filter (fun i => A.wall x < A.word.xL i), A.word.ρL i) =
      (∑ i ∈ univ.filter (fun i => B.wall x < B.word.xL i), B.word.ρL i) := by
  have ha := wall_mono hN hA hx
  have hb := wall_mono hN hB hx
  have h := wall_readings hA hAB hx
  have H := neg_ne_zero.mpr (N4_3.lam_pos hq).ne'
  constructor
  · exact sums_of_readings H (h.filter_mono (nhdsLT_le_nhdsNE x))
      ((wall_sides hN hA hx).1.eventually (N4_3.wall_left_inclusive A.word q (ha.1 hx0)))
      ((wall_sides hN hB hx).1.eventually (N4_3.wall_left_inclusive B.word q (hb.1 hx0)))
  · rcases hx0.eq_or_lt with h0|h0
    · subst x
      rw [wall_origin hA,wall_origin hB]
      have hnA (i) : ¬ 0 < A.word.xL i := not_lt.mpr (hA.1.1.2.1 i)
      have hnB (i) : ¬ 0 < B.word.xL i := not_lt.mpr (hB.1.1.2.1 i)
      simp [hnA,hnB]
    exact sums_of_readings H (h.filter_mono (nhdsGT_le_nhdsNE x))
      ((wall_sides hN hA hx).2.eventually (N4_3.wall_left_exclusive A.word q (ha.2.2.1 h0)))
      ((wall_sides hN hB hx).2.eventually (N4_3.wall_left_exclusive B.word q (hb.2.2.1 h0)))

end IGBlueprint.Lib.N4_1
