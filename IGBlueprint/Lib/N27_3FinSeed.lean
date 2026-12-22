import IGBlueprint.Lib.N27_3FinSpot
import IGBlueprint.Lib.N11_1FinNor

/-!
# Node 27.3: the word of a gate line without its weightless marks at the root

`exists_clear_word`: near a free root the word of a line of step data has the same coupled law as a word all
whose marks are at a positive distance from the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open IGBlueprint.Lib.N27_1Fin (Clear)
open IGBlueprint.Lib.N5_2Fin (limL limR)
open IGBlueprint.Lib.N6_3 (seeded)

theorem ordered_of_seeded {w : Word} (h : (seeded w).ordered) : w.ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · exact h1 (a := (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (seeded w).left.length))
      (b := ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) (Nat.succ_le_succ hij)
  · exact h2 (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (seeded w).left.length)
  · exact h3 (a := (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (seeded w).right.length))
      (b := ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) (Nat.succ_le_succ hij)
  · exact h4 (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (seeded w).right.length)

/-- **Weightless marks at the root do not change the coupled law.** -/
theorem paired_seeded {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : paired k (seeded w) = paired k w := by
  have hW : (seeded w).ordered := N6_3.ordered_more hw
  set W := seeded w with hWdef
  obtain ⟨Ω, mΩ, P, F, X, β, hG⟩ := IGBlueprint.Lib.N4_1Parts.exists_good hk hW
  have hE := hG.evol.2
  have hL : ∀ i, i ∉ Set.range (Fin.succOrderEmb w.left.length) → W.ρL i = 0 := by
    rintro ⟨n, hn⟩ hi
    cases n with
    | zero => rfl
    | succ m => exact absurd ⟨⟨m, Nat.lt_of_succ_lt_succ hn⟩, rfl⟩ hi
  have hR' : ∀ i, i ∉ Set.range (Fin.succOrderEmb w.right.length) → W.ρR i = 0 := by
    rintro ⟨n, hn⟩ hi
    cases n with
    | zero => rfl
    | succ m => exact absurd ⟨⟨m, Nat.lt_of_succ_lt_succ hn⟩, rfl⟩ hi
  have hd := N1_1.evo_congr (xL' := w.xL) (xR' := w.xR) (ρL' := w.ρL) (ρR' := w.ρR) rfl rfl rfl
    rfl (hE.compEmb (Fin.succOrderEmb w.left.length) (Fin.succOrderEmb w.right.length) hL hR')
  exact N11_1FinWord.paired_of_evo hk hW hw hG hd
    (N14_1.heights_eq_of_cum hW hw fun s r _ => N6_3.cum_more w s r)

/-- **The word of a line from a free root, without the weightless marks at the root.** -/
theorem exists_clear_word {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) {x θ c : ℝ} (hc : 0 < c)
    (hf : ∀ t : ℝ, |t - x| < c → t ≠ x → t ∉ b.changes ∧
      b.value t = (if t < x then -lam k else lam k) + -θ * chi k) :
    ∃ w : Word, w.ordered ∧ Clear w c ∧ paired k (b.word k x θ) = paired k w := by
  have hord := N5_2.word_ordered b k x θ
  have hlam := N4_3.lam_pos hk
  -- the weights at the root
  have hz : ∀ s : Side, (b.word k x θ).cum s 0 = 0 := by
    intro s
    have h := N5_2Fin.cum_out hk hb x θ s le_rfl
    rw [mul_zero, zero_add] at h
    cases s
    · have h1 : limL b.value x = -lam k - θ * chi k := by
        refine N5_2Fin.limL_eq ?_
        filter_upwards [Ioo_mem_nhdsLT (show x - c < x by linarith)] with y hy
        have := (hf y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) hy.2.ne).2
        rw [ite_eq_left hy.2] at this
        rw [this]; ring
      have h2 : N5_2Fin.outL b.value .left x = -lam k - θ * chi k := h1
      rw [h2, show Side.left.sign = -1 from rfl] at h
      have h3 : lam k * (b.word k x θ).cum .left 0 = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left hlam.ne'
    · have h1 : limR b.value x = lam k - θ * chi k := by
        refine N5_2Fin.limR_eq ?_
        filter_upwards [Ioo_mem_nhdsGT (show x < x + c by linarith)] with y hy
        have := (hf y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) hy.1.ne').2
        rw [ite_eq_right (not_lt.2 hy.1.le)] at this
        rw [this]; ring
      have h2 : N5_2Fin.outL b.value .right x = lam k - θ * chi k := h1
      rw [h2, show Side.right.sign = 1 from rfl] at h
      have h3 : lam k * (b.word k x θ).cum .right 0 = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left hlam.ne'
  -- the first marks
  obtain ⟨ρL, l, hl, hlc⟩ : ∃ (ρL : ℝ) (l : Marks), (b.word k x θ).left = (0, ρL) :: l ∧ ∀ p ∈ l, p.1 ≤ -c := by
    refine ⟨_, _, List.ofFn_succ, fun p hp => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    have h1 := ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter
      (· < x)).orderEmbOfFin_mem rfl (Fin.rev i)
    show ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter
      (· < x)).orderEmbOfFin rfl (Fin.rev i) - x ≤ -c
    generalize ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter
      (· < x)).orderEmbOfFin rfl (Fin.rev i) = y at h1 ⊢
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h1
    have h4 : y ∈ b.changes := (Finset.mem_filter.1 h2).1
    by_contra h5
    exact (hf y (abs_lt.2 ⟨by linarith, by linarith⟩) h3.ne).1 h4
  obtain ⟨ρR, r, hr, hrc⟩ : ∃ (ρR : ℝ) (r : Marks), (b.word k x θ).right = (0, ρR) :: r ∧ ∀ p ∈ r, c ≤ p.1 := by
    refine ⟨_, _, List.ofFn_succ, fun p hp => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    have h1 := ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter
      (x < ·)).orderEmbOfFin_mem rfl i
    show c ≤ ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter
      (x < ·)).orderEmbOfFin rfl i - x
    generalize ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter
      (x < ·)).orderEmbOfFin rfl i = y at h1 ⊢
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h1
    have h4 : y ∈ b.changes := (Finset.mem_filter.1 h2).1
    by_contra h5
    exact (hf y (abs_lt.2 ⟨by linarith, by linarith⟩) h3.ne').1 h4
  have hsum : ∀ l' : Marks, (∀ p ∈ l', c ≤ |p.1|) → (l'.map fun p => if |p.1| ≤ 0 then p.2 else 0).sum = 0 := by
    intro l' hl'
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact ite_eq_right (not_le.2 (hc.trans_le (hl' p hp)))
  have e1 : ρL = 0 := by
    have h := hz .left
    rw [N6_3.cum_eq'] at h
    have h2 : (b.word k x θ).atSide .left = (0, ρL) :: l := hl
    rw [h2, List.map_cons, List.sum_cons, hsum l fun p hp => by
      rw [abs_of_neg (by linarith [hlc p hp])]; linarith [hlc p hp]] at h
    simpa using h
  have e2 : ρR = 0 := by
    have h := hz .right
    rw [N6_3.cum_eq'] at h
    have h2 : (b.word k x θ).atSide .right = (0, ρR) :: r := hr
    rw [h2, List.map_cons, List.sum_cons, hsum r fun p hp => (hrc p hp).trans (le_abs_self _)] at h
    simpa using h
  have hs : b.word k x θ = seeded ⟨l, r⟩ := by
    rw [e1] at hl; rw [e2] at hr
    show b.word k x θ = ⟨(0, 0) :: l, (0, 0) :: r⟩
    rw [← hl, ← hr]
  rw [hs] at hord ⊢
  exact ⟨⟨l, r⟩, ordered_of_seeded hord, ⟨fun i => hlc _ (List.get_mem _ _), fun i => hrc _ (List.get_mem _ _)⟩,
    paired_seeded hk (ordered_of_seeded hord)⟩

end IGBlueprint.Lib.N27_3Fin
