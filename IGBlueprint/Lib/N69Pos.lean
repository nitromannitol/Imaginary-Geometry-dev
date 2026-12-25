import IGBlueprint.Lib.N69Top
import IGBlueprint.S62Jumps

/-!
# The first genuine landing of the lower bank has positive probability

The event `lowerFirstGenuine K w u` of the nodes 69.2, 69.3, 69.4, 70.1 is not null, for every narrow `K`, every branching `w` and every `u ∈ H`.
Node 62.2 gives a landing with the index `n` in a given interval with positive probability if `jumpWindow k c n` holds. Both sides of this
condition say `c - n P ∈ (-λ - P/2, λ - P/2)`; the length is `2 λ > (4 - k) λ = P`, so that some `n` is always allowed (`exists_window`).
A regular landing is a landing of the lifted bank (`N69_2Fin.reg_gen`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69Pos

open IGBlueprint IGBlueprint.Lib

/-- The arrival of the lower bank. -/
abbrev arrival (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Arrival := outwardArrival K w u (Side.right.θ+π) g

/-- Some landing integer is allowed at every height. -/
theorem exists_window {k : ℝ} (hk : k ∈ Ioo (2 : ℝ) 4) (c : ℝ) : ∃ n : ℤ, jumpWindow k c n := by
  have h0 : 0 < k := by linarith [hk.1]
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 h0)
  have hP : period k = (4 - k) * lam k := N7_3ActiveStep.period_eq_four_sub_mul_lam h0
  have p0 : 0 < period k := by rw [hP]; exact mul_pos (by linarith [hk.2]) hl
  have p1 : period k < 2 * lam k := by rw [hP]; nlinarith [hk.1]
  obtain ⟨n, ⟨h1, h2⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico p0 c (lam k - period k / 2 - (period k + 2 * lam k) / 2)
  rw [zsmul_eq_mul] at h1 h2
  refine ⟨n, fun s => ?_⟩
  unfold genuineJump arriveHeight
  cases s <;> simp only [Side.sign, Side.select, reduceCtorEq, ite_true, ite_false] <;> constructor <;> linarith

/-- In every interval there is a smaller one on which the data are constant. -/
theorem exists_flat {b : Steps} (hb : b.valid) {l r : ℝ} (hlr : l < r) :
    ∃ l' r' y : ℝ, l' < r' ∧ Ioo l' r' ⊆ Ioo l r ∧ Disjoint (Ioo l' r') (b.changes : Set ℝ) ∧ ∀ x ∈ Ioo l' r', b.value x = b.value y := by
  obtain ⟨y, hy, hyc⟩ := ((Ioo_infinite hlr).sdiff b.changes.finite_toSet).nonempty
  have h1 : ∀ᶠ x in 𝓝 y, x ∈ Ioo l r ∧ x ∉ (b.changes : Set ℝ) ∧ b.value x = b.value y := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2, b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds hyc, hb y hyc] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨l', r', hm, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  exact ⟨l', r', y, hm.1.trans hm.2, fun x hx => (hs hx).1, disjoint_left.2 fun x hx => (hs hx).2.1, fun x hx => (hs hx).2.2⟩

/-- **In every interval of the line the lower bank has its first genuine landing with positive probability.** -/
theorem pos_in {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {l r : ℝ} (hlr : l < r) :
    0 < w.field K {g | lowerFirstGenuine K w u g ∧ (arrival K w u g).regularHit ∧ (arrival K w u g).x ∈ Ioo l r} := by
  obtain ⟨hk, hk2⟩ := N15_8Fin.dual_range hK
  have hbv : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  obtain ⟨l', r', y, h1, h2, h3, h4⟩ := exists_flat hbv hlr
  obtain ⟨n, hn⟩ := exists_window ⟨hk2, hk.2⟩ ((w.outerSteps K).value y + (Side.right.θ + π - π) * chi (dual K))
  have hpos := (n62_2 (dual K) (Side.right.θ + π - π) (-u⁻¹) (w.outerSteps K) ⟨hk2, hk.2⟩ (N67_1Fin.inv_uh hu) hbv).2 l' r' _ n h1 h3
    (fun x hx => by rw [h4 x hx]) hn
  refine pos_iff_ne_zero.2 fun h0 => hpos.ne' ?_
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hS : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set A : HField → Arrival := fun h => ⟨dual K, Side.right.θ + π - π, w.outerSteps K, -u⁻¹, h⟩ with hA
  have h5 : ∀ᵐ g ∂w.field K, ¬ ((A (centeredOut (dual K) g)).x ∈ Ioo l' r' ∧ (A (centeredOut (dual K) g)).marked n) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, N69_2Fin.reg_gen N69Join.inps hK hw hu] with g g1 g2 g3
    exact g1 ⟨g2 g3.2.1, g3.2.1, h2 g3.1⟩
  have h6 := N38_3Fin.ae_transfer (N56_9Fin.meas_out (dual K)) (q := fun h => ¬ ((A h).x ∈ Ioo l' r' ∧ (A h).marked n)) h5
  rw [N56_9Fin.out_law K w] at h6
  exact measure_eq_zero_iff_ae_notMem.2 h6

/-- **The event of the nodes 69.2, 69.3, 69.4, 70.1 has positive probability, for all admissible `K`, `w`, `u`.** -/
theorem pos {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    0 < w.field K {g | lowerFirstGenuine K w u g} :=
  (pos_in hK hw hu zero_lt_one).trans_le (measure_mono fun _ hg => hg.1)

/-- An explicit case: `K = 6`, the bare word, `u = i`. -/
theorem exists_pos : ∃ (K : ℝ) (w : Word) (u : ℂ), narrow K ∧ w.branching K ∧ u ∈ H ∧ 0 < w.field K {g | lowerFirstGenuine K w u g} := by
  have hK : narrow 6 := ⟨by norm_num, by norm_num⟩
  have hw : Word.bare.branching 6 := N36_2Fin.bare_branching hK.1
  have hu : Complex.I ∈ H := (by simp : 0 < Complex.I.im)
  exact ⟨6, .bare, Complex.I, hK, hw, hu, pos hK hw hu⟩

end IGBlueprint.Lib.N69Pos
