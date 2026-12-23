import IGBlueprint.Lib.N44_2FinWme

/-!
# `CondStep`: the driving value is read from the force means

`solve_ord`: `N44_2Fin.solve` for an ordered word. That proof uses only the signs of the points of the word, not the bound for the weights. The words
of the last disks are ordered but not legal.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1RulPst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N44_2Fin

/-- The points of an ordered word are on their sides. -/
theorem sign_ord {w : Word} (hw : w.ordered) (i : Ix w) : 0 ≤ (sd w i).sign * xx w i := by
  obtain ⟨-, h1, -, h2⟩ := hw
  rcases i with i | i
  · have := h1 i
    simp only [sd, xx, Sum.elim_inl, Side.sign]
    change (w.left.get i).1 ≤ 0 at this
    linarith
  · have := h2 i
    simp only [sd, xx, Sum.elim_inr, Side.sign]
    change 0 ≤ (w.right.get i).1 at this
    linarith

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → HalfPath} {G : Set Ω} (hG : MeasurableSet G) (hv : ∀ ω ∈ G, (Y ω).valid)
  (hm : ∀ s ≤ 1, Measurable fun ω => (Y ω).η s) {q b : ℝ} {w : Word}
include hG hv hm

/-- **The driving value is read from the force means.** -/
theorem solve_ord (hw : w.ordered) (hq : 0 < q) {W : Ω → ℝ} {N : ℕ → Ω → ℝ} (hN : ∀ k, Measurable (N k))
    (h : ∀ ω ∈ G, ∀ k : ℕ, closedBall (hk k) 1 ⊆ (Y ω).exterior 1 → N k ω = Nz (Y ω) q w b 1 (W ω) 0 (hk k)) : Measurable (G.indicator W) := by
  classical
  set E : ℕ → Set Ω := fun k => G ∩ {ω | closedBall (hk k) 1 ⊆ (Y ω).exterior 1} with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k => N48_3Fin.surv_meas hG hv hm (isCompact_closedBall _ _)
  have hc := cc_pos hq
  have hin : ∀ k, ∀ ω ∈ E k, hk k ∈ (Y ω).exterior 1 := fun k ω hω => hω.2 (mem_closedBall_self zero_le_one)
  have hch := fun k => N48_3Fin.chart_meas hG hv hm (hEm k) (fun ω hω => hω.1) (hin k)
  have hV : ∀ i, Measurable fun ω => if ω ∈ G then VV (Y ω) w 1 i else 0 := fun i => measurable_mark hG hv hm (sd w i) (sign_ord hw i)
  set g : ℕ → Ω → ℂ := fun k ω => if ω ∈ E k then Gf (Y ω) 1 (hk k) else hk k with hg
  set D : ℕ → Ω → ℝ := fun k ω => if ω ∈ E k then (Y ω).argDeriv 1 (hk k) else 0 with hD
  set θ : ℕ → Ω → ℝ := fun k ω => ((b - N k ω - chi q * D k ω) / cc q - ∑ i, rr w i * (g k ω - ((if ω ∈ G then VV (Y ω) w 1 i else 0 : ℝ) : ℂ)).arg) / 2 with hθ
  have hgm : ∀ k, Measurable (g k) := fun k => (hch k).1
  have hDm : ∀ k, Measurable (D k) := fun k => (hch k).2
  have hθm : ∀ k, Measurable (θ k) := fun k => by
    refine ((((measurable_const.sub (hN k)).sub ((hDm k).const_mul _)).div_const _).sub ?_).div_const _
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (Complex.measurable_arg.comp ((hgm k).sub (Complex.measurable_ofReal.comp (hV i)))).const_mul _
  refine glue hG hEm (g := fun k ω => (g k ω).re - (g k ω).im * (Real.cos (θ k ω) / Real.sin (θ k ω))) (fun k => ?_) (fun k ω hω hωE => ?_) fun ω hω => ?_
  · exact (Complex.measurable_re.comp (hgm k)).sub ((Complex.measurable_im.comp (hgm k)).mul
      ((Real.measurable_cos.comp (hθm k)).div (Real.measurable_sin.comp (hθm k))))
  · have e1 : g k ω = Gf (Y ω) 1 (hk k) := ite_eq_left hωE
    have e2 : D k ω = (Lf (Y ω) 1 (hk k)).im := by
      rw [← argDeriv_eq (hv ω hω) 1 (hin k ω hωE)]; exact ite_eq_left hωE
    have h1 : 0 < (Gf (Y ω) 1 (hk k)).im := (mapOut (hv ω hω) 1).1.2.mapsTo (by have := hin k ω hωE; rwa [ext_eq (hv ω hω)] at this)
    have h2 := h ω hω k hωE.2
    have e3 : θ k ω = (Gf (Y ω) 1 (hk k) - W ω).arg := by
      simp only [hθ, e1, e2, h2, hω, ite_true]
      unfold Nz NN
      field_simp
      ring
    show W ω = (g k ω).re - (g k ω).im * (Real.cos (θ k ω) / Real.sin (θ k ω))
    rw [e3, e1, arg_solve h1]
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image ((hv ω hω).1.norm)).isBounded.bddAbove (s := (fun s => ‖(Y ω).η s‖) '' Icc 0 1)
    obtain ⟨k, hk'⟩ := exists_nat_gt (2 * max M 1)
    refine ⟨k, hω, ball_ext (hv ω hω) (le_max_right M 1) (fun s hs => (hM ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_left _ _)) ?_⟩
    unfold hk; simpa using hk'

end IGBlueprint.Lib.N79_1RulPst
